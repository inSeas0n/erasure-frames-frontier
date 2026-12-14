"""Full 20-instance Phase 2 Frontier Campaign for Erasure-Robust Measurement Frames V_min(d, n).

Solves:
  - All 11 official MinMax Arena p65 instances:
      (3,6), (3,8), (3,10), (3,12), (4,8), (4,10), (4,12), (4,14), (5,10), (5,12), (5,14)
  - 9 extended low-redundancy / intermediate instances:
      (3,5), (4,6), (3,7), (4,7), (3,9), (4,9), (5,7), (5,8), (5,9)

For every instance:
  1. Multi-temperature sm_89 CUDA Riemannian L-BFGS across clean-room equivariant + random starts
     (beta_0 = 2, 50, 400, 2500 -> up to 3e6) + GPU basin-hopping kicks around top basins.
  2. Exact Clarabel Levenberg-Marquardt minimax SQP polish + KKT/John-weight audit.
  3. Uniformly-tight (FUNTF) constrained sm_89 CUDA + Naimark dual cross-seeding + Clarabel FUNTF SQP
     to map the exact tightness-breaking phase boundary across all 20 instances.
  4. Exact rational 9-decimal quantization floor(min_vol * 10^18) (Bareiss integer determinants).
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any

import numpy as np

from erasure_frames.core import (
    EXTENDED_INSTANCES,
    P65_INSTANCES,
    all_subsets,
    audit_kkt,
    naimark_dual_funtf,
    normalize_cols,
    optimize_quantized_9dec,
    project_funtf,
    sqp_polish,
    tight_sqp_polish,
)
from erasure_frames.cuda_sm89 import CudaSm89Engine
from erasure_frames.equivariant import generate_equivariant_seeds, generate_p_family_seeds


def _orbit_partition(V: np.ndarray) -> list[int]:
    absG = np.abs(V.T @ V)
    sigs = [tuple(round(float(x), 3) for x in sorted(absG[i])) for i in range(V.shape[1])]
    counts: dict[tuple[float, ...], int] = {}
    for s in sigs:
        counts[s] = counts.get(s, 0) + 1
    return sorted(counts.values(), reverse=True)


def solve_one_instance(
    eng: CudaSm89Engine,
    d: int,
    n: int,
    live_score: float | None,
    funtf_dual_seeds: list[np.ndarray],
    rng: np.random.Generator,
) -> tuple[np.ndarray, np.ndarray, dict[str, Any], dict[str, Any]]:
    t0 = time.perf_counter()
    combos = all_subsets(n, d)

    # Budget scaled cleanly to subset count M = C(n, d)
    M = len(combos)
    if M <= 250:
        B_base = 1024
        B_hop = 512
        B_tight = 512
    elif M <= 1100:
        B_base = 1536
        B_hop = 768
        B_tight = 512
    else:
        B_base = 1024
        B_hop = 512
        B_tight = 384

    # Build clean-room multi-temperature equivariant + random seed pool
    seed_pool = generate_equivariant_seeds(d, n, B_base, rng, frac_equiv=0.80)

    # For key divisor families (p | n, m_orb <= 4), guarantee deep dedicated coverage!
    extra_batches: list[np.ndarray] = []
    for p in range(3, n + 1):
        if n % p == 0 and (n // p) <= 4:
            for anti in (False, True):
                extra_batches.append(generate_p_family_seeds(d, n, p, 0, anti, 192, rng, jitter_frac=0.0))
    if extra_batches:
        seed_pool = np.concatenate([seed_pool] + extra_batches, axis=0)

    # Multi-temperature linear schedules: cold tunneling (b2), mid (b50), hot (b400/b2500)
    schedules: list[tuple[float, ...]] = [
        (2.0, 8.0, 32.0, 128.0, 512.0, 2048.0, 8192.0, 32768.0, 150000.0),
        (50.0, 200.0, 800.0, 3200.0, 15000.0, 80000.0, 400000.0, 2000000.0),
    ]
    if M >= 200:
        schedules.append((400.0, 1600.0, 6400.0, 25000.0, 120000.0, 600000.0, 3000000.0))

    cands: list[tuple[float, np.ndarray]] = []
    # Split pool cleanly across schedules so total GPU time stays super fast (<25s even on (5,14))
    chunk = max(256, len(seed_pool) // len(schedules))
    for s_i, sched in enumerate(schedules):
        # Use full dedicated equivariant pool for hot schedules too by rolling/sampling
        if len(seed_pool) <= 1536:
            batch = seed_pool
        else:
            start = (s_i * chunk) % len(seed_pool)
            idx = np.arange(start, start + min(1536, len(seed_pool))) % len(seed_pool)
            batch = seed_pool[idx]
        V_out, mvs = eng.run_multistart(batch, betas=sched, iters_per_stage=180, mode="linear")
        order = np.argsort(mvs)[::-1]
        for k in order[:16]:
            cands.append((float(mvs[int(k)]), V_out[int(k)]))

    cands.sort(key=lambda x: x[0], reverse=True)

    # Stage 2: GPU Basin-Hopping (symmetry-preserving & symmetry-breaking kicks around top 6 distinct basins!)
    distinct_top: list[np.ndarray] = []
    seen_vals: list[float] = []
    for val, V in cands:
        if not any(abs(val - s) < 1e-5 * max(val, 1e-4) for s in seen_vals):
            seen_vals.append(val)
            distinct_top.append(V)
        if len(distinct_top) >= 6:
            break

    hop_seeds: list[np.ndarray] = []
    per_basin = max(32, B_hop // max(len(distinct_top), 1))
    for V_b in distinct_top:
        hop_seeds.append(V_b)
        for j in range(per_basin - 1):
            sig = (0.015, 0.05, 0.12, 0.25)[j % 4]
            if j % 5 == 4:
                # Single-vector kick (helps hop across single chirotope hyperplane!)
                Vk = V_b.copy()
                col_k = int(rng.integers(0, n))
                Vk[:, col_k] = normalize_cols((Vk[:, col_k] + sig * 2.5 * rng.normal(size=d))[:, None])[:, 0]
                hop_seeds.append(Vk)
            else:
                hop_seeds.append(normalize_cols(V_b + sig * rng.normal(size=(d, n))))
    hop_arr = np.stack(hop_seeds, axis=0)
    hop_sched = (200.0, 1000.0, 5000.0, 25000.0, 150000.0, 1000000.0) if M >= 200 else (40.0, 200.0, 1000.0, 5000.0, 30000.0, 200000.0)
    V_hop_out, mvs_hop = eng.run_multistart(hop_arr, betas=hop_sched, iters_per_stage=180, mode="linear")
    order_h = np.argsort(mvs_hop)[::-1]
    for k in order_h[:16]:
        cands.append((float(mvs_hop[int(k)]), V_hop_out[int(k)]))

    cands.sort(key=lambda x: x[0], reverse=True)

    # Stage 3: Clarabel Levenberg-Marquardt minimax SQP polish on top 6 distinct basins
    best_unc_V = cands[0][1]
    best_unc_rep = audit_kkt(best_unc_V, combos)
    polished_basins: list[float] = []
    seen_pol: list[float] = []
    for val, V in cands[:40]:
        if any(abs(val - s) < 2e-6 * max(val, 1e-4) for s in seen_pol):
            continue
        seen_pol.append(val)
        Vp, rep = sqp_polish(V, combos, max_iters=180)
        pv = rep["min_vol"]
        if not any(abs(pv - b) < 1e-7 * max(pv, 1e-4) for b in polished_basins):
            polished_basins.append(pv)
        if pv > best_unc_rep["min_vol"]:
            best_unc_V = Vp
            best_unc_rep = rep
        if len(seen_pol) >= 6:
            break

    # Stage 4: Uniformly-Tight (FUNTF) constrained search (sm_89 tight_pen + Naimark duals + best_unc projection)
    t_seeds = generate_equivariant_seeds(d, n, B_tight, rng, frac_equiv=0.65)
    t_list = [project_funtf(best_unc_V, iters=100)]
    for ds in funtf_dual_seeds:
        t_list.append(project_funtf(ds, iters=100))
    t_inits = np.concatenate([np.stack(t_list, axis=0), t_seeds], axis=0)
    t_sched = (10.0, 50.0, 250.0, 1200.0, 6000.0, 30000.0) if M < 400 else (50.0, 250.0, 1200.0, 6000.0, 30000.0, 150000.0)
    V_t_out, mvs_t = eng.run_multistart(t_inits, betas=t_sched, iters_per_stage=160, tight_pen=25.0, mode="linear")
    order_t = np.argsort(mvs_t)[::-1]

    best_funtf_V = project_funtf(best_unc_V, iters=120)
    best_funtf_rep = audit_kkt(best_funtf_V, combos)
    funtf_cands = [best_funtf_V] + [project_funtf(ds, iters=120) for ds in funtf_dual_seeds]
    for k in order_t[:12]:
        funtf_cands.append(project_funtf(V_t_out[int(k)], iters=100))

    seen_f: list[float] = []
    for Vf0 in funtf_cands:
        v0 = float(np.min(audit_kkt(Vf0, combos)["min_vol"]))
        if any(abs(v0 - s) < 1e-6 for s in seen_f):
            continue
        seen_f.append(v0)
        Vf, rep_f = tight_sqp_polish(Vf0, combos, max_iters=140)
        if rep_f["uniform_tightness_err"] < 1e-6 and rep_f["min_vol"] > best_funtf_rep["min_vol"]:
            best_funtf_V = Vf
            best_funtf_rep = rep_f
        if len(seen_f) >= 6:
            break

    # If unconstrained itself is uniformly tight, ensure FUNTF >= unconstrained
    if best_unc_rep["uniform_tightness_err"] < 1e-6 and best_unc_rep["min_vol"] > best_funtf_rep["min_vol"]:
        best_funtf_V = best_unc_V.copy()
        best_funtf_rep = best_unc_rep.copy()

    # Stage 5: Exact 9-decimal integer rational arena witness
    q9 = optimize_quantized_9dec(best_unc_V, decimals=9, n_rotations=8, seed=1000 * d + n)

    gain_pct = 100.0 * (best_unc_rep["min_vol"] - best_funtf_rep["min_vol"]) / max(best_funtf_rep["min_vol"], 1e-15)
    summary_rec: dict[str, Any] = {
        "d": d,
        "n": n,
        "is_p65_live": (d, n) in P65_INSTANCES,
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "live_p65_score": live_score,
        "unconstrained": best_unc_rep,
        "orbit_partition": _orbit_partition(best_unc_V),
        "distinct_polished_basins": [round(x, 12) for x in sorted(polished_basins, reverse=True)[:5]],
        "funtf_min_vol": best_funtf_rep["min_vol"],
        "funtf_tight_err": best_funtf_rep["uniform_tightness_err"],
        "tightness_breaking_gain_pct": round(gain_pct, 4),
        "breaks_uniform_tightness": bool(gain_pct > 1e-3 and not best_unc_rep["is_uniform_tight"]),
        "quantized_9dec_score_1e18": q9["score_1e18"],
        "quantized_9dec_score_float": q9["score_float"],
    }
    return best_unc_V, best_funtf_V, summary_rec, q9


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    out_frames = root / "artifacts" / "frames"
    out_q9 = root / "artifacts" / "quantized_9dec"
    out_frames.mkdir(parents=True, exist_ok=True)
    out_q9.mkdir(parents=True, exist_ok=True)

    # Load live p65 benchmark scores purely for comparison reporting (never as seeds!)
    live_map: dict[tuple[int, int], float] = {}
    snap_path = root / "data" / "minmaxarena_p65_snapshot.json"
    if snap_path.exists():
        snap = json.loads(snap_path.read_text(encoding="utf-8"))
        for inst in snap["instances"]:
            key = (int(inst["parameters"]["d"]), int(inst["parameters"]["n"]))
            live_map[key] = int(inst["scoreStored"]) / 1e18

    # Solve in ascending n, d order so Naimark duals (n-d, n) can cross-seed FUNTF baselines cleanly!
    all_targets = sorted(set(P65_INSTANCES) | set(EXTENDED_INSTANCES), key=lambda x: (x[1], x[0]))
    rng = np.random.default_rng(20261214)

    funtf_cache: dict[tuple[int, int], np.ndarray] = {}
    results: list[dict[str, Any]] = []

    print(f"=== PHASE 2 FRONTIER CAMPAIGN: {len(all_targets)} INSTANCES (11 live p65 + 9 extended) ===")
    with CudaSm89Engine() as eng:
        print(f"GPU Engine: {eng.device_name}")
        for d, n in all_targets:
            dual_seeds: list[np.ndarray] = []
            if (n - d, n) in funtf_cache:
                dual_seeds.append(naimark_dual_funtf(funtf_cache[(n - d, n)]))
            V_unc, V_funtf, rec, q9 = solve_one_instance(
                eng, d, n, live_map.get((d, n)), dual_seeds, rng
            )
            funtf_cache[(d, n)] = V_funtf

            np.save(out_frames / f"unc_d{d}_n{n}.npy", V_unc)
            np.save(out_frames / f"funtf_d{d}_n{n}.npy", V_funtf)
            (out_q9 / f"p65_d{d}_n{n}.json").write_text(json.dumps(q9, indent=2), encoding="utf-8")
            results.append(rec)

            u = rec["unconstrained"]
            live_s = live_map.get((d, n))
            live_tag = ""
            if live_s is not None:
                diff = u["min_vol"] - live_s
                if diff > 1e-11:
                    live_tag = f" [BEAT LIVE +{diff:.3e}!]"
                elif abs(diff) <= 1e-9:
                    live_tag = " [MATCH LIVE]"
                else:
                    live_tag = f" [{100.0 * u['min_vol'] / live_s:.2f}% live]"

            print(
                f"({d},{n:2d}) {'P65' if rec['is_p65_live'] else 'EXT'} | "
                f"UNC={u['min_vol']:.12f}{live_tag:16s} | FUNTF={rec['funtf_min_vol']:.10f} "
                f"(gain={rec['tightness_breaking_gain_pct']:+7.3f}%) | "
                f"TowerUB={u['tower_ub']:.8f} | act={u['active_count']:3d} | KKT={u['kkt_residual']:.1e} "
                f"| orb={rec['orbit_partition']} | {rec['elapsed_sec']:.1f}s"
            )

        # Second-pass FUNTF Naimark dual cross-check for any pair (d, n) <-> (n-d, n) solved in reverse order
        for rec in results:
            d, n = rec["d"], rec["n"]
            if (n - d, n) in funtf_cache and (n - d) > d:
                dual_cand = naimark_dual_funtf(funtf_cache[(n - d, n)])
                combos = all_subsets(n, d)
                Vf, rep_f = tight_sqp_polish(dual_cand, combos, max_iters=120)
                if rep_f["uniform_tightness_err"] < 1e-6 and rep_f["min_vol"] > rec["funtf_min_vol"] + 1e-9:
                    print(f"  [Naimark FUNTF update] ({d},{n}): {rec['funtf_min_vol']:.10f} -> {rep_f['min_vol']:.10f}")
                    rec["funtf_min_vol"] = rep_f["min_vol"]
                    rec["funtf_tight_err"] = rep_f["uniform_tightness_err"]
                    u_min = rec["unconstrained"]["min_vol"]
                    gain = 100.0 * (u_min - rep_f["min_vol"]) / max(rep_f["min_vol"], 1e-15)
                    rec["tightness_breaking_gain_pct"] = round(gain, 4)
                    rec["breaks_uniform_tightness"] = bool(gain > 1e-3 and not rec["unconstrained"]["is_uniform_tight"])
                    np.save(out_frames / f"funtf_d{d}_n{n}.npy", Vf)

    summary_path = root / "artifacts" / "frontier_summary.json"
    summary_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved 20-instance frontier summary to {summary_path}")


if __name__ == "__main__":
    main()
