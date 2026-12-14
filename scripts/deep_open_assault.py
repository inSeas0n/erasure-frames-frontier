"""Focused deep multi-temperature representation + basin-hopping assault on all 7 open p65 instances.

Tests EVERY valid (p, n_poles in {0,1,2,3}, anti in {False,True}) cyclic/dihedral representation
across temperatures b50, b400, b2500 + multi-round GPU basin-hopping + Clarabel SQP polish.
Updates artifacts/frames/ and artifacts/frontier_summary.json strictly when min_vol improves.
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np

from erasure_frames.core import (
    all_subsets,
    audit_kkt,
    normalize_cols,
    optimize_quantized_9dec,
    sqp_polish,
)
from erasure_frames.cuda_sm89 import CudaSm89Engine
from erasure_frames.equivariant import generate_p_family_seeds


def _orbit_partition(V: np.ndarray) -> list[int]:
    absG = np.abs(V.T @ V)
    sigs = [tuple(round(float(x), 3) for x in sorted(absG[i])) for i in range(V.shape[1])]
    counts: dict[tuple[float, ...], int] = {}
    for s in sigs:
        counts[s] = counts.get(s, 0) + 1
    return sorted(counts.values(), reverse=True)


def generate_broad_poles_seeds(d: int, n: int, B: int, rng: np.random.Generator) -> np.ndarray:
    """Cover ALL (p, n_poles in {0,1,2}, anti in {False,True}) plus general 3-pole & D_2/V_4 splits."""
    decomps: list[tuple[int, int, bool]] = []
    for n_poles in (0, 1, 2):
        rem = n - n_poles
        for p in range(3, rem + 1):
            if rem % p == 0:
                decomps.append((p, n_poles, False))
                decomps.append((p, n_poles, True))
    per = max(48, B // max(len(decomps), 1))
    batches = [
        generate_p_family_seeds(d, n, p, npoles, anti, per, rng, jitter_frac=0.10)
        for p, npoles, anti in decomps
    ]
    # Also add n_poles=2 with opposite/general axes for d=4,5 (e.g., 2 orthogonal poles + C_p orbits!)
    extra: list[np.ndarray] = []
    for p in range(3, n - 1):
        if (n - 2) % p == 0:
            base = generate_p_family_seeds(d, n, p, 2, True, 64, rng, jitter_frac=0.0)
            for k in range(base.shape[0]):
                V = base[k].copy()
                # Try pure orthogonal coordinate poles e_0, e_1 or random pair in R^2
                if k % 2 == 0:
                    V[:, 0] = 0.0
                    V[0, 0] = 1.0
                    V[:, 1] = 0.0
                    V[min(1, d - 1), 1] = 1.0
                extra.append(normalize_cols(V))
    # Also add 3-pole + C_p when (n - 3) divisible by p >= 3
    for p in range(3, n - 2):
        if (n - 3) % p == 0:
            m_orb = (n - 3) // p
            for anti in (False, True):
                base_t = ((math.pi / p) if anti else (2.0 * math.pi / p)) * np.arange(p, dtype=np.float64)
                freqs = [h for h in range(1, p) if h % 2 == 1] if anti else list(range(1, (p + 1) // 2))
                if not freqs:
                    continue
                for idx in range(48):
                    V = np.zeros((d, n), dtype=np.float64)
                    # 3 poles forming a triangle/simplex in first 2-3 dims
                    for c in range(3):
                        V[:, c] = rng.normal(size=d)
                    col = 3
                    for _ in range(m_orb):
                        if d == 3:
                            h = freqs[idx % len(freqs)]
                            z = float(rng.uniform(-0.9, 0.9))
                            r = math.sqrt(max(1 - z * z, 1e-6))
                            ang = h * base_t + float(rng.uniform(0, 2 * math.pi))
                            V[0, col : col + p] = z
                            V[1, col : col + p] = r * np.cos(ang)
                            V[2, col : col + p] = r * np.sin(ang)
                        else:
                            h1 = freqs[idx % len(freqs)]
                            h2 = freqs[(idx // len(freqs)) % len(freqs)]
                            a1 = h1 * base_t + float(rng.uniform(0, 2 * math.pi))
                            a2 = h2 * base_t + float(rng.uniform(0, 2 * math.pi))
                            if d == 4:
                                al = float(rng.uniform(0.15, math.pi / 2 - 0.15))
                                V[0, col : col + p] = math.cos(al) * np.cos(a1)
                                V[1, col : col + p] = math.cos(al) * np.sin(a1)
                                V[2, col : col + p] = math.sin(al) * np.cos(a2)
                                V[3, col : col + p] = math.sin(al) * np.sin(a2)
                            else:
                                w = rng.normal(size=3)
                                w /= max(float(np.linalg.norm(w)), 1e-12)
                                V[0, col : col + p] = w[0]
                                V[1, col : col + p] = abs(w[1]) * np.cos(a1)
                                V[2, col : col + p] = abs(w[1]) * np.sin(a1)
                                V[3, col : col + p] = abs(w[2]) * np.cos(a2)
                                V[4, col : col + p] = abs(w[2]) * np.sin(a2)
                        col += p
                    extra.append(normalize_cols(V))
    if extra:
        batches.append(np.stack(extra, axis=0))
    arr = np.concatenate(batches, axis=0)
    if arr.shape[0] > B:
        keep = rng.choice(arr.shape[0], size=B, replace=False)
        arr = arr[keep]
    return arr


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    frames_dir = root / "artifacts" / "frames"
    q9_dir = root / "artifacts" / "quantized_9dec"
    summary_path = root / "artifacts" / "frontier_summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    by_key = {(r["d"], r["n"]): r for r in summary}

    open_targets = [
        (3, 12, 2048),
        (4, 10, 2048),
        (4, 12, 2560),
        (4, 14, 2048),
        (5, 10, 2048),
        (5, 12, 1536),
        (5, 14, 1536),
    ]

    rng = np.random.default_rng(20261221)
    with CudaSm89Engine() as eng:
        print(f"=== DEEP OPEN-FRONTIER ASSAULT ({eng.device_name}) ===")
        for d, n, B in open_targets:
            t0 = time.perf_counter()
            combos = all_subsets(n, d)
            rec = by_key[(d, n)]
            live = rec["live_p65_score"]
            V_cur = np.load(frames_dir / f"unc_d{d}_n{n}.npy")
            cur_val = rec["unconstrained"]["min_vol"]

            seeds = generate_broad_poles_seeds(d, n, B, rng)
            # Also explicitly add 128 multi-scale kicks around current best!
            kicks = [V_cur]
            for j in range(127):
                sig = (0.01, 0.03, 0.08, 0.18, 0.35)[j % 5]
                if j % 4 == 3:
                    Vk = V_cur.copy()
                    c1 = int(rng.integers(0, n))
                    c2 = int(rng.integers(0, n))
                    Vk[:, c1] = normalize_cols((Vk[:, c1] + sig * 2.0 * rng.normal(size=d))[:, None])[:, 0]
                    Vk[:, c2] = normalize_cols((Vk[:, c2] + sig * 2.0 * rng.normal(size=d))[:, None])[:, 0]
                    kicks.append(Vk)
                else:
                    kicks.append(normalize_cols(V_cur + sig * rng.normal(size=(d, n))))
            pool = np.concatenate([np.stack(kicks, axis=0), seeds], axis=0)

            cands: list[tuple[float, np.ndarray]] = [(cur_val, V_cur)]
            for sched in [
                (50.0, 200.0, 800.0, 3200.0, 15000.0, 80000.0, 400000.0, 2000000.0),
                (500.0, 2000.0, 8000.0, 35000.0, 150000.0, 800000.0, 3500000.0),
            ]:
                V_out, mvs = eng.run_multistart(pool, betas=sched, iters_per_stage=200, mode="linear")
                order = np.argsort(mvs)[::-1]
                for k in order[:16]:
                    cands.append((float(mvs[int(k)]), V_out[int(k)]))

            # Round 2 basin-hopping from top 4 newly discovered basins!
            cands.sort(key=lambda x: x[0], reverse=True)
            top_b: list[np.ndarray] = []
            seen_b: list[float] = []
            for val, V in cands:
                if not any(abs(val - s) < 1e-6 * max(val, 1e-4) for s in seen_b):
                    seen_b.append(val)
                    top_b.append(V)
                if len(top_b) >= 4:
                    break
            hop2: list[np.ndarray] = []
            for Vb in top_b:
                hop2.append(Vb)
                for j in range(95):
                    sig = (0.01, 0.04, 0.10, 0.22)[j % 4]
                    hop2.append(normalize_cols(Vb + sig * rng.normal(size=(d, n))))
            V_h2, mvs_h2 = eng.run_multistart(
                np.stack(hop2, axis=0),
                betas=(300.0, 1500.0, 8000.0, 40000.0, 200000.0, 1200000.0, 5000000.0),
                iters_per_stage=220,
                mode="linear",
            )
            order_h2 = np.argsort(mvs_h2)[::-1]
            for k in order_h2[:12]:
                cands.append((float(mvs_h2[int(k)]), V_h2[int(k)]))

            cands.sort(key=lambda x: x[0], reverse=True)
            best_V = V_cur
            best_rep = audit_kkt(V_cur, combos)
            seen_p: list[float] = []
            for val, V in cands[:30]:
                if any(abs(val - s) < 1e-6 * max(val, 1e-4) for s in seen_p):
                    continue
                seen_p.append(val)
                Vp, rep = sqp_polish(V, combos, max_iters=220)
                if rep["min_vol"] > best_rep["min_vol"] + 1e-13:
                    best_V = Vp
                    best_rep = rep
                if len(seen_p) >= 6:
                    break

            dt = time.perf_counter() - t0
            improved = best_rep["min_vol"] > cur_val + 1e-11
            if improved:
                np.save(frames_dir / f"unc_d{d}_n{n}.npy", best_V)
                q9 = optimize_quantized_9dec(best_V, decimals=9, n_rotations=12, seed=2000 * d + n)
                (q9_dir / f"p65_d{d}_n{n}.json").write_text(json.dumps(q9, indent=2), encoding="utf-8")
                rec["unconstrained"] = best_rep
                rec["orbit_partition"] = _orbit_partition(best_V)
                rec["quantized_9dec_score_1e18"] = q9["score_1e18"]
                rec["quantized_9dec_score_float"] = q9["score_float"]
                gain = 100.0 * (best_rep["min_vol"] - rec["funtf_min_vol"]) / max(rec["funtf_min_vol"], 1e-15)
                rec["tightness_breaking_gain_pct"] = round(gain, 4)
                rec["breaks_uniform_tightness"] = bool(gain > 1e-3 and not best_rep["is_uniform_tight"])

            diff_live = best_rep["min_vol"] - live
            tag = (
                f"<<< BEAT LIVE +{diff_live:.3e} (+{100*diff_live/live:.3f}%)!!"
                if diff_live > 1e-11
                else ("== MATCH LIVE" if abs(diff_live) <= 1e-9 else f"({100*best_rep['min_vol']/live:.3f}% live)")
            )
            print(
                f"({d},{n:2d}) {dt:5.1f}s | prev={cur_val:.12f} -> best={best_rep['min_vol']:.12f} {tag} "
                f"| act={best_rep['active_count']:3d} | KKT={best_rep['kkt_residual']:.1e} | orb={_orbit_partition(best_V)}"
            )

    summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"Updated {summary_path}")


if __name__ == "__main__":
    main()
