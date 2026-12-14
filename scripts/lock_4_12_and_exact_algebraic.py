"""Lock (4, 12) cleanly, save exact closed-form (5, 12) frame, and extract exact
algebraic structure of (4, 10), (4, 12), (4, 14), and the new record (5, 14).
"""

from __future__ import annotations

import json
import math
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


def _orbit_partition(V: np.ndarray) -> list[int]:
    absG = np.abs(V.T @ V)
    sigs = [tuple(round(float(x), 3) for x in sorted(absG[i])) for i in range(V.shape[1])]
    cnts: dict[tuple[float, ...], int] = {}
    for s in sigs:
        cnts[s] = cnts.get(s, 0) + 1
    return sorted(cnts.values(), reverse=True)


def build_exact_5_12() -> np.ndarray:
    """Exact closed-form (5, 12) frame in Q(sqrt(3), sqrt(5), sqrt(13)) with 126 active 5-tuples
    achieving V_min = 729 * sqrt(5) * (13 - 3*sqrt(13)) / 549250 = 0.006479851665428455...
    """
    t = (3.0 + math.sqrt(13.0)) / 2.0
    u = (t - 2.0) / math.sqrt(3.0)
    X = (1.0 + math.sqrt(5.0)) / 2.0
    Y = ((t * t - 1.0) * (X - 1.0)) / (1.0 - u * u)
    S = X + Y + t * t
    zA = math.sqrt(1.0 / S)
    r1B = math.sqrt(X) * zA
    r2B = math.sqrt(Y) * zA
    r1A = t * r1B
    r2A = u * r2B
    zB = t * zA
    cols = []
    for s in (1.0, -1.0):
        for j in range(3):
            t1 = -math.pi * j / 3.0
            t2 = math.pi * j / 3.0
            cols.append(
                [
                    r1A * math.cos(t1),
                    r1A * math.sin(t1),
                    s * r2A * math.cos(t2),
                    s * r2A * math.sin(t2),
                    ((-1.0) ** j) * zA,
                ]
            )
    for s in (1.0, -1.0):
        for j in range(3):
            t1 = -math.pi * (j + 1) / 3.0
            t2 = math.pi * (5 + 2 * j) / 6.0
            cols.append(
                [
                    r1B * math.cos(t1),
                    r1B * math.sin(t1),
                    s * r2B * math.cos(t2),
                    s * r2B * math.sin(t2),
                    ((-1.0) ** (j + 1)) * zB,
                ]
            )
    return normalize_cols(np.array(cols, dtype=np.float64).T)


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    sp_path = root / "artifacts" / "frontier_summary.json"
    summ = json.loads(sp_path.read_text(encoding="utf-8"))

    # 1. Save exact closed-form (5, 12) + best 9-decimal exact rational witness
    V512 = build_exact_5_12()
    rep512 = audit_kkt(V512, all_subsets(12, 5))
    q9_512 = optimize_quantized_9dec(V512, decimals=9, n_rotations=40, seed=5012)
    print(
        f"[Exact (5,12)] V_min={rep512['min_vol']:.16f} | act={rep512['active_count']} "
        f"| KKT={rep512['kkt_residual']:.2e} | q9_1e18={q9_512['score_1e18']} (live=6479851665321229)"
    )
    np.save(root / "artifacts" / "frames" / "unc_d5_n12.npy", V512)
    (root / "artifacts" / "quantized_9dec" / "p65_d5_n12.json").write_text(
        json.dumps(q9_512, indent=2), encoding="utf-8"
    )
    for r in summ:
        if r["d"] == 5 and r["n"] == 12:
            r["unconstrained"] = rep512
            r["orbit_partition"] = _orbit_partition(V512)
            r["quantized_9dec_score_1e18"] = q9_512["score_1e18"]
            r["quantized_9dec_score_float"] = q9_512["score_float"]

    # 2. Clean-room lock of (4, 12) across all 3 projective C_4 pairs [(1,1), (1,3), (3,3)] (B=4096)
    rng = np.random.default_rng(20261224)
    base_t = (math.pi / 4.0) * np.arange(4, dtype=np.float64)
    pairs = [(1, 1), (1, 3), (3, 3)]
    inits = []
    pair_tags = []
    for idx in range(4096):
        h1, h2 = pairs[idx % 3]
        pair_tags.append((h1, h2))
        V = np.zeros((4, 12), dtype=np.float64)
        for orb in range(3):
            al = float(rng.uniform(0.10, math.pi / 2.0 - 0.10))
            r1, r2 = math.cos(al), math.sin(al)
            phi1 = 0.0 if orb == 0 else float(rng.uniform(0.0, 2.0 * math.pi))
            phi2 = 0.0 if orb == 0 else float(rng.uniform(0.0, 2.0 * math.pi))
            a1 = h1 * base_t + phi1
            a2 = h2 * base_t + phi2
            V[0, orb * 4 : (orb + 1) * 4] = r1 * np.cos(a1)
            V[1, orb * 4 : (orb + 1) * 4] = r1 * np.sin(a1)
            V[2, orb * 4 : (orb + 1) * 4] = r2 * np.cos(a2)
            V[3, orb * 4 : (orb + 1) * 4] = r2 * np.sin(a2)
        inits.append(normalize_cols(V))
    inits_arr = np.stack(inits, axis=0)

    with CudaSm89Engine() as eng:
        V_out, mvs = eng.run_multistart(
            inits_arr,
            betas=(400.0, 1600.0, 6400.0, 25000.0, 100000.0, 500000.0, 2500000.0),
            iters_per_stage=220,
            mode="linear",
        )
        order = np.argsort(mvs)[::-1]
        print(
            "Top 6 GPU (4,12):",
            [(round(float(mvs[int(i)]), 10), pair_tags[int(i)]) for i in order[:6]],
        )
        combos412 = all_subsets(12, 4)
        best_V, best_rep = sqp_polish(V_out[int(order[0])], combos412, max_iters=220)
        print(
            f"[Lock (4,12)] SQP={best_rep['min_vol']:.12f} | act={best_rep['active_count']} "
            f"| KKT={best_rep['kkt_residual']:.2e} | orb={_orbit_partition(best_V)}"
        )
        if best_rep["min_vol"] > 0.00613:
            np.save(root / "artifacts" / "frames" / "unc_d4_n12.npy", best_V)
            q9_412 = optimize_quantized_9dec(best_V, decimals=9, n_rotations=24, seed=4012)
            (root / "artifacts" / "quantized_9dec" / "p65_d4_n12.json").write_text(
                json.dumps(q9_412, indent=2), encoding="utf-8"
            )
            for r in summ:
                if r["d"] == 4 and r["n"] == 12:
                    r["unconstrained"] = best_rep
                    r["orbit_partition"] = _orbit_partition(best_V)
                    r["quantized_9dec_score_1e18"] = q9_412["score_1e18"]
                    r["quantized_9dec_score_float"] = q9_412["score_float"]
                    gain = 100.0 * (best_rep["min_vol"] - r["funtf_min_vol"]) / max(r["funtf_min_vol"], 1e-15)
                    r["tightness_breaking_gain_pct"] = round(gain, 4)
                    r["breaks_uniform_tightness"] = bool(gain > 1e-3 and not best_rep["is_uniform_tight"])
            print(f"  Saved locked (4,12) q9_1e18={q9_412['score_1e18']} (live=6130990397376447)!")

    sp_path.write_text(json.dumps(summ, indent=2), encoding="utf-8")

    # 3. Print aligned structure of (4, 10), (4, 14), and NEW RECORD (5, 14)
    for d, n in [(4, 10), (4, 14), (5, 14)]:
        V = np.load(root / "artifacts" / "frames" / f"unc_d{d}_n{n}.npy")
        evals, evecs = np.linalg.eigh(V @ V.T)
        Va = evecs.T @ V
        print(f"\n=== ALIGNED ({d}, {n}) eigs={np.round(evals, 10).tolist()} ===")
        for j in range(n):
            if d == 4:
                r1 = math.hypot(Va[0, j], Va[1, j])
                r2 = math.hypot(Va[2, j], Va[3, j])
                t1 = math.degrees(math.atan2(Va[1, j], Va[0, j]))
                t2 = math.degrees(math.atan2(Va[3, j], Va[2, j]))
                print(f"  v{j:2d}: r1={r1:.9f} (t1={t1:+7.2f}) | r2={r2:.9f} (t2={t2:+7.2f})")
            else:
                print(f"  v{j:2d}: {[round(float(x), 7) for x in Va[:, j]]}")


if __name__ == "__main__":
    main()
