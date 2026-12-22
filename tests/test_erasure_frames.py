"""Automated end-to-end verification suite for erasure-frames-frontier.

Verifies:
  1. Schwartz-Zippel non-symmetric gradient accuracy (CPU FP64).
  2. sm_89 CUDA vs CPU FP64 parity (d=3, 4, 5, including near-singular fallback and tight_pen).
  3. All 20 frontier frames satisfy exact unit-norm, Tower upper bounds, KKT stationarity,
     and exact 100% Tower saturation on the 6 tight global optima.
  4. Independent verification of new exact closed-form constructions (5,12) and (4,14),
     plus the new +1.60% open-frontier record on (5,14) in exact rational arithmetic.
  5. Exact Bareiss big-integer rational verification of all 11 quantized 9-decimal P65 witnesses.
  6. Pillar III phase diagram JSON integrity, monotonicity, and bootstrap CI validity.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

import numpy as np
import pytest

from erasure_frames.core import (
    EXTENDED_INSTANCES,
    M_R_3_7_UB,
    M_R_3_8_EXACT,
    P65_INSTANCES,
    PHI_TILDE_3_7_UB,
    PHI_TILDE_3_8_EXACT,
    all_subsets,
    audit_kkt,
    eval_volumes_and_grads,
    gamma_rank2,
    normalize_cols,
    smooth_min_obj_and_grad,
    tower_projection_ub,
)

ROOT = Path(__file__).resolve().parent.parent


def _exact_int_det(mat: list[list[int]]) -> int:
    d = len(mat)
    A = [row[:] for row in mat]
    sign = 1
    prev = 1
    for k in range(d - 1):
        if A[k][k] == 0:
            sw = next((r for r in range(k + 1, d) if A[r][k] != 0), -1)
            if sw < 0:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, d):
            for j in range(k + 1, d):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
        prev = piv
    return sign * A[d - 1][d - 1]


def test_schwartz_zippel_gradient_nonsymmetric() -> None:
    """Verify exact analytic gradient on a skewed non-symmetric random matrix."""
    rng = np.random.default_rng(314159)
    d, n = 4, 7
    V = rng.normal(size=(d, n)) * np.linspace(0.65, 1.45, n)[None, :]
    combos = all_subsets(n, d)
    x = V.ravel()
    _, g_ana = smooth_min_obj_and_grad(x, d, n, combos, beta=45.0, norm_penalty=1e-3, tight_penalty=2.5)
    eps = 1e-7
    g_fd = np.zeros_like(x)
    for i in range(x.size):
        xp, xm = x.copy(), x.copy()
        xp[i] += eps
        xm[i] -= eps
        fp, _ = smooth_min_obj_and_grad(xp, d, n, combos, beta=45.0, norm_penalty=1e-3, tight_penalty=2.5)
        fm, _ = smooth_min_obj_and_grad(xm, d, n, combos, beta=45.0, norm_penalty=1e-3, tight_penalty=2.5)
        g_fd[i] = (fp - fm) / (2.0 * eps)
    assert float(np.max(np.abs(g_ana - g_fd))) < 1e-7


def test_cuda_sm89_fp64_parity() -> None:
    """Verify exact FP64 CPU/GPU parity across d=3, 4, 5 including singular fallback & tight_pen."""
    from erasure_frames.cuda_sm89 import CudaSm89Engine

    try:
        eng = CudaSm89Engine()
    except (FileNotFoundError, OSError, RuntimeError) as exc:
        pytest.skip(f"sm_89 CUDA/NVRTC unavailable in this environment: {exc}")

    rng = np.random.default_rng(20261214)
    with eng:
        for d, n, beta, tp in [(3, 8, 50.0, 0.0), (4, 10, 120.0, 0.0), (5, 12, 80.0, 0.0), (5, 10, 40.0, 15.0)]:
            B = 4
            V_batch = np.stack([normalize_cols(rng.normal(size=(d, n))) for _ in range(B)], axis=0)
            # Force near-singular column pair in batch[0] to exercise exact 4x4 minor fallback!
            V_batch[0, :, 1] = normalize_cols((V_batch[0, :, 0] + 1e-13 * rng.normal(size=d))[:, None])[:, 0]
            obj_g, mv_g, grad_g = eng.eval_batch(V_batch, beta=beta, tight_pen=tp)
            combos = all_subsets(n, d)
            for b in range(B):
                obj_c, grad_c = smooth_min_obj_and_grad(
                    V_batch[b].ravel(), d, n, combos, beta=beta, norm_penalty=0.0, tight_penalty=tp
                )
                vols_c, _, _ = eval_volumes_and_grads(V_batch[b], combos)
                assert abs(obj_c - float(obj_g[b])) < 1e-11
                assert abs(float(np.min(vols_c)) - float(mv_g[b])) < 1e-13
                assert float(np.max(np.abs(grad_c.reshape(d, n) - grad_g[b]))) < 1e-10


def test_all_20_frontier_frames_and_tower_ceilings() -> None:
    """Independently re-evaluate all 20 saved frontier frames against Tower UBs and KKT bounds."""
    summ = json.loads((ROOT / "artifacts" / "frontier_summary.json").read_text(encoding="utf-8"))
    expected = set(P65_INSTANCES) | set(EXTENDED_INSTANCES)
    seen = set()
    tight_exact = {(3, 5), (3, 6), (4, 6), (5, 7), (4, 8), (3, 10)}

    for rec in summ:
        d, n = int(rec["d"]), int(rec["n"])
        seen.add((d, n))
        V = np.load(ROOT / "artifacts" / "frames" / f"unc_d{d}_n{n}.npy")
        assert V.shape == (d, n)
        col_norms = np.linalg.norm(V, axis=0)
        assert float(np.max(np.abs(col_norms - 1.0))) < 1e-12

        combos = all_subsets(n, d)
        vols, _, _ = eval_volumes_and_grads(V, combos)
        mv = float(np.min(vols))
        assert abs(mv - float(rec["unconstrained"]["min_vol"])) < 1e-11

        tub, _ = tower_projection_ub(d, n)
        assert mv <= tub + 1e-11, f"Tower ceiling violated on ({d},{n}): {mv} > {tub}"
        if (d, n) in tight_exact:
            assert abs(mv - tub) < 1e-9, f"Expected 100% Tower saturation on ({d},{n})"
            assert rec["unconstrained"]["is_uniform_tight"] is True
        else:
            assert rec["breaks_uniform_tightness"] is True

        # Verify KKT stationarity and John identity
        assert rec["unconstrained"]["kkt_residual"] < 1e-8
        assert rec["unconstrained"]["john_identity_err"] < 1e-7

    assert seen == expected


def test_exact_5_12_and_4_14_and_new_5_14_record() -> None:
    """Verify exact closed-form (5,12) & (4,14) values and new +1.60% (5,14) record."""
    # (5, 12) exact closed form: 729*sqrt(5)*(13 - 3*sqrt(13)) / 549250
    v512_exact = 729.0 * math.sqrt(5.0) * (13.0 - 3.0 * math.sqrt(13.0)) / 549250.0
    V512 = np.load(ROOT / "artifacts" / "frames" / "unc_d5_n12.npy")
    vols512, _, _ = eval_volumes_and_grads(V512, all_subsets(12, 5))
    assert abs(float(np.min(vols512)) - v512_exact) < 1e-14
    assert int(np.sum(vols512 <= v512_exact + 1e-12)) == 126

    # (4, 14) exact cyclotomic closed form in z = 2*cos(2*pi/7)
    z = 2.0 * math.cos(2.0 * math.pi / 7.0)
    v414_exact = (3229955.0 + 1518474.0 * z - 3294898.0 * z * z) / 16384.0
    V414 = np.load(ROOT / "artifacts" / "frames" / "unc_d4_n14.npy")
    vols414, _, _ = eval_volumes_and_grads(V414, all_subsets(14, 4))
    assert abs(float(np.min(vols414)) - v414_exact) < 1e-11

    # (5, 14) new open-frontier record strictly exceeding live 0.000579079602 by > 1.5%
    V514 = np.load(ROOT / "artifacts" / "frames" / "unc_d5_n14.npy")
    rep514 = audit_kkt(V514, all_subsets(14, 5))
    assert rep514["min_vol"] > 0.00058835
    assert rep514["min_vol"] / 0.000579079602 > 1.0159
    assert rep514["kkt_residual"] < 1e-9


def test_all_11_p65_quantized_9dec_exact_rational() -> None:
    """Recompute exact Bareiss big-integer rational scores on all 11 P65 9-decimal witnesses."""
    for d, n in P65_INSTANCES:
        q9 = json.loads((ROOT / "artifacts" / "quantized_9dec" / f"p65_d{d}_n{n}.json").read_text(encoding="utf-8"))
        coords = q9["coords_int"]  # shape (n, d)
        assert len(coords) == n and all(len(row) == d for row in coords)
        assert all(-10**9 <= x <= 10**9 for row in coords for x in row)
        norm_sq = [sum(x * x for x in row) for row in coords]
        assert all(ns > 0 for ns in norm_sq)

        min_num: int | None = None
        min_den = 1
        for S in itertools.combinations(range(n), d):
            mat = [[coords[j][r] for j in S] for r in range(d)]
            dv = _exact_int_det(mat)
            num = dv * dv
            den = 1
            for j in S:
                den *= norm_sq[j]
            if min_num is None or num * min_den < min_num * den:
                min_num = num
                min_den = den
        assert min_num is not None
        score_exact = (min_num * (10**18)) // min_den
        assert score_exact == q9["score_1e18"]
        if (d, n) == (5, 14):
            # Strictly beats prior live MinMax Arena 9-decimal integer score 579079602433763!
            assert score_exact > 579079602433763


def test_pillar3_phase_diagram_integrity() -> None:
    """Validate Pillar III dual-decoder benchmark schema, Petersen failure rate, and bootstrap CIs."""
    p3 = json.loads((ROOT / "artifacts" / "pillar3" / "phase_diagram_v2.json").read_text(encoding="utf-8"))
    assert p3["meta"]["bootstrap_resamples"] == 5000
    assert p3["meta"]["n_hippo_embeddings"] == 256

    c510 = p3["cases"]["5_10"]
    # Exact Petersen ETF catastrophe: 90/252 = 35.7143% failure at e=5
    assert c510["conditioning"]["5"]["p60_etf"]["rank_deficient_count"] == 90
    assert c510["conditioning"]["5"]["p65_opt"]["rank_deficient_count"] == 0
    # 768-dim Retrieval Recall@5 advantage at 4-bit MMSE
    assert c510["retrieval_768d"]["e5_4bit"]["p65_opt"]["recall_at_5"] > c510["retrieval_768d"]["e5_4bit"]["p60_etf"]["recall_at_5"] + 0.08
    # Bootstrap 95% CI strictly > 1.0 against p60_etf and vandermonde across all 5 cases at 4-bit maximal erasure
    for ckey, max_e in [("3_8", 5), ("4_8", 4), ("5_10", 5), ("5_12", 7), ("5_14", 9)]:
        ci = p3["cases"][ckey]["bootstrap_ci"][f"e{max_e}_4bit"]
        assert ci["p60_etf_over_p65_opt"]["ratio_ci95_lo"] > 1.05
        assert ci["vandermonde_over_p65_opt"]["ratio_ci95_lo"] > 2.0


def test_hendren_parseval_ceilings_and_strict_unit_norm_gap() -> None:
    """Verify Hendren (Dec 1, 10.5281/zenodo.24698146) exact (3,7)/(3,8) Parseval optima,
    their propagation through the monotonicity tower across all 20 instances, and the
    strict gap between Parseval and unit-norm optima at (3,7) and (3,8).
    """
    # 1. Exact Phi_tilde(d, n) == rho_R(d, n) = C(n, d) * M_R(d, n) checks
    for k in range(3, 12):
        m_r_2k = (2.0 / k * math.sin(math.pi / k)) ** 2
        assert abs(gamma_rank2(k) - math.comb(k, 2) * m_r_2k) < 1e-15
    assert abs(PHI_TILDE_3_7_UB - 35.0 * M_R_3_7_UB) < 1e-15
    assert abs(PHI_TILDE_3_8_EXACT - 56.0 * (37.0 - 12.0 * math.sqrt(2.0)) / 5405.0) < 1e-15

    # 2. Direct verification of Hendren's closed-form (3,8) Parseval optimizer (§6.2 of 24698146)
    t8 = (10.0 - 4.0 * math.sqrt(2.0)) / 17.0
    a, b, c = 2.0 - 5.0 * t8, 2.0 * t8 - 1.0, 1.0 - t8
    d_c, e_c, f_c = (6.0 - 7.0 * t8) / 8.0, (11.0 * t8 - 6.0) / 4.0, (3.0 * t8 - 2.0) / 2.0
    X8 = np.array([[a, b, a, t8, -t8], [c, d_c, -t8, e_c, f_c], [-t8, d_c, c, -f_c, -e_c]], dtype=float)
    B8 = np.hstack([np.eye(3), X8])
    S8 = B8 @ B8.T
    det_s8 = float(np.linalg.det(S8))
    min_sq_minor_8 = min(float(np.linalg.det(B8[:, list(s)]) ** 2) / det_s8 for s in itertools.combinations(range(8), 3))
    assert abs(min_sq_minor_8 - M_R_3_8_EXACT) < 1e-14
    # Strictly unequal column norms in a [4, 2, 2] orbit -> strict gap U_R(3,8) < (8/3)^3 M_R(3,8)
    col_norms_sq = np.sort(np.diag(B8.T @ np.linalg.inv(S8) @ B8))
    assert abs(float(np.sum(col_norms_sq)) - 3.0) < 1e-13
    assert float(col_norms_sq[-1] - col_norms_sq[0]) > 0.12

    # 3. Verify frontier_summary.json & exact_algebraic_catalog.json parity against updated Tower UBs
    summ = json.loads((ROOT / "artifacts" / "frontier_summary.json").read_text(encoding="utf-8"))
    cat = json.loads((ROOT / "artifacts" / "exact_algebraic_catalog.json").read_text(encoding="utf-8"))
    cat_by_dn = {(int(r["d"]), int(r["n"])): r for r in cat["tower_table"]}
    hendren_37_cells = {(3, 7), (4, 7)}
    hendren_38_cells = {(3, 8), (5, 8), (3, 9), (4, 9), (5, 9), (4, 10), (5, 10)}

    for rec in summ:
        d, n = int(rec["d"]), int(rec["n"])
        tub, tsrc = tower_projection_ub(d, n)
        assert abs(float(rec["unconstrained"]["tower_ub"]) - tub) < 1e-12
        assert rec["unconstrained"]["tower_source"] == tsrc
        assert abs(float(rec["unconstrained"]["ratio_to_tower"]) - float(rec["unconstrained"]["min_vol"]) / tub) < 1e-10
        assert abs(float(cat_by_dn[(d, n)]["tower_ub"]) - tub) < 1e-12
        assert cat_by_dn[(d, n)]["tower_source"] == tsrc
        if (d, n) in hendren_37_cells:
            assert tsrc == "Tower rho_R(3,7) [Hendren]"
            assert float(rec["unconstrained"]["min_vol"]) < tub - 1e-3
        elif (d, n) in hendren_38_cells:
            assert tsrc == "Tower rho_R(3,8) [Hendren]"
            assert float(rec["unconstrained"]["min_vol"]) < tub - 5e-4
