"""Core mathematics, Clarabel minimax SQP, KKT/John audit, Grassmannian bounds,
and exact rational arena scoring for erasure-robust measurement frames V_min(d, n).
"""

from __future__ import annotations

import importlib
import itertools
import math
from fractions import Fraction
from typing import Any

import numpy as np
from scipy import sparse
from scipy.optimize import minimize

clarabel: Any = importlib.import_module("clarabel")

# Official MinMax Arena p65 11-instance catalog + live metadata (snapshot 2026-12-14)
P65_INSTANCES: tuple[tuple[int, int], ...] = (
    (3, 6),
    (3, 8),
    (3, 10),
    (3, 12),
    (4, 8),
    (4, 10),
    (4, 12),
    (4, 14),
    (5, 10),
    (5, 12),
    (5, 14),
)

# Extended low-redundancy & intermediate instances to map the full tightness-breaking phase boundary
EXTENDED_INSTANCES: tuple[tuple[int, int], ...] = (
    (3, 5),
    (4, 6),
    (3, 7),
    (4, 7),
    (3, 9),
    (4, 9),
    (5, 7),
    (5, 8),
    (5, 9),
)

# Known exact / certified Grassmannian invariants \tilde{\Phi}(d, n) = \rho_\R(d, n) = C(n, d) M_\R(d, n)
# (whitening equivalence & monotonicity established by Hendren, 10.5281/zenodo.24698146 Prop. 2.1
# and 10.5281/zenodo.24987005 Lemmas 2.1-2.3 & Thm. 5.6; unweighted (3,10)/(4,8) duals by zzzcy 2026):
#   - \rho_\R(3, 7): Hendren (Dec 1, 2026, Thm. 1.1) proves 0.086775419035 < sqrt(M_\R(3,7)) < 0.086775419051;
#     we use the outward-rounded upper endpoint for strictly sound certified upper bounds.
#   - \rho_\R(3, 8): Hendren (Dec 1, 2026, Thm. 1.1) proves exact M_\R(3, 8) = (37 - 12*sqrt(2)) / 5405,
#     sharpening the looser zzzcy (Oct 2026, Sec. 2) unweighted bound 0.0703 / CB(3, 8).
#   - \tilde{\Phi}(3, 10) = 6(3 - sqrt(5))/25 (zzzcy 2026 unweighted dual).
#   - \tilde{\Phi}(4, 8)  = (35/8) * a^2      (zzzcy 2026 unweighted dual; deg-8 Clifford root).
M_R_3_7_UB: float = 0.086775419051**2
PHI_TILDE_3_7_UB: float = math.comb(7, 3) * M_R_3_7_UB
M_R_3_8_EXACT: float = (37.0 - 12.0 * math.sqrt(2.0)) / 5405.0
PHI_TILDE_3_8_EXACT: float = math.comb(8, 3) * M_R_3_8_EXACT
PHI_TILDE_3_8_UB: float = PHI_TILDE_3_8_EXACT
PHI_TILDE_3_10: float = 6.0 * (3.0 - math.sqrt(5.0)) / 25.0
V_MIN_4_8_EXACT: float = 0.049783309999360072979420928838
PHI_TILDE_4_8: float = (35.0 / 8.0) * V_MIN_4_8_EXACT


def cauchy_binet_ub(d: int, n: int) -> float:
    """Classical Cauchy-Binet ceiling CB(d, n) = (n/d)^d / C(n, d)."""
    return float(((n / d) ** d) / math.comb(n, d))


def gamma_rank2(k: int) -> float:
    """Exact rank-2 Grassmannian ratio Phi_tilde(2, k) = rho_R(2, k) = 2(k-1)/k * sin^2(pi/k)
    (Hendren, 10.5281/zenodo.24698146 Prop. 2.1).
    """
    if k <= 2:
        return 1.0
    return float((2.0 * (k - 1) / k) * (math.sin(math.pi / k) ** 2))


def rank2_projection_ub(d: int, n: int) -> float:
    """Universal Rank-2 Projection & Duality Ceiling: gamma(max(d, n-d)+2) * CB(d, n)
    (via Hendren 10.5281/zenodo.24698146 Prop. 2.1 & 10.5281/zenodo.24987005 Lemmas 2.1-2.3, Thm. 5.6).
    """
    k_star = max(d, n - d) + 2
    return gamma_rank2(k_star) * cauchy_binet_ub(d, n)


def tower_projection_ub(d: int, n: int) -> tuple[float, str]:
    """Sharpest certified upper bound from the Grassmannian / Parseval Monotonicity Tower.

    Uses exact monotonicity Phi_tilde(a, a+b) <= Phi_tilde(a', a'+b') for a >= a', b >= b'
    and duality Phi_tilde(a, a+b) = Phi_tilde(b, a+b) (Hendren 10.5281/zenodo.24698146 Prop. 2.1;
    10.5281/zenodo.24987005 Lemmas 2.1-2.3 & Thm. 5.6) across:
      - Exact Rank-2 family: Phi_tilde(2, k) = rho_R(2, k) = gamma(k) (Hendren Dec 1, Prop. 2.1)
      - Certified (3, 7) real Parseval optimum: rho_R(3, 7) <= 35 * 0.086775419051^2 (Hendren Dec 1, Thm. 1.1)
      - Exact (3, 8) real Parseval optimum: rho_R(3, 8) = 56*(37 - 12*sqrt(2))/5405 (Hendren Dec 1, Thm. 1.1)
      - Proven (3, 10) unweighted Plucker constant: Phi_tilde(3, 10) = 6(3-sqrt(5))/25 (zzzcy Oct 2026)
      - Proven (4, 8) unweighted Plucker constant: Phi_tilde(4, 8) = (35/8) * V_min(4,8) (zzzcy Oct 2026)
    Returns (upper_bound_on_V_min, binding_source_label).
    """
    a, b = min(d, n - d), max(d, n - d)
    cb = cauchy_binet_ub(d, n)
    if a <= 1:
        return cb, "CB(exact)"

    candidates: list[tuple[float, str]] = []
    # Rank-2 family: (2, b+2) since a >= 2 and b >= b
    candidates.append((gamma_rank2(b + 2), f"Rank-2 gamma({b + 2})"))
    # (3, 7) has (a', b') = (3, 4)
    if a >= 3 and b >= 4:
        candidates.append((PHI_TILDE_3_7_UB, "Tower rho_R(3,7) [Hendren]"))
    # (3, 8) has (a', b') = (3, 5)
    if a >= 3 and b >= 5:
        candidates.append((PHI_TILDE_3_8_EXACT, "Tower rho_R(3,8) [Hendren]"))
    # (3, 10) has (a', b') = (3, 7)
    if a >= 3 and b >= 7:
        candidates.append((PHI_TILDE_3_10, "Tower Phi_tilde(3,10)"))
    # (4, 8) has (a', b') = (4, 4)
    if a >= 4 and b >= 4:
        candidates.append((PHI_TILDE_4_8, "Tower Phi_tilde(4,8)"))

    best_phi, best_src = min(candidates, key=lambda x: x[0])
    return best_phi * cb, best_src


def all_subsets(n: int, d: int) -> np.ndarray:
    """Return (M, d) int64 array of all d-subsets of {0, ..., n-1}."""
    return np.array(list(itertools.combinations(range(n), d)), dtype=np.int64)


def normalize_cols(V: np.ndarray) -> np.ndarray:
    """Normalize columns of V (d, n) to unit Euclidean norm."""
    norms = np.linalg.norm(V, axis=0, keepdims=True)
    return V / np.maximum(norms, 1e-15)


def project_funtf(V: np.ndarray, iters: int = 100) -> np.ndarray:
    """Alternating polar + column-norm projections onto FUNTF (||v_j||=1, V V^T=(n/d)I_d)."""
    d, n = V.shape
    scale = math.sqrt(n / d)
    X = normalize_cols(V)
    for _ in range(iters):
        U, _, Vt = np.linalg.svd(X, full_matrices=False)
        X = scale * (U @ Vt)
        X = normalize_cols(X)
    return X


def eval_volumes_and_grads(
    V_unit: np.ndarray,
    combos: np.ndarray,
    need_grads: bool = False,
) -> tuple[np.ndarray, np.ndarray, np.ndarray | None]:
    """Evaluate p_S = det(V_S), w_S = p_S^2, and optionally d(w_S)/d(V_S)."""
    sub = V_unit[:, combos].transpose(1, 0, 2)  # (M, d, d)
    dets = np.linalg.det(sub)
    vols = dets * dets
    if not need_grads:
        return vols, dets, None

    _, d, _ = sub.shape
    dvols = np.empty_like(sub)
    safe = np.abs(dets) > 1e-9
    if np.any(safe):
        inv_T = np.linalg.inv(sub[safe]).swapaxes(-1, -2)
        dvols[safe] = (2.0 * vols[safe])[:, None, None] * inv_T
    if np.any(~safe):
        for idx in np.where(~safe)[0]:
            A = sub[idx]
            U, s, Wt = np.linalg.svd(A)
            sign_uw = float(np.linalg.det(U) * np.linalg.det(Wt))
            cof_s = np.empty(d, dtype=np.float64)
            for k in range(d):
                prod = 1.0
                for r in range(d):
                    if r != k:
                        prod *= float(s[r])
                cof_s[k] = prod
            cof = sign_uw * (U * cof_s[None, :]) @ Wt
            dvols[idx] = (2.0 * dets[idx]) * cof
    return vols, dets, dvols


def smooth_min_obj_and_grad(
    x: np.ndarray,
    d: int,
    n: int,
    combos: np.ndarray,
    beta: float,
    norm_penalty: float = 1e-4,
    tight_penalty: float = 0.0,
) -> tuple[float, np.ndarray]:
    """Negative smooth-min objective on (S^{d-1})^n (optional FUNTF penalty)."""
    V = x.reshape(d, n)
    norms = np.linalg.norm(V, axis=0)
    inv_norms = 1.0 / np.maximum(norms, 1e-12)
    V_unit = V * inv_norms[None, :]

    vols, _, dvols = eval_volumes_and_grads(V_unit, combos, need_grads=True)
    assert dvols is not None
    m = float(np.min(vols))
    shifted = -beta * (vols - m)
    raw_max = float(np.max(shifted))
    exps = np.exp(shifted - raw_max)
    sum_exp = float(np.sum(exps))
    weights = exps / sum_exp
    f_beta = m - (raw_max + math.log(sum_exp)) / beta

    weighted_dvols = weights[:, None, None] * dvols
    G_unit = np.zeros((d, n), dtype=np.float64)
    for k in range(d):
        np.add.at(G_unit.T, combos[:, k], weighted_dvols[:, :, k])

    G_tot_u = -G_unit
    pen_t = 0.0
    if tight_penalty > 0.0:
        R = V_unit @ V_unit.T - (n / d) * np.eye(d)
        pen_t = 0.5 * tight_penalty * float(np.sum(R * R))
        G_tot_u = G_tot_u + 2.0 * tight_penalty * (R @ V_unit)

    dot = np.sum(G_tot_u * V_unit, axis=0, keepdims=True)
    G_V = (G_tot_u - dot * V_unit) * inv_norms[None, :]

    pen_r = 0.0
    if norm_penalty > 0.0:
        diff = norms * norms - 1.0
        pen_r = 0.5 * norm_penalty * float(np.sum(diff * diff))
        G_V = G_V + (2.0 * norm_penalty * diff)[None, :] * V

    return float(-f_beta + pen_t + pen_r), G_V.ravel()


def smooth_min_cpu(
    V0: np.ndarray,
    combos: np.ndarray,
    betas: tuple[float, ...] = (20.0, 100.0, 500.0, 2500.0, 12000.0),
    maxiter_per_beta: int = 250,
    tight_penalty: float = 0.0,
) -> np.ndarray:
    """CPU L-BFGS-B smooth-min continuation (unconstrained or FUNTF-penalized)."""
    d, n = V0.shape
    V = project_funtf(V0, iters=60) if tight_penalty > 0.0 else normalize_cols(V0)
    for beta in betas:
        res = minimize(
            smooth_min_obj_and_grad,
            V.ravel(),
            args=(d, n, combos, beta, 1e-4, tight_penalty),
            method="L-BFGS-B",
            jac=True,
            options={"maxiter": maxiter_per_beta, "ftol": 1e-15, "gtol": 1e-12},
        )
        V = project_funtf(res.x.reshape(d, n), iters=60) if tight_penalty > 0.0 else normalize_cols(res.x.reshape(d, n))
    return V


def sqp_polish(
    V0: np.ndarray,
    combos: np.ndarray,
    max_iters: int = 160,
    working_margin: float = 0.12,
    max_working: int = 500,
    tol_step: float = 1e-13,
) -> tuple[np.ndarray, dict[str, Any]]:
    """Trust-region Levenberg-Marquardt minimax SQP using Clarabel QP on (S^{d-1})^n."""
    d, n = V0.shape
    V = normalize_cols(V0)
    nvars = d * n + 1
    delta_idx = d * n

    vols, _, _ = eval_volumes_and_grads(V, combos, need_grads=False)
    cur_min = float(np.min(vols))
    rho = 1.0
    accepted_steps = 0

    for _ in range(max_iters):
        vols, _, dvols = eval_volumes_and_grads(V, combos, need_grads=True)
        assert dvols is not None
        cur_min = float(np.min(vols))

        order = np.argsort(vols)
        cutoff = cur_min + max(working_margin * max(cur_min, 1e-7), 1e-6)
        work_mask = vols <= cutoff
        n_sel = int(np.sum(work_mask))
        min_keep = min(len(vols), d * n + 15)
        if n_sel > max_working:
            work_idx = order[:max_working]
        elif n_sel < min_keep:
            work_idx = order[:min_keep]
        else:
            work_idx = np.where(work_mask)[0]
        n_work = len(work_idx)

        P_diag = np.full(nvars, rho, dtype=np.float64)
        P_diag[delta_idx] = 1e-12
        P = sparse.diags(P_diag, format="csc")
        q = np.zeros(nvars, dtype=np.float64)
        q[delta_idx] = -1.0

        rows: list[int] = []
        cols: list[int] = []
        vals: list[float] = []
        for j in range(n):
            for r in range(d):
                rows.append(j)
                cols.append(j * d + r)
                vals.append(float(V[r, j]))

        b_ineq = np.empty(n_work, dtype=np.float64)
        for row_i, m_idx in enumerate(work_idx):
            sub_cols = combos[m_idx]
            g_sub = dvols[m_idx]
            row_id = n + row_i
            for k in range(d):
                j = int(sub_cols[k])
                for r in range(d):
                    rows.append(row_id)
                    cols.append(j * d + r)
                    vals.append(-float(g_sub[r, k]))
            rows.append(row_id)
            cols.append(delta_idx)
            vals.append(1.0)
            b_ineq[row_i] = float(vols[m_idx])

        A = sparse.csc_matrix(
            (np.array(vals, dtype=np.float64), (np.array(rows, dtype=np.int64), np.array(cols, dtype=np.int64))),
            shape=(n + n_work, nvars),
        )
        b = np.concatenate([np.zeros(n, dtype=np.float64), b_ineq])
        cones = [clarabel.ZeroConeT(n), clarabel.NonnegativeConeT(n_work)]
        settings = clarabel.DefaultSettings()
        settings.verbose = False
        settings.tol_gap_abs = 1e-14
        settings.tol_gap_rel = 1e-14
        settings.tol_feas = 1e-14
        settings.max_iter = 250

        sol = clarabel.DefaultSolver(P, q, A, b, cones, settings).solve()
        status_str = str(sol.status)
        if "Solved" not in status_str and "AlmostSolved" not in status_str:
            rho *= 10.0
            if rho > 1e14:
                break
            continue

        z = np.asarray(sol.x, dtype=np.float64)
        dV = z[: d * n].reshape(n, d).T
        pred_delta = float(z[delta_idx])
        step_norm = float(np.linalg.norm(dV))
        if step_norm < tol_step or (pred_delta - cur_min) < 1e-16:
            break

        improved = False
        for alpha in (1.0, 0.5, 0.25, 0.1, 0.02):
            V_cand = normalize_cols(V + alpha * dV)
            vols_cand, _, _ = eval_volumes_and_grads(V_cand, combos, need_grads=False)
            cand_min = float(np.min(vols_cand))
            if cand_min > cur_min + 1e-17:
                V = V_cand
                cur_min = cand_min
                accepted_steps += 1
                rho = max(rho * 0.5, 1e-4) if alpha == 1.0 else min(rho * 2.0, 1e12)
                improved = True
                break
        if not improved:
            rho *= 4.0
            if rho > 1e14:
                break

    rep = audit_kkt(V, combos)
    rep["sqp_accepted_steps"] = accepted_steps
    return V, rep


def tight_sqp_polish(
    V0: np.ndarray,
    combos: np.ndarray,
    max_iters: int = 140,
    max_working: int = 450,
) -> tuple[np.ndarray, dict[str, Any]]:
    """Minimax SQP constrained to the FUNTF manifold (||v_j||=1 and V V^T = (n/d) I_d)."""
    d, n = V0.shape
    V = project_funtf(V0, iters=120)
    nvars = d * n + 1
    delta_idx = d * n
    sym_pairs = [(r, c) for r in range(d) for c in range(r, d) if not (r == d - 1 and c == d - 1)]
    n_eq = n + len(sym_pairs)
    target = (n / d) * np.eye(d)

    rho = 2.0
    vols, _, _ = eval_volumes_and_grads(V, combos, need_grads=False)
    cur_min = float(np.min(vols))
    accepted_steps = 0

    for _ in range(max_iters):
        vols, _, dvols = eval_volumes_and_grads(V, combos, need_grads=True)
        assert dvols is not None
        cur_min = float(np.min(vols))
        order = np.argsort(vols)
        cutoff = cur_min + max(0.10 * max(cur_min, 1e-7), 1e-6)
        work_mask = vols <= cutoff
        n_sel = int(np.sum(work_mask))
        min_keep = min(len(vols), d * n + 15)
        if n_sel > max_working:
            work_idx = order[:max_working]
        elif n_sel < min_keep:
            work_idx = order[:min_keep]
        else:
            work_idx = np.where(work_mask)[0]
        n_work = len(work_idx)

        P_diag = np.full(nvars, rho, dtype=np.float64)
        P_diag[delta_idx] = 1e-12
        P = sparse.diags(P_diag, format="csc")
        q = np.zeros(nvars, dtype=np.float64)
        q[delta_idx] = -1.0

        rows: list[int] = []
        cols: list[int] = []
        vals: list[float] = []
        b_eq = np.zeros(n_eq, dtype=np.float64)

        for j in range(n):
            for r in range(d):
                rows.append(j)
                cols.append(j * d + r)
                vals.append(float(V[r, j]))

        R = V @ V.T - target
        for idx_t, (r, c) in enumerate(sym_pairs):
            row_id = n + idx_t
            b_eq[row_id] = -float(R[r, c])
            for j in range(n):
                if r == c:
                    rows.append(row_id)
                    cols.append(j * d + r)
                    vals.append(2.0 * float(V[r, j]))
                else:
                    rows.append(row_id)
                    cols.append(j * d + r)
                    vals.append(float(V[c, j]))
                    rows.append(row_id)
                    cols.append(j * d + c)
                    vals.append(float(V[r, j]))

        b_ineq = np.empty(n_work, dtype=np.float64)
        for row_i, m_idx in enumerate(work_idx):
            sub_cols = combos[m_idx]
            g_sub = dvols[m_idx]
            row_id = n_eq + row_i
            for k in range(d):
                j = int(sub_cols[k])
                for r in range(d):
                    rows.append(row_id)
                    cols.append(j * d + r)
                    vals.append(-float(g_sub[r, k]))
            rows.append(row_id)
            cols.append(delta_idx)
            vals.append(1.0)
            b_ineq[row_i] = float(vols[m_idx])

        A = sparse.csc_matrix(
            (np.array(vals, dtype=np.float64), (np.array(rows, dtype=np.int64), np.array(cols, dtype=np.int64))),
            shape=(n_eq + n_work, nvars),
        )
        b = np.concatenate([b_eq, b_ineq])
        cones = [clarabel.ZeroConeT(n_eq), clarabel.NonnegativeConeT(n_work)]
        settings = clarabel.DefaultSettings()
        settings.verbose = False
        settings.tol_gap_abs = 1e-13
        settings.tol_gap_rel = 1e-13
        settings.tol_feas = 1e-13
        settings.max_iter = 250

        sol = clarabel.DefaultSolver(P, q, A, b, cones, settings).solve()
        if "Solved" not in str(sol.status) and "AlmostSolved" not in str(sol.status):
            rho *= 10.0
            if rho > 1e14:
                break
            continue

        z = np.asarray(sol.x, dtype=np.float64)
        dV = z[: d * n].reshape(n, d).T
        if float(np.linalg.norm(dV)) < 1e-12:
            break

        improved = False
        for alpha in (1.0, 0.5, 0.25, 0.1, 0.02):
            V_cand = project_funtf(V + alpha * dV, iters=100)
            if float(np.linalg.norm(V_cand @ V_cand.T - target, "fro")) > 1e-8:
                continue
            vols_c, _, _ = eval_volumes_and_grads(V_cand, combos)
            c_min = float(np.min(vols_c))
            if c_min > cur_min + 1e-16:
                V = V_cand
                cur_min = c_min
                accepted_steps += 1
                rho = max(rho * 0.5, 1e-3) if alpha == 1.0 else min(rho * 2.0, 1e12)
                improved = True
                break
        if not improved:
            rho *= 4.0
            if rho > 1e14:
                break

    rep = audit_kkt(V, combos)
    rep["sqp_accepted_steps"] = accepted_steps
    return V, rep


def naimark_dual_funtf(V: np.ndarray) -> np.ndarray:
    """Compute the exact Naimark complement of a FUNTF V (d, n) -> W (n-d, n)."""
    d, n = V.shape
    P = (d / n) * (V.T @ V)
    _, evecs = np.linalg.eigh(np.eye(n) - P)
    return normalize_cols(evecs[:, -(n - d) :].T)


def weighted_naimark_dual(V: np.ndarray, weights: np.ndarray) -> np.ndarray:
    """Compute the John-weighted Naimark dual of a Parseval-weighted frame sum c_j v_j v_j^T = I_d."""
    d, n = V.shape
    c = np.clip(np.asarray(weights, dtype=np.float64), 1e-12, 1.0 - 1e-12)
    Vc = V * np.sqrt(c)[None, :]
    P = Vc.T @ Vc
    _, evecs = np.linalg.eigh(np.eye(n) - P)
    return normalize_cols(evecs[:, -(n - d) :].T)


def cluster_spectrum(vals: np.ndarray, tol: float = 1e-4) -> list[dict[str, Any]]:
    """Cluster sorted 1D array into (value, count) buckets."""
    if vals.size == 0:
        return []
    clusters: list[dict[str, Any]] = []
    start = 0
    for i in range(1, vals.size + 1):
        if i == vals.size or vals[i] - vals[start] > tol:
            seg = vals[start:i]
            clusters.append({"value": round(float(np.mean(seg)), 10), "count": int(seg.size)})
            start = i
    return clusters


def audit_kkt(
    V: np.ndarray,
    combos: np.ndarray,
    active_tol: float = 1e-6,
) -> dict[str, Any]:
    """Compute exact KKT stationarity, active set, John weights c_j, and spectrum."""
    d, n = V.shape
    V = normalize_cols(V)
    vols, _, dvols = eval_volumes_and_grads(V, combos, need_grads=True)
    assert dvols is not None
    min_vol = float(np.min(vols))
    max_vol = float(np.max(vols))
    active_idx = np.where(vols <= min_vol + active_tol * max(min_vol, 1e-6))[0]
    K = len(active_idx)

    G_mat = np.zeros((d * n, K), dtype=np.float64)
    for col_i, m_idx in enumerate(active_idx):
        g_full = np.zeros((d, n), dtype=np.float64)
        sub_cols = combos[m_idx]
        for k in range(d):
            j = int(sub_cols[k])
            g_j = dvols[m_idx, :, k]
            g_full[:, j] = g_j - float(np.dot(g_j, V[:, j])) * V[:, j]
        G_mat[:, col_i] = g_full.ravel()

    H = G_mat.T @ G_mat
    H = 0.5 * (H + H.T) + 1e-16 * np.eye(K)
    P = sparse.csc_matrix(H)
    q = np.zeros(K, dtype=np.float64)
    A = sparse.vstack(
        [
            sparse.csc_matrix(np.ones((1, K), dtype=np.float64)),
            -sparse.eye(K, format="csc"),
        ],
        format="csc",
    )
    b = np.concatenate([np.array([1.0]), np.zeros(K)])
    cones = [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(K)]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-14
    settings.tol_gap_rel = 1e-14
    settings.tol_feas = 1e-14
    sol = clarabel.DefaultSolver(P, q, A, b, cones, settings).solve()
    lam = np.maximum(np.asarray(sol.x, dtype=np.float64), 0.0)
    if float(np.sum(lam)) > 0.0:
        lam /= float(np.sum(lam))
    kkt_residual = float(np.linalg.norm(G_mat @ lam))

    c = np.zeros(n, dtype=np.float64)
    for col_i, m_idx in enumerate(active_idx):
        for j in combos[m_idx]:
            c[int(j)] += float(lam[col_i])

    weighted_frame_op = (V * c[None, :]) @ V.T
    john_identity_err = float(np.linalg.norm(weighted_frame_op - np.eye(d), "fro"))

    frame_op = V @ V.T
    frame_eigs = np.linalg.eigvalsh(frame_op)
    tightness_err = float(np.linalg.norm(frame_op - (n / d) * np.eye(d), "fro"))

    G = V.T @ V
    iu = np.triu_indices(n, 1)
    ip_clusters = cluster_spectrum(np.sort(np.abs(G[iu])), tol=1e-4)
    vol_clusters = cluster_spectrum(np.sort(vols), tol=max(1e-6, 1e-4 * max(min_vol, 1e-6)))

    cb = cauchy_binet_ub(d, n)
    r2_ub = rank2_projection_ub(d, n)
    tower_ub, tower_src = tower_projection_ub(d, n)

    return {
        "d": d,
        "n": n,
        "num_subsets": len(vols),
        "min_vol": min_vol,
        "max_vol": max_vol,
        "ratio_max_min": float(max_vol / min_vol) if min_vol > 0 else float("inf"),
        "cauchy_binet_ub": cb,
        "rank2_ub": r2_ub,
        "tower_ub": tower_ub,
        "tower_source": tower_src,
        "ratio_to_cb": float(min_vol / cb),
        "ratio_to_tower": float(min_vol / tower_ub),
        "active_count": K,
        "active_support_count": int(np.sum(lam > 1e-6)),
        "kkt_residual": kkt_residual,
        "john_weights": [round(float(x), 8) for x in c],
        "john_weight_spread": float(np.max(c) - np.min(c)),
        "john_identity_err": john_identity_err,
        "frame_op_eigs": [round(float(x), 10) for x in frame_eigs],
        "uniform_tightness_err": tightness_err,
        "is_uniform_tight": bool(tightness_err < 1e-6),
        "abs_ip_clusters": ip_clusters[:12],
        "vol_clusters": vol_clusters[:10],
    }


def _exact_int_det(mat: list[list[int]]) -> int:
    """Exact Bareiss integer determinant for small d x d integer matrices (d <= 8)."""
    d = len(mat)
    A = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(d - 1):
        if A[k][k] == 0:
            swap_r = -1
            for r in range(k + 1, d):
                if A[r][k] != 0:
                    swap_r = r
                    break
            if swap_r < 0:
                return 0
            A[k], A[swap_r] = A[swap_r], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, d):
            for j in range(k + 1, d):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev_pivot
        prev_pivot = piv
    return sign * A[d - 1][d - 1]


def quantize_9dec_and_score_exact(V: np.ndarray, decimals: int = 9) -> dict[str, Any]:
    """Quantize columns of V (d, n) into [-1, 1] with <= `decimals` decimal digits
    and evaluate the EXACT rational MinMax Arena p65 score floor(min_S R_S * 10^18).

    Uses exact big-integer Bareiss determinants and cross-multiplication (zero float rounding).
    """
    d, n = V.shape
    scale = 10**decimals
    # Normalize each column by its max-abs entry? Actually unit-norm columns already lie in [-1, 1],
    # and scaling each column so max(|v_ij|) <= 1 (or keeping unit norm) is valid because R_S is scale-invariant!
    # Scaling each column so max_r |v_{rj}| = 1 maximizes 9-decimal resolution (up to 10^9 integers per coord)!
    V_scaled = np.empty_like(V, dtype=np.float64)
    for j in range(n):
        m = float(np.max(np.abs(V[:, j])))
        V_scaled[:, j] = V[:, j] / max(m, 1e-15)
    Q = np.rint(V_scaled * scale).astype(np.int64)
    Q = np.clip(Q, -scale, scale)

    # Exact integer column squared norms
    col_norm_sq = [sum(int(Q[r, j]) * int(Q[r, j]) for r in range(d)) for j in range(n)]
    if any(ns == 0 for ns in col_norm_sq):
        raise ValueError("Zero column encountered after quantization.")

    min_num: int | None = None
    min_den: int = 1
    min_subset: tuple[int, ...] = ()

    for S in itertools.combinations(range(n), d):
        mat = [[int(Q[r, j]) for j in S] for r in range(d)]
        det_val = _exact_int_det(mat)
        num = det_val * det_val
        den = 1
        for j in S:
            den *= col_norm_sq[j]
        if min_num is None or num * min_den < min_num * den:
            min_num = num
            min_den = den
            min_subset = S

    assert min_num is not None
    score_1e18 = (min_num * (10**18)) // min_den
    exact_frac = Fraction(min_num, min_den)
    return {
        "d": d,
        "n": n,
        "decimals": decimals,
        "score_1e18": int(score_1e18),
        "score_float": float(exact_frac),
        "worst_subset": list(min_subset),
        "coords_int": Q.T.tolist(),  # shape (n, d) matching MinMax Arena row convention
        "coords_str": [[f"{int(Q[r, j]) / scale:.{decimals}f}" for r in range(d)] for j in range(n)],
    }


def optimize_quantized_9dec(
    V: np.ndarray,
    decimals: int = 9,
    n_rotations: int = 8,
    seed: int = 2026,
) -> dict[str, Any]:
    """Find best 9-decimal integer coordinate realization of V across orthogonal rotations
    (plus coordinate-aligned canonical frame), verified with exact rational arithmetic.
    """
    d, _ = V.shape
    rng = np.random.default_rng(seed)
    best = quantize_9dec_and_score_exact(V, decimals=decimals)
    # Try original, principal-axis aligned, and random orthogonal rotations
    U, _, _ = np.linalg.svd(V, full_matrices=False)
    candidates = [U.T @ V]
    for _ in range(n_rotations):
        Q_orth, _ = np.linalg.qr(rng.normal(size=(d, d)))
        candidates.append(Q_orth @ V)
    for cand in candidates:
        res = quantize_9dec_and_score_exact(cand, decimals=decimals)
        if res["score_1e18"] > best["score_1e18"]:
            best = res
    return best
