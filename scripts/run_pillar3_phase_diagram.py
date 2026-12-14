"""Pillar III Phase 2: Full Dual-Regime (e, SNR) Quantized Erasure Phase Diagram.

Evaluates 5 frame families (p65_opt, p65_funtf, p60_etf, vandermonde, random_unit)
across (3,8), (4,8), (5,10), (5,12), and (5,14):
  1. Exact Cramér-Rao / linear-algebraic conditioning over ALL C(n, e) erasure patterns.
  2. Dual-decoder quantized recovery on real 768-dim Hippo embeddinggemma-2 vectors
     (strictly zero-write temp-copy WAL read of ai-papers-rag.sqlite):
       - Unregularized Least Squares (LS / Moore-Penrose pseudoinverse)
       - Analytical Wiener / Ridge MMSE: (V_K V_K^T + d * sigma_q^2 I_d)^{-1} V_K y_K
         (zero test-label tuning; sigma_q^2 = Delta^2 / 12 Bennett quantizer variance)
     across 2-bit, 3-bit, 4-bit, and 8-bit uniform quantization & e = 1 .. n - d.
  3. Deduplicated clustered paired bootstrap (n_boot = 5000, resampling whole 768-dim
     embedding clusters) for 95% CIs on MSE differences and ratios.
  4. End-to-end 768-dim embedding retrieval Recall@5 under 4-bit quantization + erasures
     (checking whether unweighted MSE aligns with Top-k retrieval fidelity).
"""

from __future__ import annotations

import itertools
import json
import math
import os
import shutil
import sqlite3
import tempfile
import time
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import minimize

from erasure_frames.core import normalize_cols


def build_petersen_etf_5_10() -> np.ndarray:
    """Exact algebraic (5, 10) real Petersen ETF (mu = 1/3, V V^T = 2 I_5)."""
    verts = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    A = np.zeros((10, 10), dtype=np.float64)
    for a in range(10):
        for b in range(10):
            if a != b and not (set(verts[a]) & set(verts[b])):
                A[a, b] = 1.0
    S = np.ones((10, 10)) - np.eye(10) - 2.0 * A
    G = np.eye(10) + (1.0 / 3.0) * S
    evals, evecs = np.linalg.eigh(G)
    V = (evecs[:, -5:] * np.sqrt(evals[-5:])[None, :]).T
    return normalize_cols(V)


def solve_p60_coherence(d: int, n: int, n_starts: int = 24, seed: int = 777) -> np.ndarray:
    """Coherence-optimal Grassmannian line packing min max_{i!=j} |<v_i, v_j>|."""
    rng = np.random.default_rng(seed)
    iu = np.triu_indices(n, 1)
    best_coh = 1.0
    best_V = normalize_cols(rng.normal(size=(d, n)))

    def obj(x: np.ndarray, p: float) -> tuple[float, np.ndarray]:
        M = x.reshape(d, n)
        norms = np.linalg.norm(M, axis=0)
        inv_n = 1.0 / np.maximum(norms, 1e-12)
        U = M * inv_n[None, :]
        G = U.T @ U
        sq = G[iu] ** 2
        mx = float(np.max(sq))
        ex = np.exp(p * (sq - mx))
        s = float(np.sum(ex))
        f = mx + math.log(s) / p
        w = ex / s
        W = np.zeros((n, n), dtype=np.float64)
        W[iu] = 2.0 * w * G[iu]
        W = W + W.T
        Gu = U @ W
        dot = np.sum(Gu * U, axis=0, keepdims=True)
        Gm = (Gu - dot * U) * inv_n[None, :]
        diff = norms * norms - 1.0
        return float(f + 5e-5 * np.sum(diff * diff)), (Gm + (2e-4 * diff)[None, :] * M).ravel()

    for _ in range(n_starts):
        V = normalize_cols(rng.normal(size=(d, n)))
        for p in (25.0, 120.0, 600.0, 3000.0):
            res = minimize(obj, V.ravel(), args=(p,), method="L-BFGS-B", jac=True, options={"maxiter": 180})
            V = normalize_cols(res.x.reshape(d, n))
        coh = float(np.max(np.abs((V.T @ V)[iu])))
        if coh < best_coh:
            best_coh = coh
            best_V = V
    return best_V


def build_chebyshev_vandermonde(d: int, n: int) -> np.ndarray:
    """Full-spark Chebyshev-polynomial Vandermonde frame on Chebyshev nodes."""
    nodes = np.cos(math.pi * (2 * np.arange(n) + 1) / (2 * n))
    V = np.zeros((d, n), dtype=np.float64)
    for k in range(d):
        V[k, :] = np.cos(k * np.arccos(nodes))
    return normalize_cols(V)


def load_hippo_embeddings(max_vecs: int = 256) -> np.ndarray:
    """Load real 768-dim embeddinggemma-2 vectors via strictly zero-write temp copy of Hippo SQLite."""
    db_src = Path(os.environ["LOCALAPPDATA"]) / "hippo" / "indexes" / "ai-papers-rag.sqlite"
    with tempfile.TemporaryDirectory() as td:
        dst = Path(td) / db_src.name
        shutil.copy2(db_src, dst)
        for ext in ("-wal", "-shm"):
            p = Path(str(db_src) + ext)
            if p.exists():
                shutil.copy2(p, Path(str(dst) + ext))
        conn = sqlite3.connect(f"file:{dst}?mode=ro", uri=True)
        rows = conn.execute("SELECT vector FROM chunks LIMIT ?", (max_vecs,)).fetchall()
        conn.close()
    arr = np.vstack([np.frombuffer(r[0], dtype=np.float16).astype(np.float64) for r in rows])
    norms = np.linalg.norm(arr, axis=1, keepdims=True)
    return arr / np.maximum(norms, 1e-12)


def exact_conditioning_profile(V: np.ndarray, e: int) -> dict[str, Any]:
    """Vectorized exact conditioning over ALL C(n, e) erasure patterns."""
    d, n = V.shape
    m = n - e
    subsets = np.array(list(itertools.combinations(range(n), m)), dtype=np.int64)
    # Shape: (P, d, m)
    Vk = V[:, subsets].transpose(1, 0, 2)
    s = np.linalg.svd(Vk, compute_uv=False)  # (P, d)
    smin = s[:, -1]
    rank_def_mask = smin < 1e-9
    rank_def = int(np.sum(rank_def_mask))
    if rank_def == 0:
        tr_inv = np.sum(1.0 / (s * s), axis=1)
        worst_amp: float | None = float(np.max(tr_inv))
        mean_amp: float | None = float(np.mean(tr_inv))
    else:
        worst_amp = None
        mean_amp = None
    dets = np.prod(s * s, axis=1)
    dets[rank_def_mask] = 0.0
    return {
        "e": e,
        "surviving": m,
        "n_patterns": int(len(subsets)),
        "rank_deficient_count": rank_def,
        "failure_rate": round(rank_def / len(subsets), 6),
        "worst_mse_amp": round(worst_amp, 6) if worst_amp is not None else None,
        "mean_mse_amp": round(mean_amp, 6) if mean_amp is not None else None,
        "worst_sigma_min": round(float(np.min(smin)), 8),
        "worst_det": float(np.min(dets)),
    }


def quantize_uniform(y: np.ndarray, bits: int, clip_val: float) -> tuple[np.ndarray, float]:
    """Uniform symmetric scalar quantizer on [-clip_val, clip_val]. Returns (y_q, delta)."""
    levels = (1 << bits) - 1
    delta = (2.0 * clip_val) / levels
    clipped = np.clip(y, -clip_val, clip_val)
    q = np.round((clipped + clip_val) / delta)
    return q * delta - clip_val, delta


def eval_dual_decoder(
    V: np.ndarray,
    X_blocks: np.ndarray,
    cluster_ids: np.ndarray,
    e: int,
    bits: int,
    rand_pattern_idx: np.ndarray,
) -> tuple[dict[str, Any], np.ndarray, np.ndarray]:
    """Evaluate BOTH LS and analytical Wiener MMSE decoders on X_blocks (N, d).

    Returns (metrics_dict, per_cluster_mse_ls, per_cluster_mse_mmse) for clustered bootstrap.
    """
    d, n = V.shape
    m = n - e
    subsets = np.array(list(itertools.combinations(range(n), m)), dtype=np.int64)
    P = len(subsets)

    # Encode and quantize with per-frame 99.5th percentile clip
    Y = X_blocks @ V  # (N, n)
    clip_val = max(float(np.percentile(np.abs(Y), 99.5)), 1e-6)
    Y_q, delta = quantize_uniform(Y, bits, clip_val)
    # Analytical Bennett uniform quantization variance sigma_q^2 = delta^2 / 12;
    # For unit-norm x in R^d, E[x x^T] = (1/d) I_d -> Bayes-optimal Wiener ridge lambda* = d * sigma_q^2!
    lam_mmse = d * (delta * delta / 12.0)

    # Vectorized Gram matrices G_K = V_K V_K^T (P, d, d)
    Vk = V[:, subsets].transpose(1, 0, 2)  # (P, d, m)
    s_vals = np.linalg.svd(Vk, compute_uv=False)  # (P, d)
    smin = s_vals[:, -1]
    scores = np.where(smin < 1e-9, np.inf, np.sum(1.0 / np.maximum(s_vals * s_vals, 1e-30), axis=1))
    worst_idx = int(np.argmax(scores))

    # Precompute MMSE decoders W_mmse[p] = (V_K V_K^T + lam I)^{-1} V_K  (P, d, m)
    G_all = np.matmul(Vk, Vk.transpose(0, 2, 1))  # (P, d, d)
    G_reg = G_all + lam_mmse * np.eye(d)[None, :, :]
    W_mmse = np.linalg.solve(G_reg, Vk)  # (P, d, m)

    # Precompute LS pseudoinverse decoders W_ls[p] (P, d, m)
    # Fast vectorized path for full-rank patterns, pinv fallback for rank-deficient patterns
    W_ls = np.empty_like(W_mmse)
    safe = smin >= 1e-6
    if np.any(safe):
        W_ls[safe] = np.linalg.solve(G_all[safe], Vk[safe])
    if np.any(~safe):
        for p_idx in np.where(~safe)[0]:
            W_ls[p_idx] = np.linalg.pinv(Vk[p_idx].T, rcond=1e-9)

    # 1. Adversarial worst-case erasure pattern
    Kw = subsets[worst_idx]
    Y_w = Y_q[:, Kw]  # (N, m)
    Xh_ls_w = Y_w @ W_ls[worst_idx].T
    Xh_mmse_w = Y_w @ W_mmse[worst_idx].T
    mse_ls_w = float(np.mean(np.sum((Xh_ls_w - X_blocks) ** 2, axis=1)))
    mse_mmse_w = float(np.mean(np.sum((Xh_mmse_w - X_blocks) ** 2, axis=1)))

    # 2. Random uniform erasure pattern (shared rand_pattern_idx across all families for exact pairing!)
    p_sel = rand_pattern_idx % P
    # Gather Y_q[i, subsets[p_sel[i]]] -> (N, m)
    sel_cols = subsets[p_sel]  # (N, m)
    Y_r = np.take_along_axis(Y_q, sel_cols, axis=1)  # (N, m)
    # Vectorized matrix-vector multiply: einsum('ndm,nm->nd', W[p_sel], Y_r)
    Xh_ls_r = np.einsum("ndm,nm->nd", W_ls[p_sel], Y_r)
    Xh_mmse_r = np.einsum("ndm,nm->nd", W_mmse[p_sel], Y_r)

    errs_ls = np.sum((Xh_ls_r - X_blocks) ** 2, axis=1)
    errs_mmse = np.sum((Xh_mmse_r - X_blocks) ** 2, axis=1)

    # Cosine similarities (MMSE)
    nx = np.linalg.norm(X_blocks, axis=1)
    nh = np.linalg.norm(Xh_mmse_r, axis=1)
    cos_mmse_r = float(np.mean(np.sum(X_blocks * Xh_mmse_r, axis=1) / np.maximum(nx * nh, 1e-12)))

    # Aggregate per parent 768-dim embedding cluster for deduplicated clustered bootstrap
    n_clusters = int(np.max(cluster_ids)) + 1
    cl_ls = np.bincount(cluster_ids, weights=errs_ls, minlength=n_clusters) / np.maximum(
        np.bincount(cluster_ids, minlength=n_clusters), 1
    )
    cl_mmse = np.bincount(cluster_ids, weights=errs_mmse, minlength=n_clusters) / np.maximum(
        np.bincount(cluster_ids, minlength=n_clusters), 1
    )

    metrics = {
        "ls_adv_mse": round(mse_ls_w, 6),
        "mmse_adv_mse": round(mse_mmse_w, 6),
        "ls_rand_mean_mse": round(float(np.mean(errs_ls)), 6),
        "mmse_rand_mean_mse": round(float(np.mean(errs_mmse)), 6),
        "ls_rand_p99_mse": round(float(np.percentile(errs_ls, 99)), 6),
        "mmse_rand_p99_mse": round(float(np.percentile(errs_mmse, 99)), 6),
        "mmse_rand_cos": round(cos_mmse_r, 6),
        "lam_mmse": round(lam_mmse, 8),
    }
    return metrics, cl_ls, cl_mmse


def clustered_paired_bootstrap_ci(
    cl_a: np.ndarray,
    cl_b: np.ndarray,
    n_boot: int = 5000,
    seed: int = 2026,
) -> dict[str, float]:
    """Deduplicated clustered paired bootstrap (n_boot >= 5000) for ratio mean(b)/mean(a) and delta mean(a)-mean(b)."""
    rng = np.random.default_rng(seed)
    K = cl_a.size
    idx = rng.integers(0, K, size=(n_boot, K))
    ma = np.mean(cl_a[idx], axis=1)
    mb = np.mean(cl_b[idx], axis=1)
    ratio = mb / np.maximum(ma, 1e-15)
    delta = ma - mb
    return {
        "ratio_mean": round(float(np.mean(cl_b) / max(float(np.mean(cl_a)), 1e-15)), 4),
        "ratio_ci95_lo": round(float(np.percentile(ratio, 2.5)), 4),
        "ratio_ci95_hi": round(float(np.percentile(ratio, 97.5)), 4),
        "delta_mean": round(float(np.mean(cl_a) - np.mean(cl_b)), 6),
        "delta_ci95_lo": round(float(np.percentile(delta, 2.5)), 6),
        "delta_ci95_hi": round(float(np.percentile(delta, 97.5)), 6),
    }


def eval_768d_retrieval_recall5(
    V: np.ndarray,
    hippo_768: np.ndarray,
    e: int,
    bits: int,
    seed: int = 999,
) -> dict[str, float]:
    """End-to-end 768-dim Hippo retrieval Recall@5 under blockwise frame encoding, quantization,
    random e-erasures per block, and analytical Wiener MMSE decoding (testing Top-k vs MSE alignment!).
    """
    rng = np.random.default_rng(seed)
    d, n = V.shape
    m = n - e
    n_vecs, dim = hippo_768.shape
    n_blocks = dim // d
    used_dim = n_blocks * d
    X_orig = hippo_768[:, :used_dim]
    X_orig = X_orig / np.maximum(np.linalg.norm(X_orig, axis=1, keepdims=True), 1e-12)

    # Reshape into (n_vecs * n_blocks, d), track block norms to preserve exact global energy!
    blocks = X_orig.reshape(-1, d)
    b_norms = np.linalg.norm(blocks, axis=1, keepdims=True)
    blocks_u = blocks / np.maximum(b_norms, 1e-12)

    Y = blocks_u @ V
    clip_val = max(float(np.percentile(np.abs(Y), 99.5)), 1e-6)
    Y_q, delta = quantize_uniform(Y, bits, clip_val)
    lam_mmse = d * (delta * delta / 12.0)

    subsets = np.array(list(itertools.combinations(range(n), m)), dtype=np.int64)
    Vk = V[:, subsets].transpose(1, 0, 2)
    G_all = np.matmul(Vk, Vk.transpose(0, 2, 1))
    W_mmse = np.linalg.solve(G_all + lam_mmse * np.eye(d)[None, :, :], Vk)

    p_sel = rng.integers(0, len(subsets), size=blocks_u.shape[0])
    Y_r = np.take_along_axis(Y_q, subsets[p_sel], axis=1)
    rec_u = np.einsum("ndm,nm->nd", W_mmse[p_sel], Y_r)
    rec = (rec_u * b_norms).reshape(n_vecs, used_dim)
    rec = rec / np.maximum(np.linalg.norm(rec, axis=1, keepdims=True), 1e-12)

    # Ground-truth Top-5 cosine neighbors (excluding self) vs reconstructed-corpus Top-5 neighbors
    S_true = X_orig @ X_orig.T
    np.fill_diagonal(S_true, -2.0)
    S_rec = X_orig @ rec.T  # asymmetric query (clean query vs erasure-corrupted index!)
    np.fill_diagonal(S_rec, -2.0)

    hits = 0
    for i in range(n_vecs):
        gt_top5 = set(np.argsort(S_true[i])[-5:].tolist())
        rec_top5 = set(np.argsort(S_rec[i])[-5:].tolist())
        hits += len(gt_top5 & rec_top5)
    recall5 = hits / (5.0 * n_vecs)
    mean_vec_cos = float(np.mean(np.sum(X_orig * rec, axis=1)))
    return {
        "recall_at_5": round(recall5, 4),
        "mean_768d_cos": round(mean_vec_cos, 5),
    }


def main() -> None:
    t0 = time.perf_counter()
    root = Path(__file__).resolve().parent.parent
    frames_dir = root / "artifacts" / "frames"
    out_dir = root / "artifacts" / "pillar3"
    out_dir.mkdir(parents=True, exist_ok=True)

    hippo_768 = load_hippo_embeddings(max_vecs=256)
    print(f"Loaded {hippo_768.shape[0]} real Hippo embeddinggemma-2 768-dim vectors (zero-write temp copy).")

    rng = np.random.default_rng(20261214)
    cases = [(3, 8), (4, 8), (5, 10), (5, 12), (5, 14)]
    bit_depths = (2, 3, 4, 8)
    all_out: dict[str, Any] = {
        "meta": {
            "n_hippo_embeddings": int(hippo_768.shape[0]),
            "embedding_dim": int(hippo_768.shape[1]),
            "bit_depths": list(bit_depths),
            "bootstrap_resamples": 5000,
            "bootstrap_unit": "parent_768d_embedding_cluster",
        },
        "cases": {},
    }

    for d, n in cases:
        # Build all unit-normalized d-dim blocks from 256 embeddings (preserve parent cluster ID!)
        n_bpv = hippo_768.shape[1] // d
        raw_blocks = hippo_768[:, : n_bpv * d].reshape(hippo_768.shape[0], n_bpv, d)
        # Take 12 deterministic blocks per parent embedding => 256 * 12 = 3072 blocks across 256 clusters!
        sel_b = np.linspace(0, n_bpv - 1, 12, dtype=np.int64)
        X_blocks = raw_blocks[:, sel_b, :].reshape(-1, d)
        X_blocks = X_blocks / np.maximum(np.linalg.norm(X_blocks, axis=1, keepdims=True), 1e-12)
        cluster_ids = np.repeat(np.arange(hippo_768.shape[0], dtype=np.int64), 12)

        V_p65 = np.load(frames_dir / f"unc_d{d}_n{n}.npy")
        V_funtf = np.load(frames_dir / f"funtf_d{d}_n{n}.npy")
        V_p60 = build_petersen_etf_5_10() if (d, n) == (5, 10) else solve_p60_coherence(d, n, n_starts=20, seed=5000 + 100 * d + n)
        V_vand = build_chebyshev_vandermonde(d, n)
        V_rand = normalize_cols(rng.normal(size=(d, n)))

        frames = {
            "p65_opt": V_p65,
            "p65_funtf": V_funtf,
            "p60_etf": V_p60,
            "vandermonde": V_vand,
            "random_unit": V_rand,
        }

        print(f"\n================ PILLAR III FULL PHASE DIAGRAM: ({d}, {n}) ================")
        case_res: dict[str, Any] = {"conditioning": {}, "snr_sweep": {}, "bootstrap_ci": {}, "retrieval_768d": {}}

        # Erasure counts to evaluate (all 1..n-d for n-d <= 5; representative 1,2,4,n-d-2,n-d-1,n-d for larger!)
        max_e = n - d
        e_list = list(range(1, max_e + 1)) if max_e <= 5 else sorted(set([1, 2, max_e // 2, max_e - 2, max_e - 1, max_e]))

        for e in e_list:
            case_res["conditioning"][str(e)] = {}
            case_res["snr_sweep"][str(e)] = {}
            # Shared paired random erasure stream for exact family-to-family comparison!
            rand_stream = rng.integers(0, 10**9, size=X_blocks.shape[0])

            for fname, V in frames.items():
                case_res["conditioning"][str(e)][fname] = exact_conditioning_profile(V, e)

            for bits in bit_depths:
                bkey = f"{bits}bit"
                case_res["snr_sweep"][str(e)][bkey] = {}
                cl_mmse_map: dict[str, np.ndarray] = {}
                for fname, V in frames.items():
                    met, _, cl_mmse = eval_dual_decoder(V, X_blocks, cluster_ids, e, bits, rand_stream)
                    case_res["snr_sweep"][str(e)][bkey][fname] = met
                    cl_mmse_map[fname] = cl_mmse

                # Clustered paired bootstrap 95% CIs at critical maximal/near-maximal erasures (4-bit and 2-bit)
                if e in (max_e - 1, max_e) and bits in (2, 4):
                    ci_key = f"e{e}_{bkey}"
                    case_res["bootstrap_ci"][ci_key] = {}
                    for comp in ("p65_funtf", "p60_etf", "vandermonde", "random_unit"):
                        case_res["bootstrap_ci"][ci_key][f"{comp}_over_p65_opt"] = clustered_paired_bootstrap_ci(
                            cl_mmse_map["p65_opt"], cl_mmse_map[comp], n_boot=5000, seed=100 * d + 10 * n + e + bits
                        )

            # Print concise phase-diagram table for 2-bit and 4-bit MMSE vs LS!
            print(f"  --- e = {e} (m = {n - e}) ---")
            print(f"  {'family':12s} | {'fail%':6s} | {'w_amp':10s} | {'4b LS_adv':9s} | {'4b MMSE_a':9s} | {'4b MMSE_r':9s} | {'2b LS_adv':9s} | {'2b MMSE_a':9s} | {'2b MMSE_r':9s}")
            for fname in frames:
                c = case_res["conditioning"][str(e)][fname]
                s4 = case_res["snr_sweep"][str(e)]["4bit"][fname]
                s2 = case_res["snr_sweep"][str(e)]["2bit"][fname]
                wa = f"{c['worst_mse_amp']:10.2f}" if c["worst_mse_amp"] is not None else "       INF"
                print(
                    f"  {fname:12s} | {100*c['failure_rate']:5.1f}% | {wa} "
                    f"| {s4['ls_adv_mse']:9.5f} | {s4['mmse_adv_mse']:9.5f} | {s4['mmse_rand_mean_mse']:9.5f} "
                    f"| {s2['ls_adv_mse']:9.5f} | {s2['mmse_adv_mse']:9.5f} | {s2['mmse_rand_mean_mse']:9.5f}"
                )

        # End-to-end 768-dim Hippo retrieval Recall@5 at maximal erasure e = n - d (4-bit and 2-bit MMSE)
        for bits in (4, 2):
            rkey = f"e{max_e}_{bits}bit"
            case_res["retrieval_768d"][rkey] = {}
            for fname, V in frames.items():
                case_res["retrieval_768d"][rkey][fname] = eval_768d_retrieval_recall5(
                    V, hippo_768, max_e, bits, seed=4200 + 10 * d + n + bits
                )
        print(f"  [768d Recall@5 at e={max_e}, 4-bit MMSE]: " + ", ".join(
            f"{fn}={case_res['retrieval_768d'][f'e{max_e}_4bit'][fn]['recall_at_5']:.4f}" for fn in frames
        ))
        print(f"  [768d Recall@5 at e={max_e}, 2-bit MMSE]: " + ", ".join(
            f"{fn}={case_res['retrieval_768d'][f'e{max_e}_2bit'][fn]['recall_at_5']:.4f}" for fn in frames
        ))

        all_out["cases"][f"{d}_{n}"] = case_res

    out_path = out_dir / "phase_diagram_v2.json"
    out_path.write_text(json.dumps(all_out, indent=2), encoding="utf-8")
    print(f"\nCompleted full Pillar III phase diagram in {time.perf_counter() - t0:.1f}s -> {out_path}")


if __name__ == "__main__":
    main()
