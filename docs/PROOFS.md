# Analytic Theory, Init-Only Lean 4.36.0 Proofs & Reproduction (`erasure-frames-frontier`)

Offloaded Pillar I analytic theorems, Lean 4.36.0 verification catalog, and multi-stage reproduction commands companion to [`../README.md`](../README.md). See [`FRONTIER.md`](FRONTIER.md) for Pillar II exact constructions & the 20-instance map and [`BENCHMARKS.md`](BENCHMARKS.md) for Pillar III physical benchmarks.

---

## Problem Formulation

The maximin frame-volume problem (MinMax Arena `P65`) maximizes the worst-case $`d \times d`$ Gram determinant across all $`\binom{n}{d}`$ surviving subsets of $`d`$ unit measurement vectors in $`\mathbb{R}^d`$:

```math
V_{\min}(d, n) = \max_{v_1, \dots, v_n \in S^{d-1}} \min_{|S|=d} \det\!\left(V_S^{\top} V_S\right).
```

---

## Pillar I — Analytic Theory & Init-Only Lean 4.36.0 Verification (`29` Theorems, `6` Failing Negative Controls)

1. **Grassmannian / Parseval Volume-Ratio Monotonicity Tower:** Defining $`\widetilde{\Phi}(d, n) = \binom{n}{d} \sup_{\operatorname{rk}(W)=d} \min_{\lvert S \rvert = d} \det(W_S)^2 / \det(W W^{\top})`$, after whitening $`\widetilde{\Phi}(d, n)`$ coincides identically with Ethan Hendren's normalized Parseval invariant $`\rho_{\mathbb{R}}(d, n)`$ ([`10.5281/zenodo.24987005`](https://doi.org/10.5281/zenodo.24987005), Dec 8, 2026). We record our independent unit-norm derivation of duality $`\widetilde{\Phi}(d, n) = \widetilde{\Phi}(n - d, n)`$, projection monotonicity $`\widetilde{\Phi}(d, n) \le \widetilde{\Phi}(d', n - d + d')`$, and column-deletion monotonicity $`\widetilde{\Phi}(d, n) \le \widetilde{\Phi}(d, n - 1)`$—crediting Hendren ([`10.5281/zenodo.24698146`](https://doi.org/10.5281/zenodo.24698146) Prop. 2.1; [`10.5281/zenodo.24987005`](https://doi.org/10.5281/zenodo.24987005) Lemmas 2.1–2.3 & Thm. 5.6) for priority—and propagate Hendren's exact `(3, 7)` and `(3, 8)` Parseval optima to sharpen 9 ceilings in Table 1 and prove strict Parseval-vs.-unit-norm separation.
2. **Exact Rank-2 Evaluation & Infinite Family $`(d, d + 2)`$:** $`\widetilde{\Phi}(2, k) = \gamma(k) := \frac{2(k - 1)}{k}\sin^2(\pi / k)`$ for all $`k \ge 3`$ (Hendren [`24698146`](https://doi.org/10.5281/zenodo.24698146) Prop. 2.1; Fincher `arXiv:1608.06011` for $`(d, d + 1)`$), sharpening Cauchy–Binet by up to `8.14×`, yielding $`V_{\min}(d, d + 2) = \frac{4(d + 2)^{d - 2}}{d^d}\sin^2\!\left(\frac{\pi}{d + 2}\right)`$ for every $`d \ge 2`$ and a zero-enumeration projection proof for the `(3, 6)` icosahedron ETF.
3. **John/Forster Weighted-Tightness KKT & Tightness-Breaking Map:** Every KKT stationary point satisfies $`\sum_{j=1}^n c_j v_j v_j^{\top} = I_d`$; weighted Naimark duality preserves volume ratios uniformly iff $`c_j \in \{c, 1 - c\}`$. Across our 20-instance frontier, **14 of 20 instances** (including all 7 open `P65` instances) strictly break uniform tightness by up to **`+24.56%`** on `(5, 12)` and **`+22.70%`** on `(4, 7)`.
4. **Heilbronn Simplex Equivalence & Petersen `(5, 10)` ETF Catastrophe:** Gnomonic lifting establishes $`V_{\min}(d, n) = \Theta_d(H_{d - 1}(n)^2) = \Omega((\log n)^2 / n^{2d - 2})`$ vs. $`\Theta(n^{-d(d - 1)})`$ for Vandermonde frames, while the unique real `(5, 10)` Petersen ETF ($`\mu = 1/3`$, 2-erasure optimal) suffers **90/252 (`35.7%`) exact zero 5-minors**.
5. **Init-Only Lean 4.36.0 Kernel Proofs ([`lean/ErasureFrames.lean`](../lean/ErasureFrames.lean), [`lean/ErasureCertificates.lean`](../lean/ErasureCertificates.lean)):** Zero Mathlib, zero `sorryAx`, zero custom axioms under `lean -D warningAsError=true -D warn.sorry=true` (complementing Hendren's independent Mathlib-based [`FramesLean`](https://doi.org/10.5281/zenodo.24987009) library)—certifying:
   - Universal Plücker syzygies, sharp $`8m`$ quad sum, Golden-Ratio 5-cycle theorem, and Petersen `(5, 10)` ETF catastrophe (`13` theorems in `ErasureFrames.lean`);
   - Tower binomial identities, `(4, 6)` / `(3, 6)` / `(3, 10)` witnesses, **all 70 principal 4×4 minors of the `(4, 8)` Clifford FUNTF**, and our new exact `(5, 12)` and `(4, 14)` algebraic formulas (`16` theorems in `ErasureCertificates.lean`);
   - Paired with **6 failing negative controls** in [`lean/neg/`](../lean/neg/) (all exiting `rc = 1`).

---

## Multi-Stage Reproduction Commands

```bash
# 1. Python environment, ruff lint, and full verification suite (exact rational & algebraic audits)
uv sync
uv run --no-sync ruff check src scripts tests
uv run --no-sync pytest -v tests/test_erasure_frames.py

# 2. Strict Init-only Lean 4.36.0 kernel verification (29 theorems + 6 failing negative controls)
(cd lean && lake build \
  && lake env lean -D warningAsError=true -D warn.sorry=true ErasureFrames.lean \
  && lake env lean -D warningAsError=true -D warn.sorry=true ErasureCertificates.lean \
  && for f in neg/Neg*.lean; do ! lake env lean "$f"; done)

# 3. Verify LF SHA256SUMS.txt manifest
sha256sum -c SHA256SUMS.txt

# 4. Optional: Compile the 9-page LaTeX monograph locally
(cd paper && tectonic erasure_frames_frontier.tex)
```
