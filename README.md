# Erasure-Robust Measurement Frames (`erasure-frames-frontier`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25201451.svg)](https://doi.org/10.5281/zenodo.25201451)
[![CI](https://github.com/inSeas0n/erasure-frames-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/inSeas0n/erasure-frames-frontier/actions/workflows/ci.yml)

Analytic ceilings, Init-only Lean 4.36.0 kernel certificates, exact closed-form algebraic constructions, a zero-toolkit `sm_89` CUDA + Clarabel SQP frontier engine, and a dual-regime quantized erasure phase diagram for the maximin frame-volume problem (MinMax Arena `P65`):

$$V_{\min}(d, n) = \max_{v_1, \dots, v_n \in S^{d-1}} \min_{|S|=d} \det(V_S^\top V_S).$$

- **Author:** Jordan D. Endres (Independent Researcher, `jdendres93@gmail.com`, ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com))
- **Archival DOIs:** Version `v1.0.0` [10.5281/zenodo.25201451](https://doi.org/10.5281/zenodo.25201451) | Concept (all versions) [10.5281/zenodo.25201450](https://doi.org/10.5281/zenodo.25201450)
- **AI Disclosure:** Computational tooling, symbolic derivations, Lean 4 formalization, and manuscript drafting were assisted by Gemini 4 Neon xHigh; all mathematical proofs, Lean 4 kernel verdicts, and empirical benchmarks were independently verified by the author.
- **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.
- **Prior Art Attribution:** We transparently build on and credit `zzzcy` (#308, Oct 6, 2026) for the four finite-instance computer-assisted proofs on `(3,6)`, `(3,8)` 9-decimal grid, `(3,10)`, and `(4,8)`, and Joost de Winter for the seven live open MinMax Arena `P65` benchmark records (snapshot `2026-12-14`).

---

## Core Scientific Contributions

### Pillar I — Analytic Theory & Init-Only Lean 4.36.0 Verification (`29` Theorems, `6` Failing Negative Controls)
1. **Universal Grassmannian Volume-Ratio Monotonicity Tower:** Defining $\widetilde{\Phi}(d,n) = \binom{n}{d} \sup_{\operatorname{rk}(W)=d} \min_{|S|=d} \det(W_S)^2 / \det(W W^\top)$, we prove exact Hodge/Jacobi duality $\widetilde{\Phi}(d,n) = \widetilde{\Phi}(n-d,n)$, orthogonal projection monotonicity $\widetilde{\Phi}(d,n) \le \widetilde{\Phi}(d', n-d+d')$, and column-deletion monotonicity $\widetilde{\Phi}(d,n) \le \widetilde{\Phi}(d, n-1)$.
2. **Exact Rank-2 Evaluation & Infinite Family $(d, d+2)$:** $\widetilde{\Phi}(2, k) = \gamma(k) := \frac{2(k-1)}{k}\sin^2(\pi/k)$ for all $k \ge 3$, sharpening Cauchy–Binet by up to `8.14×`, globally solving the entire infinite family $V_{\min}(d, d+2) = \frac{4(d+2)^{d-2}}{d^d}\sin^2(\frac{\pi}{d+2})$ for every $d \ge 2$, and yielding a zero-enumeration proof for the `(3,6)` icosahedron ETF.
3. **John/Forster Weighted-Tightness KKT & Tightness-Breaking Map:** Every KKT stationary point satisfies $\sum_{j=1}^n c_j v_j v_j^\top = I_d$; weighted Naimark duality preserves volume ratios uniformly iff $`c_j \in \{c, 1-c\}`$. Across our 20-instance frontier, **14 of 20 instances** (including all 7 open `P65` instances) strictly break uniform tightness by up to **`+24.56%`** on `(5,12)` and **`+22.70%`** on `(4,7)`.
4. **Heilbronn Simplex Equivalence & Petersen `(5,10)` ETF Catastrophe:** Gnomonic lifting establishes $V_{\min}(d,n) = \Theta_d(H_{d-1}(n)^2) = \Omega((\log n)^2/n^{2d-2})$ vs. $\Theta(n^{-d(d-1)})$ for Vandermonde frames, while the unique real `(5,10)` Petersen ETF ($\mu=1/3$, 2-erasure optimal) suffers **90/252 (`35.7%`) exact zero 5-minors**.
5. **Init-Only Lean 4.36.0 Kernel Proofs (`lean/ErasureFrames.lean`, `lean/ErasureCertificates.lean`):** Zero Mathlib, zero `sorryAx`, zero custom axioms under `lean -D warningAsError=true -D warn.sorry=true` — certifying the universal Plücker syzygies, sharp $8m$ quad sum, Golden-Ratio 5-cycle theorem, Petersen catastrophe, Tower binomial identities, `(4,6)`/`(3,6)`/`(3,10)` witnesses, **all 70 principal 4×4 minors of the `(4,8)` Clifford FUNTF**, and our new exact `(5,12)` and `(4,14)` algebraic formulas, paired with 6 failing negative controls (`lean/neg/`).

### Pillar II — Exact Closed-Form Constructions & 20-Instance `sm_89` Frontier
- **New Closed-Form Algebraic Construction for Open `(5, 12)`:**
  $$V_{\min}(5, 12) = \frac{729\sqrt{5}(13 - 3\sqrt{13})}{549250} \approx 0.006479851665428455$$
  (exact degree-4 biquadratic minimal polynomial, 126 exact active 5-tuples verified to `2.1e-112`, strictly non-tight eigenvalues in $`\mathbb{Q}(\sqrt{5})`$).
- **New Closed-Form Cyclotomic Construction for Open `(4, 14)`:**
  $$V_{\min}(4, 14) = \frac{3229955 + 1518474 z - 3294898 z^2}{16384}, \qquad z = 2\cos\left(\frac{2\pi}{7}\right)$$
  (exact cubic minimal polynomials for $r_{1A}^2$, $r_{1B}^2$, and $V_{\min}$, 42 exact active 4-tuples verified to `1.3e-94`).
- **240-Digit Determination of Open Continuous `(3, 8)`:** `0.0660351767829634170247155882988...` (`KKT = 3.9e-141`).
- **New Open-Frontier Record on `(5, 14)`:** Clean-room `[4, 4, 4, 1, 1]` projective $C_4$ representation achieves **`0.000588357675`** (`KKT = 2.9e-11`, `44` active 5-tuples, exact rational 9-decimal score `588,357,657,666,677` vs. prior live `579,079,602,433,763`, **`+1.602%`**).

### Pillar III — Dual-Regime Quantized Erasure Phase Diagram
Evaluated on 256 real 768-dim `embeddinggemma-2` vectors (`3,072` blocks, 2–8 bits, LS + analytical Bennett Wiener MMSE, `n_boot = 5,000` clustered 95% CIs, and end-to-end 768-dim retrieval `Recall@5`):
- At maximal erasure ($e = n-d$) and 4-bit MMSE, `p65_opt` achieves **0% failure**, cuts random-erasure MSE by **`1.94×`–`3.47×`** vs. `p60_etf`/Vandermonde, and improves 768-dim `Recall@5` by **`+7.1%` to `+13.5%`** (e.g., `87.27%` vs. `77.27%` Petersen ETF on `(5,10)`).
- Analytical Bennett Wiener MMSE eliminates 2-bit LS noise blowup (`20.8×` MSE reduction on `(5,10)`), while cleanly documenting the honest worst-case vs. average-case tightness tradeoff at low erasures and 2-bit SNR.

---

## Repository Structure

```text
erasure_frames_frontier/
├── cuda/erasure_frames_sm89.cu        # Zero-header FP64 sm_89 CUDA Riemannian L-BFGS engine
├── src/erasure_frames/
│   ├── core.py                        # Exact volumes, Clarabel SQP/FUNTF, KKT, Tower bounds, Bareiss 9-dec scorer
│   ├── cuda_sm89.py                   # Zero-toolkit NVRTC 13.0 + nvcuda.dll ctypes wrapper
│   └── equivariant.py                 # Clean-room Palais character-consistent equivariant seed generator
├── lean/
│   ├── ErasureFrames.lean             # 13 Init-only Lean 4.36.0 theorems (Plucker, Golden 5-cycle, Petersen)
│   ├── ErasureCertificates.lean       # 16 Init-only Lean 4.36.0 theorems (Tower, (4,6),(3,6),(3,10),(4,8),(5,12),(4,14))
│   └── neg/                           # 6 paired failing negative controls (all RC = 1)
├── scripts/                           # Reproducible campaign, exact-algebra, and Pillar III runners
├── artifacts/                         # Saved 20-instance frames, 9-decimal exact witnesses, algebra & Pillar III JSONs
├── paper/                             # LaTeX monograph + compiled PDF
└── tests/test_erasure_frames.py       # Automated verification suite (pytest)
```

---

## Quick Verification & Reproduction

```powershell
# 1. Python environment & verification suite (ruff, pytest, exact rational & algebraic audits)
uv sync
uv run --no-sync pytest -v

# 2. Strict Init-only Lean 4.36.0 kernel verification (29 theorems + 6 failing negative controls)
cd lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true ErasureFrames.lean
lake env lean -D warningAsError=true -D warn.sorry=true ErasureCertificates.lean

# 3. Compile LaTeX monograph
cd ..\paper
tectonic erasure_frames_frontier.tex
```

## Licensing

- **Code (`src/`, `cuda/`, `scripts/`, `lean/`, `tests/`):** MIT License ([LICENSE](LICENSE)).
- **Data, Frame Coordinates & Quantized Witnesses (`artifacts/`):** Creative Commons Zero v1.0 Universal ([LICENSE-DATA-CC0](LICENSE-DATA-CC0)).
- **Monograph (`paper/`) & documentation:** Creative Commons Attribution 4.0 International (CC BY 4.0) — see `LICENSE-DOCS-CC-BY-4.0`.
