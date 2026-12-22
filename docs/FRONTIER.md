# Exact Constructions, 20-Instance Frontier Map & Repository Layout (`erasure-frames-frontier`)

Offloaded Pillar II exact closed-form constructions, 20-instance `sm_89` CUDA + Clarabel SQP tightness-breaking map, prior art attribution, and repository layout companion to [`../README.md`](../README.md). See [`PROOFS.md`](PROOFS.md) for Pillar I analytic theory & Lean 4.36.0 proofs and [`BENCHMARKS.md`](BENCHMARKS.md) for Pillar III quantized erasure benchmarks.

---

## Pillar II — Exact Closed-Form Constructions & Open-Frontier Record

- **New Closed-Form Algebraic Construction for Open `(5, 12)`:**

```math
V_{\min}(5, 12) = \frac{729\sqrt{5}(13 - 3\sqrt{13})}{549250} \approx 0.006479851665428455
```

  Exact degree-4 biquadratic minimal polynomial, `126` exact active 5-tuples verified to `2.1e-112`, strictly non-tight frame-operator eigenvalues in $`\mathbb{Q}(\sqrt{5})`$ (`+24.56%` over uniform tight FUNTF).

- **New Closed-Form Cyclotomic Construction for Open `(4, 14)`:**

```math
V_{\min}(4, 14) = \frac{3229955 + 1518474 z - 3294898 z^2}{16384}, \qquad z = 2\cos\!\left(\frac{2\pi}{7}\right)
```

  Exact cubic minimal polynomials for $`r_{1A}^2`$, $`r_{1B}^2`$, and $`V_{\min}`$, with `42` exact active 4-tuples verified to `1.3e-94` (`+5.16%` over FUNTF).

- **240-Digit Determination of Open Continuous `(3, 8)`:** `0.0660351767829634170247155882988...` (`KKT = 3.9e-141`, `+7.77%` over FUNTF).

- **New Open-Frontier Record on `(5, 14)`:** Clean-room `[4, 4, 4, 1, 1]` projective $`C_4`$ representation achieves **`0.000588357675`** (`KKT = 2.9e-11`, `44` active 5-tuples, exact rational 9-decimal score `588,357,657,666,677` vs. prior live `579,079,602,433,763`, **`+1.602%`**).

---

## 20-Instance `sm_89` CUDA + Clarabel SQP Tightness-Breaking Map

Across all 20 benchmarked instances (`artifacts/frontier_summary.json`), **14 of 20 instances** — including **all 7 open `P65` instances** — strictly break uniform frame tightness (`FUNTF`), while all 6 tight global optima achieve exact `100.00%` saturation of the Grassmannian Volume-Ratio Monotonicity Tower upper bound.

| `(d, n)` | Live `P65` | Unconstrained $`V_{\min}`$ | FUNTF $`V_{\min}`$ | Gain vs. FUNTF | Tower Ratio | KKT Residual | Orbit Partition |
| :---: | :---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `(3, 5)` | — | `0.255919631713` | `0.255919631713` | `+0.00%` | `100.00%` | `1.82e-13` | `[5]` (tight exact) |
| `(3, 6)` | Yes | `0.221114561800` | `0.221114561800` | `+0.00%` | `100.00%` | `1.57e-16` | `[6]` (icosahedron ETF) |
| `(4, 6)` | — | `0.140625000000` | `0.140625000000` | `+0.00%` | `100.00%` | `5.57e-11` | `[6]` (exact `9/64`) |
| `(3, 7)` | — | `0.091214320951` | `0.076259263116` | `+19.61%` | `95.35%` | `1.24e-09` | `[2, 2, 2, 1]` |
| `(4, 7)` | — | `0.069078248135` | `0.056300784098` | **`+22.70%`** | `97.81%` | `3.34e-09` | `[2, 2, 2, 1]` |
| `(5, 7)` | — | `0.082651518696` | `0.082651518696` | `+0.00%` | `100.00%` | `5.80e-12` | `[7]` (tight exact) |
| `(3, 8)` | Yes | `0.066035176783` | `0.061272695038` | `+7.77%` | `93.97%` | `2.42e-10` | `[4, 2, 2]` (240-digit) |
| `(4, 8)` | Yes | `0.049783309999` | `0.049783309999` | `+0.00%` | `100.00%` | `1.83e-10` | `[8]` (Clifford FUNTF) |
| `(5, 8)` | — | `0.037961724301` | `0.033881349448` | `+12.04%` | `97.70%` | `3.79e-09` | `[4, 2, 2]` |
| `(3, 9)` | — | `0.056624172694` | `0.054055183285` | `+4.75%` | `84.89%` | `1.95e-09` | `[6, 3]` |
| `(4, 9)` | — | `0.020111004836` | `0.019721940205` | `+1.97%` | `47.64%` | `1.49e-10` | `[2, 2, 2, 2, 1]` |
| `(5, 9)` | — | `0.015060196661` | `0.014540592074` | `+3.57%` | `48.39%` | `2.25e-10` | `[2, 2, 2, 2, 1]` |
| `(3, 10)` | Yes | `0.056587557222` | `0.056587557222` | `+0.00%` | `100.00%` | `3.36e-17` | `[10]` (tight exact) |
| `(4, 10)` | Yes | `0.014086517486` | `0.012328650538` | `+14.26%` | `36.49%` | `4.58e-14` | `[5, 5]` |
| `(5, 10)` | Yes | `0.011149380119` | `0.011135497279` | `+0.12%` | `42.31%` | `1.27e-10` | `[4, 4, 2]` |
| `(3, 12)` | Yes | `0.018918674101` | `0.017817656501` | `+6.18%` | `45.06%` | `4.06e-13` | `[3, 3, 3, 3]` |
| `(4, 12)` | Yes | `0.006130990397` | `0.005673740895` | `+8.06%` | `21.80%` | `2.34e-10` | `[4, 4, 4]` |
| **`(5, 12)`** | Yes | **`0.006479851665`** | `0.005202160359` | **`+24.56%`** | `35.15%` | `1.36e-14` | `[6, 6]` (exact biquadratic) |
| **`(4, 14)`** | Yes | **`0.001993852348`** | `0.001895964022` | `+5.16%` | `10.83%` | `2.38e-14` | `[7, 7]` (exact cyclotomic) |
| **`(5, 14)`** | Yes | **`0.000588357675`** | `0.000539657602` | `+9.02%` | `4.74%` | `2.85e-11` | `[4, 4, 4, 1, 1]` (`+1.602%` live record) |

---

## Prior Art Attribution

We transparently credit **Ethan Hendren** ([`10.5281/zenodo.24698146`](https://doi.org/10.5281/zenodo.24698146), Dec 1, 2026; [`10.5281/zenodo.24987005`](https://doi.org/10.5281/zenodo.24987005), Dec 8, 2026; and [`FramesLean`](https://doi.org/10.5281/zenodo.24987009)) for prior Parseval-frame duality, link/projection and deletion monotonicity, exact rank-2, `(d, d + 2)`, `(3, 6)`, `(3, 7)`, and `(3, 8)` optima, and the unit-vector transfer theorem (`Thm. 5.6`), whose exact `(3, 7)` and `(3, 8)` Parseval optima tighten 9 rows above; **M. Fincher** (`arXiv:1608.06011`) for `(d, d + 1)` and **J. Cahill & P. G. Casazza** (2023) for Parseval total volume; **`zzzcy`** (`#308`, Oct 6, 2026) for the four finite-instance computer-assisted proofs on `(3, 6)`, `(3, 8)` 9-decimal grid, `(3, 10)`, and `(4, 8)`; and **Joost de Winter** for the seven live open MinMax Arena `P65` benchmark records (snapshot `2026-12-14`).

---

## Repository Structure

```text
erasure-frames-frontier/
├── assets/
│   ├── hero-{light,dark}.svg          # Dual-theme GitHub README hero banner
│   └── frontier-chart-{light,dark}.svg # Dual-theme tightness-breaking & 4-bit MMSE chart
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
├── docs/
│   ├── FRONTIER.md                    # Exact constructions, 20-instance map & repo layout
│   ├── PROOFS.md                      # Pillar I analytic theorems, Lean 4.36.0 suite & reproduction
│   └── BENCHMARKS.md                  # Pillar III quantized 768-dim erasure phase diagram
├── paper/                             # 9-page LaTeX monograph source (erasure_frames_frontier.tex)
├── tests/test_erasure_frames.py       # Automated verification suite (pytest)
├── llms.txt / AGENTS.md               # Machine discovery card & agent verification invariants
└── SHA256SUMS.txt                     # LF-only cryptographic checksums of all tracked artifacts
```
