<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Erasure-Robust Measurement Frames (P65) — Grassmannian Volume Tower, Exact (5,12) &amp; (4,14), +1.602% Live (5,14) Record &amp; 29 Lean 4.36.0 Proofs" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/erasure-frames-frontier/releases/tag/v1.1.0"><img src="https://img.shields.io/badge/Release-v1.1.0-1a73e8?style=flat-square" alt="Release v1.1.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25201450"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25201450-0f9d58?style=flat-square" alt="Zenodo Concept DOI"></a>
  <a href="https://github.com/inSeas0n/erasure-frames-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/erasure-frames-frontier/ci.yml?branch=main&amp;style=flat-square&amp;label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%7C_CC0--1.0_%7C_CC--BY--4.0-5f6368?style=flat-square" alt="Hybrid License"></a>
  <a href="https://jordanendres.com/records#erasure-frames"><img src="https://img.shields.io/badge/Showcase-jordanendres.com-7c3aed?style=flat-square" alt="Showcase"></a>
  <a href="https://jordanendres.com/papers/erasure-frames-frontier.pdf"><img src="https://img.shields.io/badge/Preprint-9_pp_PDF-d93025?style=flat-square" alt="Preprint PDF"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar I · Geometry](https://jordanendres.com/records) · Related: [`grassmannian-records`](https://github.com/inSeas0n/grassmannian-records) · [`complex-projective-frontier`](https://github.com/inSeas0n/complex-projective-frontier) · [`probe-codebook-frontier`](https://github.com/inSeas0n/probe-codebook-frontier) · [Agent Index](llms.txt) · [All 16 Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# Erasure-Robust Measurement Frames (`P65`)

Analytic ceilings, pure `Init`-only Lean 4.36.0 kernel certificates, exact closed-form algebraic constructions, and a quantized erasure phase diagram for the maximin frame-volume problem $`V_{\min}(d, n) = \max_{v_j \in S^{d-1}} \min_{\lvert S \rvert = d} \det(V_S^{\top} V_S)`$ (MinMax Arena `P65`). Solves the infinite family $`(d, d + 2)`$ via a Universal Grassmannian Volume-Ratio Monotonicity Tower, breaks uniform tightness on 14/20 instances, proves exact `(5, 12)` and `(4, 14)` formulas, and sets a `+1.602%` live open-frontier record on `(5, 14)`.

| Domain / Instance | Epistemic Tier | Verified Result | Primary Artifact |
| :--- | :--- | :--- | :--- |
| **Init-Only Lean 4.36.0** | `LEAN_KERNEL` | **29** zero-sorry theorems + **6/6** failing neg controls (incl. all 70 `(4,8)` minors) | [`lean/ErasureCertificates.lean`](lean/ErasureCertificates.lean) |
| **Grassmannian Volume Tower** | `EXACT_ALGEBRAIC` | Exact `(d, d+2)` for all $`d \ge 2`$; up to `8.14×` sharper than Cauchy–Binet | [`docs/PROOFS.md`](docs/PROOFS.md) |
| **Exact `(5, 12)` & `(4, 14)`** | `EXACT_ALGEBRAIC` | Biquadratic `(5, 12)` (`+24.56%` vs. FUNTF) & cyclotomic `(4, 14)` in $`2\cos(2\pi/7)`$ | [`docs/FRONTIER.md`](docs/FRONTIER.md) |
| **Live Record `(5, 14)`** | `EXACT_ALGEBRAIC` | **`0.000588357675`** (`588,357,657,666,677` exact 9-dec, **`+1.602%`** vs. live `P65`) | [`artifacts/quantized_9dec/p65_d5_n14.json`](artifacts/quantized_9dec/p65_d5_n14.json) |
| **20-Instance Frontier Map** | `EXACT_ALGEBRAIC` | **14/20** instances (7/7 open `P65`) break FUNTF tightness (`+0.12%` to `+24.56%`) | [`artifacts/frontier_summary.json`](artifacts/frontier_summary.json) |
| **768-Dim Quantized MMSE** | `EMPIRICAL_BENCH` | `0%` failure (vs. `35.7%` Petersen ETF), `1.94×–3.47×` lower MSE, `+7.1%..+13.5%` Recall@5 | [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) |

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/frontier-chart-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/frontier-chart-light.svg">
    <img alt="Erasure-Robust Measurement Frames (P65) Tightness Breaking, Closed-Form Optima and 4-Bit MMSE" src="assets/frontier-chart-light.svg" width="100%">
  </picture>
</p>

---

## 60-Second CPU Verification

Run the read-only CPU verification suite (exact Bareiss rational audit of all 11 quantized 9-decimal `P65` witnesses, 20-instance Tower/KKT verification, exact `(5, 12)`/`(4, 14)`/`(5, 14)` assertions, Pillar III integrity, 29 Lean 4.36.0 theorems + 6 negative controls, and `SHA256SUMS.txt`):

```bash
uv sync
uv run --no-sync pytest -v tests/test_erasure_frames.py
(cd lean && lake build && for f in neg/Neg*.lean; do ! lake env lean "$f"; done)
sha256sum -c SHA256SUMS.txt
```

---

## Deep-Dive Documentation & Citation

- **Exact `(5, 12)` / `(4, 14)` / `(5, 14)` Constructions, 20-Instance Map, Prior Art & Repo Tree:** [`docs/FRONTIER.md`](docs/FRONTIER.md)
- **Grassmannian Volume Tower, Petersen Catastrophe, 29 Lean 4.36.0 Proofs & Commands:** [`docs/PROOFS.md`](docs/PROOFS.md)
- **Pillar III Quantized 768-Dim Erasure Phase Diagram & Honest Tradeoffs:** [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md)
- **Machine Index & Agent Invariants:** [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md) · [`SHA256SUMS.txt`](SHA256SUMS.txt)
- **Monograph (`CC-BY-4.0`):** [`paper/erasure_frames_frontier.tex`](paper/erasure_frames_frontier.tex) · [9-page Open-Access PDF (`jordanendres.com`)](https://jordanendres.com/papers/erasure-frames-frontier.pdf)

<details>
<summary>BibTeX Citation (v1.1.0 · Zenodo Concept DOI 10.5281/zenodo.25201450)</summary>

```bibtex
@software{endres2026erasureframes,
  author       = {Jordan D. Endres},
  title        = {Erasure-Robust Measurement Frames: Grassmannian Projection Ceilings, Tightness Breaking, Exact Algebraic Optima, Lean 4 Certificates, and Quantized Erasure Phase Diagrams},
  year         = {2026},
  month        = dec,
  version      = {1.1.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25201450},
  url          = {https://doi.org/10.5281/zenodo.25201450}
}
```

</details>

- **Author & Archival Identity:** Jordan D. Endres (`Independent Researcher`, [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [`jordanendres.com`](https://jordanendres.com)) · Concept DOI [`10.5281/zenodo.25201450`](https://doi.org/10.5281/zenodo.25201450)
- **Prior Art:** Credits **E. Hendren** ([`24698146`](https://doi.org/10.5281/zenodo.24698146), Dec 1; [`24987005`](https://doi.org/10.5281/zenodo.24987005), Dec 8) for prior Parseval duality, link/deletion monotonicity, exact `(2,k)`/`(d,d+2)`/`(3,6)`–`(3,8)` optima, and Thm. 5.6 transfer; Fincher (`arXiv:1608.06011`); `zzzcy` (`#308`, Oct 6, 2026); and Joost de Winter (open `P65`, Dec 14, 2026).
- **Hybrid Licensing:** Code & Lean proofs (`src/`, `cuda/`, `scripts/`, `lean/`, `tests/`) — **MIT** ([`LICENSE`](LICENSE)) · Frame coordinates & witnesses (`artifacts/`) — **CC0-1.0** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)) · Monograph (`paper/`) & docs (`docs/`) — **CC-BY-4.0** ([`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0))

---

*AI Assistance Disclosure: Research tooling, formalization scripts, and manuscript drafts are developed with AI assistance (Gemini 4 Neon xHigh); all mathematical statements, Lean 4 / Z3 proofs, and empirical benchmarks are independently machine-verified and human-reviewed.*

*Affiliation Disclaimer: This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.*
