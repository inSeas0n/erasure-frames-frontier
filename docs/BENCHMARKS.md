# Pillar III — Dual-Regime Quantized Erasure Phase Diagram (`erasure-frames-frontier`)

Offloaded empirical benchmark methodology and quantized erasure results companion to [`../README.md`](../README.md). Raw verified benchmark artifacts live in [`artifacts/pillar3/phase_diagram_v2.json`](../artifacts/pillar3/phase_diagram_v2.json) and are verified mechanically by `test_pillar3_phase_diagram_integrity` in [`tests/test_erasure_frames.py`](../tests/test_erasure_frames.py).

---

## Experimental Setup

- **Dataset:** `256` real 768-dimensional `embeddinggemma-2` vectors partitioned into `3,072` blocks across `(d, n)` frame geometries `(3, 8)`, `(4, 8)`, `(5, 10)`, `(5, 12)`, and `(5, 14)`.
- **Quantization & Decoders:** `2`–`8`-bit uniform scalar quantization evaluated under both standard Least Squares (`LS`) and analytical Bennett Wiener Minimum Mean-Squared Error (`MMSE`) reconstruction.
- **Statistical Rigor:** Paired cluster bootstrap with `n_boot = 5,000` resamples reporting 95% confidence intervals alongside end-to-end 768-dimensional semantic retrieval `Recall@5`.

---

## Headline Empirical Findings

- **Maximal Erasure (`e = n - d`) & 4-Bit MMSE:**
  - `p65_opt` frames achieve **`0%` rank-deficiency failure** across every surviving $`d`$-subset (vs. `90/252 = 35.71%` exact zero 5-minors on the `(5, 10)` Petersen ETF `p60_etf`).
  - `p65_opt` cuts random-erasure reconstruction MSE by **`1.94×`–`3.47×`** relative to `p60_etf` and Vandermonde baselines, with 95% bootstrap CI lower bounds strictly exceeding `1.05×` vs. `p60_etf` and `2.0×` vs. Vandermonde across all 5 cases.
  - End-to-end 768-dimensional retrieval `Recall@5` improves by **`+7.1%` to `+13.5%`** (e.g., `87.27%` vs. `77.27%` for Petersen ETF on `(5, 10)`).
- **2-Bit Noise Blowup & Bennett Wiener Regularization:**
  - Analytical Bennett Wiener MMSE eliminates severe 2-bit LS noise amplification (`20.8×` MSE reduction on `(5, 10)`).
- **Honest Tradeoff Boundary:**
  - At low erasure counts and low 2-bit SNR where worst-case conditioning is not active, uniform tight frames (`FUNTF`) minimize average-case white-noise MSE while non-tight `p65_opt` frames trade slight average-case margin for worst-case maximal-erasure survival.
