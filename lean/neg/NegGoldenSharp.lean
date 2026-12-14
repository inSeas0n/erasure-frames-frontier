-- Negative control 2 (MUST FAIL): 5-cycle Plucker golden bound 5*phi^2 ~= 13.09017
-- cannot be sharpened to 13.10 * s^2 (Cassini/Fibonacci counterexample s=55, b_i=89!).
theorem neg_golden_too_tight :
    ∀ b0 b1 b2 b3 b4 s : Int,
      0 < s → 0 < b0 → 0 < b1 → 0 < b2 → 0 < b3 → 0 < b4 →
      s * s + s * b3 ≤ b0 * b1 →
      s * s + s * b4 ≤ b1 * b2 →
      s * s + s * b0 ≤ b2 * b3 →
      s * s + s * b1 ≤ b3 * b4 →
      s * s + s * b2 ≤ b4 * b0 →
      1310 * s ^ 2 ≤ 100 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) := by
  intro b0 b1 b2 b3 b4 s hs hb0 hb1 hb2 hb3 hb4 h01 h12 h23 h34 h40
  omega
