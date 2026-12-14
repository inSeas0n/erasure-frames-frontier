-- Negative control 1 (MUST FAIL): Plucker quad sum cannot be sharpened to 801/100 * m.
-- Concrete integer counterexample: p = (70, 70, 70, 70, 98, 100), m = 4900:
--   70*70 - 98*100 + 70*70 = 4900 - 9800 + 4900 = 0,
--   sum p_i^2 = 39204, 100 * 39204 = 3920400 < 801 * 4900 = 3924900.
theorem neg_plucker_quad_too_tight :
    ∀ p1 p2 p3 p4 p5 p6 m : Int,
      0 ≤ m →
      p1 * p2 - p3 * p4 + p5 * p6 = 0 →
      m ≤ p1 * p1 → m ≤ p2 * p2 → m ≤ p3 * p3 →
      m ≤ p4 * p4 → m ≤ p5 * p5 → m ≤ p6 * p6 →
      801 * m ≤ 100 * (p1 * p1 + p2 * p2 + p3 * p3 + p4 * p4 + p5 * p5 + p6 * p6) := by
  intro p1 p2 p3 p4 p5 p6 m hm hsyz h1 h2 h3 h4 h5 h6
  omega
