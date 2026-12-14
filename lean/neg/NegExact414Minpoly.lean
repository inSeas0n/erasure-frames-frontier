import ErasureCertificates

/-- Paired Negative Control: corrupting the constant term of our exact (4, 14) cubic minimal polynomial
    by +1 MUST FAIL under Lean 4 kernel checking! -/
theorem neg_exact_4_14_minpoly_must_fail :
    ErasureCertificates.evalCubicZCos7 4398046511104 2228846166278144 (-317936317504569344) 633909212326118 16384
      ErasureCertificates.vmin_414_x16384 = ErasureCertificates.ZCos7.zero := by
  decide
