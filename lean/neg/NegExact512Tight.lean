import ErasureCertificates

/-- Paired Negative Control: claiming the exact closed-form (5, 12) frame is uniformly tight
    (eigenvalue 10 * 12/5 = 24) MUST FAIL under Lean 4 kernel checking! -/
theorem neg_exact_5_12_tight_must_fail :
    ErasureCertificates.e512_1 = ErasureCertificates.Z5_13.ofInt 24 := by
  decide
