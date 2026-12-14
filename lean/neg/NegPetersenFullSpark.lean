-- Negative control 3 (MUST FAIL): Claiming the Petersen (5,10) real ETF is full spark!
import ErasureFrames

theorem neg_petersen_full_spark :
    ErasureFrames.petersenZeroMinorCount = 0 := by
  decide
