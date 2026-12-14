import ErasureCertificates

/-- Paired Negative Control: corrupting a single entry of matB48 breaks B^2 = 2I / Clifford algebra.
    MUST FAIL under Lean 4 kernel checking! -/
def corruptB48 (i j : Nat) : Int :=
  if i == 0 && j == 4 then -1 else ErasureCertificates.matB48 i j

def checkCorruptClifford : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      let dot := (List.range 8).foldl (fun acc k => acc + corruptB48 i k * corruptB48 k j) 0
      dot == (if i == j then (2 : Int) else 0)

theorem neg_corrupt_clifford_must_fail : checkCorruptClifford = true := by
  decide
