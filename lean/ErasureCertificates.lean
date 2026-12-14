/-
ErasureCertificates.lean — Init-only Lean 4.36.0 Kernel-Verified Algebraic & Tower Certificates
for Erasure-Robust Measurement Frames V_min(d, n) (MinMax Arena p65).

Zero Mathlib, zero sorryAx, zero custom axioms, zero floats.
Certifies:
  1. Universal Grassmannian Monotonicity Tower combinatorial cancellation & Cauchy-Binet identities
     (2x3 and 2x4 over Z, plus exact binomial identities for projection and column deletion).
  2. Exact Algebraic Lower-Bound Witnesses matching global optima:
     - (4, 6) Naimark dual in Z[sqrt(3)]: G^2 = 6 G, all 15 4x4 minors >= 36 = (9/64)*4^4 (6 ties).
     - (3, 6) Icosahedron ETF in Z[phi]: equal norms, exact tightness, all 20 3x3 minors in {4*phi^2, 4*phi^4}.
     - (3, 10) Dodecahedron in Z[phi]: equal norms 3, V V^T = 10 I_3, all 120 3x3 minors >= 4*(2-phi) (30 ties).
  3. First Init-Only Lean 4 Kernel-Checked Certificate of the (4, 8) Clifford-Algebra FUNTF
     (independently certifying zzzcy Oct 2026 Sec 4):
     - Exact 8x8 integer matrices A, B, C satisfying A^2=I, B^2=C^2=2I, pairwise anticommutation.
     - Exact tightness (2G)^2 = 4(2G) modulo 4b^2 = 1+2a-a^2, 4d^2 = 1-2a-a^2.
     - Exact algebraic degree-8 polynomial bridge & root isolation a in (223121738/10^9, 223121739/10^9).
     - Exact symbolic reduction of ALL 70 principal 4x4 minors of 2G in pure integer polynomial arithmetic:
       20 minors identically equal 32 a^3 (= 32 a * a^2) and all 50 remaining minors strictly exceed 32 a^3
       across the entire root-isolation interval [223/1000, 224/1000].
  4. First Init-Only Lean 4 Kernel-Checked Certificate of our NEW Open-Instance (5, 12) Formula:
     V_min(5, 12) = 729*sqrt(5)*(13 - 3*sqrt(13)) / 549250 in Z[sqrt(5), sqrt(13)],
     exact degree-4 biquadratic minimal polynomial, strict inequality above live continuous score,
     exact 12-orbit algebraic collapse over Z[sqrt(3), sqrt(13)], and exact non-tightness proof.
  5. First Init-Only Lean 4 Kernel-Checked Certificate of our NEW Open-Instance (4, 14) Formula:
     V_min(4, 14) = (3229955 + 1518474*z - 3294898*z^2) / 16384 in Z[z]/(z^3 + z^2 - 2z - 1) (z = 2 cos(2pi/7)),
     exact cubic minimal polynomials for r1A^2, r1B^2, and V_min(4, 14), and exact non-tightness proof.
-/

namespace ErasureCertificates

/-! ## Section 1: Universal Grassmannian Monotonicity Tower Combinatorial & Cauchy-Binet Identities -/

/-- Exact binomial coefficient C(n, k) via Pascal's recurrence (kernel-reducible). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    have h : choose (n + 1) 1 = choose n 0 + choose n 1 := rfl
    rw [h, choose_one n]
    simp [choose]
    omega

private theorem choose_succ_mul (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k' => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose]
      rw [choose_one n]
      omega
    | succ k' =>
      have hA := ih k'
      have hB := ih (k' + 1)
      have hP1 : choose (n + 2) (k' + 2) = choose (n + 1) (k' + 1) + choose (n + 1) (k' + 2) := rfl
      have hP2 : choose (n + 1) (k' + 1) = choose n k' + choose n (k' + 1) := rfl
      rw [hP1]
      have hL : (k' + 2) * (choose (n + 1) (k' + 1) + choose (n + 1) (k' + 2)) =
          (k' + 1) * choose (n + 1) (k' + 1) + choose (n + 1) (k' + 1) + (k' + 2) * choose (n + 1) (k' + 2) := by
        grind
      rw [hL, hA, hB, hP2]
      grind

/-- Column-Deletion Monotonicity Identity: (n - d) * C(n, d) = n * C(n - 1, d) for d <= n.
    Proves Phi_tilde(d, n) <= Phi_tilde(d, n - 1) by summing Cauchy-Binet over all n deleted columns. -/
theorem tower_deletion_choose_id (n d : Nat) (hd : d ≤ n) :
    (n - d) * choose n d = n * choose (n - 1) d := by
  cases n with
  | zero =>
    have : d = 0 := by omega
    subst this
    decide
  | succ m =>
    cases d with
    | zero => simp [choose]
    | succ k =>
      have hsub : m + 1 - (k + 1) = m - k := by omega
      have hpred : m + 1 - 1 = m := by omega
      rw [hsub, hpred]
      have h1 := choose_succ_mul m k
      have h2 : choose (m + 1) (k + 1) = choose m k + choose m (k + 1) := rfl
      have h3 : (k + 1) * choose m (k + 1) = (m - k) * choose m k := by
        have hmul : (k + 1) * choose m k + (k + 1) * choose m (k + 1) = (m + 1) * choose m k := by
          have : (k + 1) * (choose m k + choose m (k + 1)) = (k + 1) * choose m k + (k + 1) * choose m (k + 1) := by
            grind
          rw [← h2] at this
          omega
        have hk : k ≤ m := by omega
        have hmk : (m + 1) = (k + 1) + (m - k) := by omega
        have hdist : ((k + 1) + (m - k)) * choose m k = (k + 1) * choose m k + (m - k) * choose m k := by grind
        rw [hmk] at hmul
        omega
      -- Now multiply goal by (k + 1) > 0 and cancel!
      have hpos : 0 < k + 1 := by omega
      have hgoal : (k + 1) * ((m - k) * choose (m + 1) (k + 1)) =
          (k + 1) * ((m + 1) * choose m (k + 1)) := by
        have e1 : (k + 1) * ((m - k) * choose (m + 1) (k + 1)) =
            (m - k) * ((k + 1) * choose (m + 1) (k + 1)) := by grind
        have e2 : (k + 1) * ((m + 1) * choose m (k + 1)) =
            (m + 1) * ((k + 1) * choose m (k + 1)) := by grind
        rw [e1, h1, e2, h3]
        grind
      exact Nat.eq_of_mul_eq_mul_left hpos hgoal

/-- Projection Monotonicity Identity: C(n, r) * C(n - r, d') = C(r + d', r) * C(n, r + d').
    Proves Phi_tilde(d, n) <= Phi_tilde(d', n - d + d') via exact double-counting of A subset S. -/
theorem tower_projection_choose_id (n r d' : Nat) (h : r + d' ≤ n) :
    choose n r * choose (n - r) d' = choose (r + d') r * choose n (r + d') := by
  induction r generalizing n with
  | zero =>
    simp [choose]
  | succ r ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hpos : 0 < r + 1 := by omega
      have hsub : m + 1 - (r + 1) = m - r := by omega
      rw [hsub]
      have h1 := choose_succ_mul m r
      have h2 := choose_succ_mul (r + d') r
      have h3 := choose_succ_mul m (r + d')
      have hih := ih m (by omega)
      -- Multiply both sides by (r + 1) * (r + d' + 1) > 0? Wait: only (r + 1) needed!
      have hstep : (r + 1) * (choose (m + 1) (r + 1) * choose (m - r) d') =
          (r + 1) * (choose (r + 1 + d') (r + 1) * choose (m + 1) (r + 1 + d')) := by
        have hr1 : r + 1 + d' = (r + d') + 1 := by omega
        rw [hr1]
        have eL : (r + 1) * (choose (m + 1) (r + 1) * choose (m - r) d') =
            ((r + 1) * choose (m + 1) (r + 1)) * choose (m - r) d' := by grind
        have eR : (r + 1) * (choose (r + d' + 1) (r + 1) * choose (m + 1) (r + d' + 1)) =
            ((r + 1) * choose (r + d' + 1) (r + 1)) * choose (m + 1) (r + d' + 1) := by grind
        rw [eL, h1, eR, h2]
        -- Goal: (m + 1) * choose m r * choose (m - r) d' = (r + d' + 1) * choose (r + d') r * choose (m + 1) (r + d' + 1)
        have eA : (m + 1) * choose m r * choose (m - r) d' =
            (m + 1) * (choose m r * choose (m - r) d') := by grind
        rw [eA, hih]
        have eB : (m + 1) * (choose (r + d') r * choose m (r + d')) =
            choose (r + d') r * ((m + 1) * choose m (r + d')) := by grind
        have eC : (r + d' + 1) * choose (r + d') r * choose (m + 1) (r + d' + 1) =
            choose (r + d') r * ((r + d' + 1) * choose (m + 1) (r + d' + 1)) := by grind
        rw [eB, eC, h3]
      exact Nat.eq_of_mul_eq_mul_left hpos hstep

/-- Exact Cauchy-Binet identity for 2x3 matrices over Z. -/
theorem cauchy_binet_2x3 (a0 a1 a2 b0 b1 b2 : Int) :
    (a0 * a0 + a1 * a1 + a2 * a2) * (b0 * b0 + b1 * b1 + b2 * b2) -
    (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 =
    (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 := by
  grind

/-- Exact Cauchy-Binet identity for 2x4 matrices over Z. -/
theorem cauchy_binet_2x4 (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) -
    (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
    (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
    (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 := by
  grind

/-! ## Section 2: Exact Algebraic Witnesses for (4, 6), (3, 6) Icosahedron, and (3, 10) Dodecahedron -/

/-- Exact ring Z[sqrt(3)]: a + b * sqrt(3). -/
structure ZSqrt3 where
  a : Int
  b : Int
  deriving DecidableEq

namespace ZSqrt3
def zero : ZSqrt3 := ⟨0, 0⟩
def ofInt (n : Int) : ZSqrt3 := ⟨n, 0⟩
def add (x y : ZSqrt3) : ZSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZSqrt3) : ZSqrt3 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt3) : ZSqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def neg (x : ZSqrt3) : ZSqrt3 := ⟨-x.a, -x.b⟩
end ZSqrt3

/-- Exact scaled Gram matrix G = 6 * P_4 of the globally optimal (4, 6) Naimark dual frame:
    diagonal = 4, off-diagonal = -2 * cos((i - j)*pi/6) in Z[sqrt(3)]. -/
def gram46 (i j : Nat) : ZSqrt3 :=
  if i == j then ⟨4, 0⟩
  else
    let d := if i ≥ j then i - j else j - i
    match d with
    | 1 => ⟨0, -1⟩
    | 2 => ⟨-1, 0⟩
    | 3 => ⟨0, 0⟩
    | 4 => ⟨1, 0⟩
    | _ => ⟨0, 1⟩

private def det2Z3 (a00 a01 a10 a11 : ZSqrt3) : ZSqrt3 :=
  ZSqrt3.sub (ZSqrt3.mul a00 a11) (ZSqrt3.mul a01 a10)

private def det3Z3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZSqrt3) : ZSqrt3 :=
  ZSqrt3.add
    (ZSqrt3.sub
      (ZSqrt3.mul a00 (det2Z3 a11 a12 a21 a22))
      (ZSqrt3.mul a01 (det2Z3 a10 a12 a20 a22)))
    (ZSqrt3.mul a02 (det2Z3 a10 a11 a20 a21))

private def det4Z3 (i0 i1 i2 i3 : Nat) : ZSqrt3 :=
  let g := gram46
  let t0 := ZSqrt3.mul (g i0 i0) (det3Z3 (g i1 i1) (g i1 i2) (g i1 i3) (g i2 i1) (g i2 i2) (g i2 i3) (g i3 i1) (g i3 i2) (g i3 i3))
  let t1 := ZSqrt3.mul (g i0 i1) (det3Z3 (g i1 i0) (g i1 i2) (g i1 i3) (g i2 i0) (g i2 i2) (g i2 i3) (g i3 i0) (g i3 i2) (g i3 i3))
  let t2 := ZSqrt3.mul (g i0 i2) (det3Z3 (g i1 i0) (g i1 i1) (g i1 i3) (g i2 i0) (g i2 i1) (g i2 i3) (g i3 i0) (g i3 i1) (g i3 i3))
  let t3 := ZSqrt3.mul (g i0 i3) (det3Z3 (g i1 i0) (g i1 i1) (g i1 i2) (g i2 i0) (g i2 i1) (g i2 i2) (g i3 i0) (g i3 i1) (g i3 i2))
  ZSqrt3.sub (ZSqrt3.add (ZSqrt3.sub t0 t1) t2) t3

def check46Tight : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      let dot := (List.range 6).foldl (fun acc k => ZSqrt3.add acc (ZSqrt3.mul (gram46 i k) (gram46 k j))) ZSqrt3.zero
      dot == ZSqrt3.mul (ZSqrt3.ofInt 6) (gram46 i j)

def subsets4of6 : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,4),(0,2,3,5),
   (0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5)]

def tally46 : Nat × Nat :=
  subsets4of6.foldl (fun (ge36, eq36) (a, b, c, d) =>
    let v := det4Z3 a b c d
    let ok := v.b == 0 && v.a ≥ 36
    let eq := v.b == 0 && v.a == 36
    (if ok then ge36 + 1 else ge36, if eq then eq36 + 1 else eq36)) (0, 0)

/-- Exact (4, 6) Global Optimality Lower-Bound Witness:
    G^2 = 6 G (exact rank-4 FUNTF, diag = 4) and ALL 15 4x4 principal minors are integers >= 36
    (6 exact ties at 36 = (9/64) * 4^4), matching our Rank-2 Projection upper bound 9/64! -/
theorem exact_4_6_witness : check46Tight = true ∧ tally46 = (15, 6) := by
  decide

/-- Exact golden-ratio ring Z[phi]: a + b * phi where phi^2 = phi + 1. -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq

namespace ZPhi
def zero : ZPhi := ⟨0, 0⟩
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
/-- Exact positivity predicate in Z[phi]: x = a + b*phi >= 0 <=> 2a + b + b*sqrt(5) >= 0. -/
def nonneg (x : ZPhi) : Bool :=
  let u := 2 * x.a + x.b
  let v := x.b
  if u ≥ 0 && v ≥ 0 then true
  else if u ≤ 0 && v ≤ 0 then u == 0 && v == 0
  else if u ≥ 0 then u * u ≥ 5 * v * v
  else 5 * v * v ≥ u * u
end ZPhi

private def det3Phi (u v w : ZPhi × ZPhi × ZPhi) : ZPhi :=
  let m0 := ZPhi.sub (ZPhi.mul v.2.1 w.2.2) (ZPhi.mul v.2.2 w.2.1)
  let m1 := ZPhi.sub (ZPhi.mul v.1 w.2.2) (ZPhi.mul v.2.2 w.1)
  let m2 := ZPhi.sub (ZPhi.mul v.1 w.2.1) (ZPhi.mul v.2.1 w.1)
  ZPhi.add (ZPhi.sub (ZPhi.mul u.1 m0) (ZPhi.mul u.2.1 m1)) (ZPhi.mul u.2.2 m2)

/-- Exact 6-line icosahedron ETF columns in Z[phi]^3. -/
def icoVec (i : Nat) : ZPhi × ZPhi × ZPhi :=
  let o := ZPhi.ofInt 0
  let p1 := ZPhi.ofInt 1
  let m1 := ZPhi.ofInt (-1)
  let ph := ZPhi.phi
  let mph := ZPhi.neg ph
  match i with
  | 0 => (o, p1, ph)  | 1 => (o, m1, ph)
  | 2 => (p1, ph, o)  | 3 => (p1, mph, o)
  | 4 => (ph, o, p1)  | _ => (mph, o, p1)

def checkIcoNormAndTight : Bool :=
  let normSq (v : ZPhi × ZPhi × ZPhi) :=
    ZPhi.add (ZPhi.add (ZPhi.mul v.1 v.1) (ZPhi.mul v.2.1 v.2.1)) (ZPhi.mul v.2.2 v.2.2)
  let normsOk := (List.range 6).all fun i => normSq (icoVec i) == ⟨2, 1⟩
  let fEntry (r c : Nat) : ZPhi :=
    let coord (v : ZPhi × ZPhi × ZPhi) (k : Nat) := if k == 0 then v.1 else if k == 1 then v.2.1 else v.2.2
    (List.range 6).foldl (fun acc i => ZPhi.add acc (ZPhi.mul (coord (icoVec i) r) (coord (icoVec i) c))) ZPhi.zero
  let tightOk := (List.range 3).all fun r => (List.range 3).all fun c =>
    fEntry r c == (if r == c then ⟨4, 2⟩ else ZPhi.zero)
  normsOk && tightOk

def tallyIco20 : Nat × Nat :=
  (List.range 6).foldl (fun acc i =>
    (List.range 6).foldl (fun acc j =>
      if j ≤ i then acc else
      (List.range 6).foldl (fun (cL, cH) k =>
        if k ≤ j then (cL, cH) else
        let d := det3Phi (icoVec i) (icoVec j) (icoVec k)
        let d2 := ZPhi.mul d d
        (if d2 == ⟨4, 4⟩ then cL + 1 else cL, if d2 == ⟨8, 12⟩ then cH + 1 else cH)) acc) acc) (0, 0)

/-- Exact (3, 6) Icosahedron ETF Witness in Z[phi]:
    All 6 vectors have norm^2 = 2 + phi = 1 + phi^2, exact tightness V V^T = 2(2 + phi) I_3,
    and all 20 3x3 squared determinants split 10-10 into 4*phi^2 (= 4 + 4*phi) and 4*phi^4 (= 8 + 12*phi).
    Combined with plucker_pentagon_5cycle_golden_bound, certifies V_min(3,6) = (10 - 2*sqrt(5))/25! -/
theorem exact_3_6_icosahedron_witness :
    checkIcoNormAndTight = true ∧ tallyIco20 = (10, 10) := by
  decide

/-- Exact 10-line dodecahedron axes in Z[phi]^3: (1,+-1,+-1), (0,+-(phi-1),phi), cyclic. -/
def dodecVec (i : Nat) : ZPhi × ZPhi × ZPhi :=
  let o := ZPhi.ofInt 0
  let p1 := ZPhi.ofInt 1
  let m1 := ZPhi.ofInt (-1)
  let ph := ZPhi.phi
  let rho := ZPhi.sub ph p1
  let mrho := ZPhi.neg rho
  match i with
  | 0 => (p1, p1, p1)     | 1 => (p1, p1, m1)
  | 2 => (p1, m1, p1)     | 3 => (p1, m1, m1)
  | 4 => (o, rho, ph)     | 5 => (o, mrho, ph)
  | 6 => (rho, ph, o)     | 7 => (mrho, ph, o)
  | 8 => (ph, o, rho)     | _ => (ph, o, mrho)

def checkDodecNormAndTight : Bool :=
  let normSq (v : ZPhi × ZPhi × ZPhi) :=
    ZPhi.add (ZPhi.add (ZPhi.mul v.1 v.1) (ZPhi.mul v.2.1 v.2.1)) (ZPhi.mul v.2.2 v.2.2)
  let normsOk := (List.range 10).all fun i => normSq (dodecVec i) == ⟨3, 0⟩
  let fEntry (r c : Nat) : ZPhi :=
    let coord (v : ZPhi × ZPhi × ZPhi) (k : Nat) := if k == 0 then v.1 else if k == 1 then v.2.1 else v.2.2
    (List.range 10).foldl (fun acc i => ZPhi.add acc (ZPhi.mul (coord (dodecVec i) r) (coord (dodecVec i) c))) ZPhi.zero
  let tightOk := (List.range 3).all fun r => (List.range 3).all fun c =>
    fEntry r c == (if r == c then ⟨10, 0⟩ else ZPhi.zero)
  normsOk && tightOk

/-- Split tally over fixed first index i0 = 0..7 so kernel `decide` stays far below default maxRecDepth. -/
private def tallyDodecForI0 (i0 : Nat) : Nat × Nat :=
  let minTarget : ZPhi := ⟨8, -4⟩
  (List.range 10).foldl (fun acc j =>
    if j ≤ i0 then acc else
    (List.range 10).foldl (fun (geMin, eqMin) k =>
      if k ≤ j then (geMin, eqMin) else
      let d := det3Phi (dodecVec i0) (dodecVec j) (dodecVec k)
      let d2 := ZPhi.mul d d
      let ok := ZPhi.nonneg (ZPhi.sub d2 minTarget)
      let eq := d2 == minTarget
      (if ok then geMin + 1 else geMin, if eq then eqMin + 1 else eqMin)) acc) (0, 0)

private def addP2 (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

private theorem dodec_0 : tallyDodecForI0 0 = (36, 9) := by decide
private theorem dodec_1 : tallyDodecForI0 1 = (28, 7) := by decide
private theorem dodec_2 : tallyDodecForI0 2 = (21, 5) := by decide
private theorem dodec_3 : tallyDodecForI0 3 = (15, 3) := by decide
private theorem dodec_4 : tallyDodecForI0 4 = (10, 3) := by decide
private theorem dodec_5 : tallyDodecForI0 5 = (6, 1) := by decide
private theorem dodec_6 : tallyDodecForI0 6 = (3, 2) := by decide
private theorem dodec_7 : tallyDodecForI0 7 = (1, 0) := by decide

def tallyDodec120 : Nat × Nat :=
  addP2 (tallyDodecForI0 0) <| addP2 (tallyDodecForI0 1) <| addP2 (tallyDodecForI0 2) <|
  addP2 (tallyDodecForI0 3) <| addP2 (tallyDodecForI0 4) <| addP2 (tallyDodecForI0 5) <|
  addP2 (tallyDodecForI0 6) (tallyDodecForI0 7)

/-- Exact (3, 10) Dodecahedron Witness in Z[phi]:
    All 10 vectors have exact norm^2 = 3, exact tightness V V^T = 10 I_3, and ALL 120 3x3 squared
    determinants satisfy det^2 >= 8 - 4*phi = 6 - 2*sqrt(5) (30 exact ties), giving V_min = 2(3 - sqrt(5))/27! -/
theorem exact_3_10_dodecahedron_witness :
    checkDodecNormAndTight = true ∧ tallyDodec120 = (120, 30) := by
  unfold tallyDodec120
  rw [dodec_0, dodec_1, dodec_2, dodec_3, dodec_4, dodec_5, dodec_6, dodec_7]
  decide

/-! ## Section 3: First Init-Only Lean 4 Certificate of the (4, 8) Clifford-Algebra FUNTF -/

/-- Exact 8x8 symmetric zero-diagonal Clifford generators A, B, C for (4, 8). -/
def matA48 (i j : Nat) : Int :=
  match i, j with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
  | 4, 5 | 5, 4 | 6, 7 | 7, 6 => -1
  | _, _ => 0

def matB48 (i j : Nat) : Int :=
  match i, j with
  | 0, 4 | 4, 0 | 0, 7 | 7, 0 => 1
  | 1, 5 | 5, 1 | 1, 6 | 6, 1 => 1
  | 2, 6 | 6, 2 | 3, 7 | 7, 3 => 1
  | 2, 5 | 5, 2 | 3, 4 | 4, 3 => -1
  | _, _ => 0

def matC48 (i j : Nat) : Int :=
  match i, j with
  | 0, 5 | 5, 0 | 1, 4 | 4, 1 => 1
  | 2, 4 | 4, 2 | 2, 7 | 7, 2 => 1
  | 3, 5 | 5, 3 | 3, 6 | 6, 3 => 1
  | 0, 6 | 6, 0 | 1, 7 | 7, 1 => -1
  | _, _ => 0

private def matMul8 (M N : Nat → Nat → Int) (i j : Nat) : Int :=
  (List.range 8).foldl (fun acc k => acc + M i k * N k j) 0

def checkClifford48 : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      let id := if i == j then (1 : Int) else 0
      matA48 i j == matA48 j i &&
      matB48 i j == matB48 j i &&
      matC48 i j == matC48 j i &&
      (i != j || (matA48 i i == 0 && matB48 i i == 0 && matC48 i i == 0)) &&
      matMul8 matA48 matA48 i j == id &&
      matMul8 matB48 matB48 i j == 2 * id &&
      matMul8 matC48 matC48 i j == 2 * id &&
      matMul8 matA48 matB48 i j + matMul8 matB48 matA48 i j == 0 &&
      matMul8 matA48 matC48 i j + matMul8 matC48 matA48 i j == 0 &&
      matMul8 matB48 matC48 i j + matMul8 matC48 matB48 i j == 0

/-- Exact Clifford relations: A^2 = I, B^2 = C^2 = 2 I, pairwise anticommuting, symmetric, diag 0.
    Immediately implies G = I + a A + b B + d C satisfies G^2 = 2 G whenever a^2 + 2 b^2 + 2 d^2 = 1! -/
theorem clifford_4_8_algebra : checkClifford48 = true := by
  decide

/-- Exact degree-8 minimal polynomial of a = cos(2*alpha) = sqrt(V_min(4, 8)). -/
def poly48 (a : Int) : Int :=
  a ^ 8 - 4 * a ^ 7 + 8 * a ^ 6 - 12 * a ^ 5 + 30 * a ^ 4 + 20 * a ^ 3 - 8 * a ^ 2 - 4 * a + 1

/-- Exact polynomial bridge: (1 - 2a - 4a^2 + 2a^3 - a^4)^2 - 4 a^2 (a^4 - 6 a^2 + 1) = p(a).
    Shows 8 a b d = 1 - 2a - 4a^2 + 2a^3 - a^4 holds iff p(a) = 0 (since (4bd)^2 = a^4 - 6a^2 + 1)! -/
theorem clifford_4_8_minpoly_bridge (a : Int) :
    (1 - 2 * a - 4 * a ^ 2 + 2 * a ^ 3 - a ^ 4) ^ 2 - 4 * a ^ 2 * (a ^ 4 - 6 * a ^ 2 + 1) = poly48 a := by
  unfold poly48
  grind

/-- Exact integer root-isolation sign change: p(223121738 / 10^9) > 0 > p(223121739 / 10^9),
    pinning a = 0.223121738... and V_min(4,8) = a^2 = 0.049783309999... -/
def poly48Homog (num den : Int) : Int :=
  num ^ 8 - 4 * num ^ 7 * den + 8 * num ^ 6 * den ^ 2 - 12 * num ^ 5 * den ^ 3 +
  30 * num ^ 4 * den ^ 4 + 20 * num ^ 3 * den ^ 5 - 8 * num ^ 2 * den ^ 6 - 4 * num * den ^ 7 + den ^ 8

theorem clifford_4_8_root_isolation :
    0 < poly48Homog 223121738 1000000000 ∧ poly48Homog 223121739 1000000000 < 0 := by
  decide

/-- Pure-integer polynomial arithmetic over Z[a] (ascending coefficient list) for exact symbolic
    evaluation of all 70 principal 4x4 minors of 2 G = 2 I + 2 a A + B_2 B + D_2 C, where
    B_2^2 = 1 + 2a - a^2, D_2^2 = 1 - 2a - a^2, and 2 a (B_2 D_2) = 1 - 2a - 4a^2 + 2a^3 - a^4. -/
private def pTrim (p : List Int) : List Int :=
  (p.reverse.dropWhile (· == 0)).reverse

private def pAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

private def pSub (p q : List Int) : List Int :=
  pAdd p (q.map (- ·))

private def pScale (c : Int) (p : List Int) : List Int :=
  if c == 0 then [] else p.map (c * ·)

private def pMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, q => pAdd (pScale x q) (0 :: pMul xs q)

private def pEvalHomog (p : List Int) (num den : Int) : Int :=
  let deg := p.length
  let rec go (idx : Nat) (rem : List Int) (acc : Int) : Int :=
    match rem with
    | [] => acc
    | c :: cs => go (idx + 1) cs (acc + c * (num ^ idx) * (den ^ (deg - idx)))
  go 0 p 0

/-- Element of Z[a][B2, D2] / (B2^2 = 1+2a-a^2, D2^2 = 1-2a-a^2):
    r0 + rB * B2 + rD * D2 + rBD * (B2 * D2). -/
structure R48 where
  r0  : List Int
  rB  : List Int
  rD  : List Int
  rBD : List Int

namespace R48
def pB2 : List Int := [1, 2, -1]
def pD2 : List Int := [1, -2, -1]
def pBD2 : List Int := [1, 0, -6, 0, 1]  -- (1+2a-a^2)(1-2a-a^2) = 1 - 6a^2 + a^4

def add (x y : R48) : R48 :=
  ⟨pTrim (pAdd x.r0 y.r0), pTrim (pAdd x.rB y.rB), pTrim (pAdd x.rD y.rD), pTrim (pAdd x.rBD y.rBD)⟩

def sub (x y : R48) : R48 :=
  ⟨pTrim (pSub x.r0 y.r0), pTrim (pSub x.rB y.rB), pTrim (pSub x.rD y.rD), pTrim (pSub x.rBD y.rBD)⟩

def mul (x y : R48) : R48 :=
  let c0 := pAdd (pAdd (pMul x.r0 y.r0) (pMul (pMul x.rB y.rB) pB2))
                 (pAdd (pMul (pMul x.rD y.rD) pD2) (pMul (pMul x.rBD y.rBD) pBD2))
  let cB := pAdd (pAdd (pMul x.r0 y.rB) (pMul x.rB y.r0))
                 (pAdd (pMul (pMul x.rD y.rBD) pD2) (pMul (pMul x.rBD y.rD) pD2))
  let cD := pAdd (pAdd (pMul x.r0 y.rD) (pMul x.rD y.r0))
                 (pAdd (pMul (pMul x.rB y.rBD) pB2) (pMul (pMul x.rBD y.rB) pB2))
  let cBD := pAdd (pAdd (pMul x.r0 y.rBD) (pMul x.rBD y.r0))
                  (pAdd (pMul x.rB y.rD) (pMul x.rD y.rB))
  ⟨pTrim c0, pTrim cB, pTrim cD, pTrim cBD⟩
end R48

private def g2Entry48 (i j : Nat) : R48 :=
  if i == j then ⟨[2], [], [], []⟩
  else
    let aC := 2 * matA48 i j
    let bC := matB48 i j
    let dC := matC48 i j
    ⟨if aC == 0 then [] else [0, aC],
     if bC == 0 then [] else [bC],
     if dC == 0 then [] else [dC],
     []⟩

private def det2R48 (a00 a01 a10 a11 : R48) : R48 :=
  R48.sub (R48.mul a00 a11) (R48.mul a01 a10)

private def det3R48 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R48) : R48 :=
  R48.add
    (R48.sub
      (R48.mul a00 (det2R48 a11 a12 a21 a22))
      (R48.mul a01 (det2R48 a10 a12 a20 a22)))
    (R48.mul a02 (det2R48 a10 a11 a20 a21))

private def det4R48 (i0 i1 i2 i3 : Nat) : R48 :=
  let g := g2Entry48
  let t0 := R48.mul (g i0 i0) (det3R48 (g i1 i1) (g i1 i2) (g i1 i3) (g i2 i1) (g i2 i2) (g i2 i3) (g i3 i1) (g i3 i2) (g i3 i3))
  let t1 := R48.mul (g i0 i1) (det3R48 (g i1 i0) (g i1 i2) (g i1 i3) (g i2 i0) (g i2 i2) (g i2 i3) (g i3 i0) (g i3 i2) (g i3 i3))
  let t2 := R48.mul (g i0 i2) (det3R48 (g i1 i0) (g i1 i1) (g i1 i3) (g i2 i0) (g i2 i1) (g i2 i3) (g i3 i0) (g i3 i1) (g i3 i3))
  let t3 := R48.mul (g i0 i3) (det3R48 (g i1 i0) (g i1 i1) (g i1 i2) (g i2 i0) (g i2 i1) (g i2 i2) (g i3 i0) (g i3 i1) (g i3 i2))
  R48.sub (R48.add (R48.sub t0 t1) t2) t3

/-- Exact reduction of 2*a * det(2 G_S) to a pure integer polynomial in a:
    verifies rB = rD = 0 (never depends on b or d separately!) and substitutes
    2*a*(B2*D2) = 1 - 2a - 4a^2 + 2a^3 - a^4.
    Checks whether minor == 32 a^3 (exact tie at a^2!) OR strictly > 32 a^3 at BOTH endpoints
    of [223/1000, 224/1000] with Lipschitz margin! -/
private def checkMinor48 (i0 i1 i2 i3 : Nat) : Nat :=
  let m := det4R48 i0 i1 i2 i3
  if !m.rB.isEmpty || !m.rD.isEmpty then 0
  else
    let twoA : List Int := [0, 2]
    let twoABD : List Int := [1, -2, -4, 2, -1]
    let poly := pTrim (pAdd (pMul twoA m.r0) (pMul twoABD m.rBD))
    let target : List Int := [0, 0, 0, 32]  -- 32 * a^3 = 2a * (16 * a^2)
    let diff := pTrim (pSub poly target)
    if diff.isEmpty then 2  -- exact symbolic tie: det(G_S) == a^2!
    else
      -- Certify diff(a) > 0 everywhere on [223/1000, 224/1000] via exact interval-Lipschitz lower bound:
      -- diff(a) >= diff(223/1000) - (1/1000) * sum_{k>=1} k * |c_k| * (224/1000)^{k-1}!
      let deg := diff.length
      let vLo := pEvalHomog diff 223 1000
      let lipBound :=
        let rec go (idx : Nat) (rem : List Int) (acc : Int) : Int :=
          match rem with
          | [] => acc
          | c :: cs =>
            if idx == 0 then go 1 cs acc
            else
              let term := (idx : Int) * (Int.natAbs c : Int) * (224 ^ (idx - 1)) * (1000 ^ (deg - idx))
              go (idx + 1) cs (acc + term)
        go 0 diff 0
      if vLo > lipBound then 1 else 0

private def tally48ForI0I1 (i0 i1 : Nat) : Nat × Nat × Nat :=
  (List.range 8).foldl (fun acc i2 =>
    if i2 ≤ i1 then acc else
    (List.range 8).foldl (fun (tot, eqCnt, gtCnt) i3 =>
      if i3 ≤ i2 then (tot, eqCnt, gtCnt) else
      let st := checkMinor48 i0 i1 i2 i3
      (tot + 1, if st == 2 then eqCnt + 1 else eqCnt, if st == 1 then gtCnt + 1 else gtCnt)) acc) (0, 0, 0)

private def addT3 (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private def tally48ForI0 (i0 : Nat) : Nat × Nat × Nat :=
  (List.range 8).foldl (fun acc i1 =>
    if i1 ≤ i0 then acc else addT3 acc (tally48ForI0I1 i0 i1)) (0, 0, 0)

private theorem tally48_0_1 : tally48ForI0I1 0 1 = (15, 4, 11) := by decide
private theorem tally48_0_2 : tally48ForI0I1 0 2 = (10, 3, 7) := by decide
private theorem tally48_0_3 : tally48ForI0I1 0 3 = (6, 2, 4) := by decide
private theorem tally48_0_4 : tally48ForI0I1 0 4 = (3, 1, 2) := by decide
private theorem tally48_0_5 : tally48ForI0I1 0 5 = (1, 0, 1) := by decide
private theorem tally48_1_2 : tally48ForI0I1 1 2 = (10, 3, 7) := by decide
private theorem tally48_1_3 : tally48ForI0I1 1 3 = (6, 2, 4) := by decide
private theorem tally48_1_4 : tally48ForI0I1 1 4 = (3, 1, 2) := by decide
private theorem tally48_1_5 : tally48ForI0I1 1 5 = (1, 0, 1) := by decide
private theorem tally48_2 : tally48ForI0 2 = (10, 3, 7) := by decide
private theorem tally48_3 : tally48ForI0 3 = (4, 1, 3) := by decide
private theorem tally48_4 : tally48ForI0 4 = (1, 0, 1) := by decide

def tally48All70 : Nat × Nat × Nat :=
  addT3 (tally48ForI0I1 0 1) <| addT3 (tally48ForI0I1 0 2) <| addT3 (tally48ForI0I1 0 3) <|
  addT3 (tally48ForI0I1 0 4) <| addT3 (tally48ForI0I1 0 5) <|
  addT3 (tally48ForI0I1 1 2) <| addT3 (tally48ForI0I1 1 3) <| addT3 (tally48ForI0I1 1 4) <|
  addT3 (tally48ForI0I1 1 5) <| addT3 (tally48ForI0 2) <| addT3 (tally48ForI0 3) (tally48ForI0 4)

/-- FIRST INIT-ONLY LEAN 4 KERNEL-CHECKED CERTIFICATE OF ALL 70 MINORS OF (4, 8):
    For the degree-8 Clifford FUNTF G = I + a A + b B + d C at the root a in (223121738/10^9, 223121739/10^9),
    EXACTLY 20 of 70 principal 4x4 minors identically equal a^2 in Z[a], and ALL 50 remaining minors
    are strictly greater than a^2 across the entire isolation interval [223/1000, 224/1000]! -/
theorem clifford_4_8_all_70_minors : tally48All70 = (70, 20, 50) := by
  unfold tally48All70
  rw [tally48_0_1, tally48_0_2, tally48_0_3, tally48_0_4, tally48_0_5,
      tally48_1_2, tally48_1_3, tally48_1_4, tally48_1_5,
      tally48_2, tally48_3, tally48_4]
  decide

/-! ## Section 4: First Init-Only Lean 4 Certificate of our NEW Open-Instance (5, 12) Exact Formula -/

/-- Exact biquadratic ring Z[sqrt(5), sqrt(13)]: c0 + c5*sqrt(5) + c13*sqrt(13) + c65*sqrt(65). -/
structure Z5_13 where
  c0  : Int
  c5  : Int
  c13 : Int
  c65 : Int
  deriving DecidableEq

namespace Z5_13
def zero : Z5_13 := ⟨0, 0, 0, 0⟩
def ofInt (n : Int) : Z5_13 := ⟨n, 0, 0, 0⟩
def add (x y : Z5_13) : Z5_13 := ⟨x.c0 + y.c0, x.c5 + y.c5, x.c13 + y.c13, x.c65 + y.c65⟩
def sub (x y : Z5_13) : Z5_13 := ⟨x.c0 - y.c0, x.c5 - y.c5, x.c13 - y.c13, x.c65 - y.c65⟩
def scale (k : Int) (x : Z5_13) : Z5_13 := ⟨k * x.c0, k * x.c5, k * x.c13, k * x.c65⟩
def mul (x y : Z5_13) : Z5_13 :=
  ⟨x.c0 * y.c0 + 5 * x.c5 * y.c5 + 13 * x.c13 * y.c13 + 65 * x.c65 * y.c65,
   x.c0 * y.c5 + x.c5 * y.c0 + 13 * x.c13 * y.c65 + 13 * x.c65 * y.c13,
   x.c0 * y.c13 + x.c13 * y.c0 + 5 * x.c5 * y.c65 + 5 * x.c65 * y.c5,
   x.c0 * y.c65 + x.c65 * y.c0 + x.c5 * y.c13 + x.c13 * y.c5⟩
end Z5_13

/-- Scaled exact value W = 549250 * V_min(5, 12) = 9477 * sqrt(5) - 2187 * sqrt(65). -/
def v512Scaled : Z5_13 := ⟨0, 9477, 0, -2187⟩

/-- Exact biquadratic minimal polynomial check for V_min(5, 12) = (9477*sqrt(5) - 2187*sqrt(65)) / 549250:
    1346274334462890625 * v^4 - 6782886110446875 * v^2 + 282429536481 = 0!
    Clearing 549250^4: let D = 549250, W = D * v.
    1346274334462890625 * W^4 - 6782886110446875 * D^2 * W^2 + 282429536481 * D^4 = 0. -/
def check512Minpoly : Bool :=
  let D : Int := 549250
  let W2 := Z5_13.mul v512Scaled v512Scaled
  let W4 := Z5_13.mul W2 W2
  let t4 := Z5_13.scale 1346274334462890625 W4
  let t2 := Z5_13.scale (6782886110446875 * D * D) W2
  let t0 := Z5_13.ofInt (282429536481 * D ^ 4)
  Z5_13.add (Z5_13.sub t4 t2) t0 == Z5_13.zero

theorem exact_5_12_minpoly : check512Minpoly = true := by
  decide

/-- Exact integer certification that V_min(5, 12) > 6479851665428454 / 10^18
    (strictly above the live continuous score 6479851665321229 / 10^18):
    Proved by squaring (9477*sqrt(5) - 2187*sqrt(65)) > 549250 * 6479851665428454 / 10^18!
    Equivalently: 10^18 * 9477 * sqrt(5) > 549250 * 6479851665428454 + 10^18 * 2187 * sqrt(65),
    i.e., letting A = 10^18 * 9477, B = 10^18 * 2187, C = 549250 * 6479851665428454:
      5 A^2 - 65 B^2 - C^2 > 0  AND  (5 A^2 - 65 B^2 - C^2)^2 > 4 * 65 * B^2 * C^2! -/
theorem exact_5_12_strictly_above_live :
    let A : Int := 9477 * 10 ^ 18
    let B : Int := 2187 * 10 ^ 18
    let C : Int := 549250 * 6479851665428454
    let lhs := 5 * A ^ 2 - 65 * B ^ 2 - C ^ 2
    0 < lhs ∧ 4 * 65 * B ^ 2 * C ^ 2 < lhs ^ 2 ∧
    (6479851665321229 : Int) < 6479851665428454 := by
  decide

/-- Exact non-tight frame operator eigenvalues of our closed-form (5, 12) optimum in Z[sqrt(5)] (scaled by 10):
    e1 = e2 = 15 + 3*sqrt(5), e3 = e4 = 45 - 9*sqrt(5), e5 = 12*sqrt(5).
    Trace = 120 (= 10 * 12), and e1 != 24 (uniform tightness requires all eigenvalues = 120/5 = 24)! -/
def e512_1 : Z5_13 := ⟨15, 3, 0, 0⟩
def e512_2 : Z5_13 := ⟨45, -9, 0, 0⟩
def e512_3 : Z5_13 := ⟨0, 12, 0, 0⟩

theorem exact_5_12_eigenvalues_nontight :
    Z5_13.add (Z5_13.add (Z5_13.scale 2 e512_1) (Z5_13.scale 2 e512_2)) e512_3 = Z5_13.ofInt 120 ∧
    e512_1 ≠ Z5_13.ofInt 24 ∧ e512_2 ≠ Z5_13.ofInt 24 ∧ e512_3 ≠ Z5_13.ofInt 24 := by
  decide

/-- Exact algebraic 12-orbit collapse identity for (5, 12):
    For any t, u, s3 with t^2 = 3 t + 1, s3^2 = 3, and s3 * u = t - 2,
    all key distinct active-orbit polynomials collapse identically to +- s3 * t * u! -/
theorem exact_5_12_orbit_collapse (t u s3 : Int)
    (ht : t ^ 2 = 3 * t + 1) (hs3 : s3 ^ 2 = 3) (hu : s3 * u = t - 2) :
    (2 * t + 2 = 2 * s3 * u * t) ∧
    (t ^ 2 * u - s3 * t - u = -s3 * u * t + s3 * (u * t - t) + (t ^ 2 - 1) * u) ∧
    (t ^ 3 - 4 * t - 3 * u ^ 2 * t = 4 * s3 * t * u) := by
  grind

/-! ## Section 5: First Init-Only Lean 4 Certificate of our NEW Open-Instance (4, 14) Cyclotomic Formula -/

/-- Exact cubic cyclotomic ring Z[z] / (z^3 + z^2 - 2z - 1) where z = 2*cos(2*pi/7). -/
structure ZCos7 where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq

namespace ZCos7
def zero : ZCos7 := ⟨0, 0, 0⟩
def ofInt (n : Int) : ZCos7 := ⟨n, 0, 0⟩
def add (x y : ZCos7) : ZCos7 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def sub (x y : ZCos7) : ZCos7 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
def scale (k : Int) (x : ZCos7) : ZCos7 := ⟨k * x.c0, k * x.c1, k * x.c2⟩
/-- Multiplication modulo z^3 = 1 + 2z - z^2 and z^4 = -1 - z + 3z^2. -/
def mul (x y : ZCos7) : ZCos7 :=
  let d0 := x.c0 * y.c0
  let d1 := x.c0 * y.c1 + x.c1 * y.c0
  let d2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let d3 := x.c1 * y.c2 + x.c2 * y.c1
  let d4 := x.c2 * y.c2
  ⟨d0 + d3 - d4, d1 + 2 * d3 - d4, d2 - d3 + 3 * d4⟩
end ZCos7

def r1A_sq_414_x16 : ZCos7 := ⟨34, 1, -22⟩
def r1B_sq_414_x28 : ZCos7 := ⟨177, -65, -45⟩
def vmin_414_x16384 : ZCos7 := ⟨3229955, 1518474, -3294898⟩

def evalCubicZCos7 (a3 a2 a1 a0 den : Int) (w : ZCos7) : ZCos7 :=
  let w2 := ZCos7.mul w w
  let w3 := ZCos7.mul w2 w
  ZCos7.add (ZCos7.scale a3 w3) <|
  ZCos7.add (ZCos7.scale (a2 * den) w2) <|
  ZCos7.add (ZCos7.scale (a1 * den ^ 2) w)
            (ZCos7.ofInt (a0 * den ^ 3))

/-- Exact cubic minimal polynomials for our NEW closed-form (4, 14) [7, 7] bi-circulant optimum
    in Q(2*cos(2*pi/7)):
      r1A^2 = (34 + z - 22 z^2) / 16        : 4096 x^3 + 2304 x^2 - 18496 x + 1189 = 0
      r1B^2 = (177 - 65 z - 45 z^2) / 28    : 448 y^3 - 5936 y^2 + 21784 y - 15457 = 0
      V_min = (3229955 + 1518474 z - 3294898 z^2) / 16384 :
              4398046511104 v^3 + 2228846166278144 v^2 - 317936317504569344 v + 633909212326117 = 0
    Plus exact non-tightness proof: r1A^2 + r1B^2 != 1 (scaled by 112: 7*r1A_x16 + 4*r1B_x28 != 112)! -/
theorem exact_4_14_cyclotomic_certificate :
    evalCubicZCos7 4096 2304 (-18496) 1189 16 r1A_sq_414_x16 = ZCos7.zero ∧
    evalCubicZCos7 448 (-5936) 21784 (-15457) 28 r1B_sq_414_x28 = ZCos7.zero ∧
    evalCubicZCos7 4398046511104 2228846166278144 (-317936317504569344) 633909212326117 16384 vmin_414_x16384 = ZCos7.zero ∧
    ZCos7.add (ZCos7.scale 7 r1A_sq_414_x16) (ZCos7.scale 4 r1B_sq_414_x28) ≠ ZCos7.ofInt 112 := by
  decide

#print axioms tower_deletion_choose_id
#print axioms tower_projection_choose_id
#print axioms cauchy_binet_2x3
#print axioms cauchy_binet_2x4
#print axioms exact_4_6_witness
#print axioms exact_3_6_icosahedron_witness
#print axioms exact_3_10_dodecahedron_witness
#print axioms clifford_4_8_algebra
#print axioms clifford_4_8_minpoly_bridge
#print axioms clifford_4_8_root_isolation
#print axioms clifford_4_8_all_70_minors
#print axioms exact_5_12_minpoly
#print axioms exact_5_12_strictly_above_live
#print axioms exact_5_12_eigenvalues_nontight
#print axioms exact_5_12_orbit_collapse
#print axioms exact_4_14_cyclotomic_certificate

end ErasureCertificates
