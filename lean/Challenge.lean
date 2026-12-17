import ErasureFramesUmbrella

/-!
# The Theorems of Erasure-Frames-Frontier (`P65`), Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.36.0, `0` Mathlib, `0 Classical.choice`, `0 sorryAx`):
- Each definitional `example` shows by `rfl` how every core definition and constructive predicate
  used by the main theorems unfolds into primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `List`).
- Each theorem `example` restates all 29 headline paper theorems across `ErasureFrames` (13
  theorems: Plücker 3-term syzygies, equivolumetric impossibility & sharp `8m` quad sum,
  5-variable AM-GM & Golden-Ratio 5-cycle Plücker theorem, and Petersen `(5,10)` ETF catastrophe)
  and `ErasureCertificates` (16 theorems: Grassmannian Monotonicity Tower binomial & Cauchy-Binet
  identities, `(4,6)`/`(3,6)`/`(3,10)` exact algebraic witnesses, full 70-minor `(4,8)` Clifford
  FUNTF certificate, exact `(5,12)` biquadratic formula, and exact `(4,14)` cyclotomic formula)
  with their full un-abbreviated types.
- The 9 frozen zero-axiom theorems in `ErasureFrames.lean` and `ErasureCertificates.lean` are
  audited directly; the 20 remaining theorems (14 `grind` theorems and 6 `BEq Int` computational
  certificates) are audited via their strictly constructive counterparts in
  `ErasureFramesUmbrella.lean` (`ErasureFrames.Constructive.*` and
  `ErasureCertificates.Constructive.*`), keeping the frozen source modules untouched.
- Every `#guard_msgs` block pins the exact live axiom footprint of its audited theorem strictly
  within constructive core axioms (`⊆ {propext, Quot.sound}`; `15/29` strictly zero-axiom,
  `14/29` `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`,
  `0 Lean.trustCompiler`, `0` custom axioms).
-/

open ErasureFrames
open ErasureCertificates

namespace ErasureFrames.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example (a b : Vec2) :
    det2 a b = a.x * b.y - a.y * b.x := rfl

example (a b c : Vec3) :
    det3 a b c =
      a.x * (b.y * c.z - b.z * c.y) -
      a.y * (b.x * c.z - b.z * c.x) +
      a.z * (b.x * c.y - b.y * c.x) := rfl

example (i j : Nat) :
    petersenGramEntry i j =
      if i == j then 3
      else
        let pi := petersenVert i
        let pj := petersenVert j
        if pi.1 != pj.1 && pi.1 != pj.2 && pi.2 != pj.1 && pi.2 != pj.2 then -1 else 1 := rfl

example :
    ErasureFrames.Constructive.checkPetersenTightC =
      (List.range 10).all (fun i =>
        (List.range 10).all fun j =>
          let dot := (List.range 10).foldl (fun acc k => acc + petersenGramEntry i k * petersenGramEntry k j) 0
          decide (dot = 6 * petersenGramEntry i j)) := rfl

example :
    petersenTrace = (List.range 10).foldl (fun acc i => acc + petersenGramEntry i i) 0 := rfl

example (i0 i1 i2 i3 i4 : Nat) :
    petersenSubDet5 i0 i1 i2 i3 i4 =
      let g := petersenGramEntry
      detSym5Diag3 (g i0 i1) (g i0 i2) (g i0 i3) (g i0 i4)
        (g i1 i2) (g i1 i3) (g i1 i4) (g i2 i3) (g i2 i4) (g i3 i4) := rfl

example (i0 i1 i2 i3 i4 : Nat) :
    petersenSubDet5Fast i0 i1 i2 i3 i4 =
      let g := petersenGramEntry
      detSym5SchurScaled (g i0 i1) (g i0 i2) (g i0 i3) (g i0 i4)
        (g i1 i2) (g i1 i3) (g i1 i4) (g i2 i3) (g i2 i4) (g i3 i4) := rfl

example : choose 0 0 = 1 := rfl

example (n : Nat) : choose (n + 1) 0 = 1 := rfl

example (k : Nat) : choose 0 (k + 1) = 0 := rfl

example (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

example (x y : ZSqrt3) :
    ZSqrt3.mul x y = ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl

example :
    check46Tight =
      (List.range 6).all (fun i =>
        (List.range 6).all fun j =>
          let dot := (List.range 6).foldl (fun acc k => ZSqrt3.add acc (ZSqrt3.mul (gram46 i k) (gram46 k j))) ZSqrt3.zero
          dot == ZSqrt3.mul (ZSqrt3.ofInt 6) (gram46 i j)) := rfl

example (x y : ZPhi) :
    ZPhi.mul x y = ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩ := rfl

example (x : ZPhi) :
    ErasureCertificates.Constructive.zPhiNonnegC x =
      let u := 2 * x.a + x.b
      let v := x.b
      if decide (u ≥ 0) && decide (v ≥ 0) then true
      else if decide (u ≤ 0) && decide (v ≤ 0) then decide (u = 0) && decide (v = 0)
      else if decide (u ≥ 0) then decide (u * u ≥ 5 * v * v)
      else decide (5 * v * v ≥ u * u) := rfl

example :
    checkIcoNormAndTight =
      let normSq (v : ZPhi × ZPhi × ZPhi) :=
        ZPhi.add (ZPhi.add (ZPhi.mul v.1 v.1) (ZPhi.mul v.2.1 v.2.1)) (ZPhi.mul v.2.2 v.2.2)
      let normsOk := (List.range 6).all fun i => normSq (icoVec i) == ⟨2, 1⟩
      let fEntry (r c : Nat) : ZPhi :=
        let coord (v : ZPhi × ZPhi × ZPhi) (k : Nat) := if k == 0 then v.1 else if k == 1 then v.2.1 else v.2.2
        (List.range 6).foldl (fun acc i => ZPhi.add acc (ZPhi.mul (coord (icoVec i) r) (coord (icoVec i) c))) ZPhi.zero
      let tightOk := (List.range 3).all fun r => (List.range 3).all fun c =>
        fEntry r c == (if r == c then ⟨4, 2⟩ else ZPhi.zero)
      normsOk && tightOk := rfl

example :
    checkDodecNormAndTight =
      let normSq (v : ZPhi × ZPhi × ZPhi) :=
        ZPhi.add (ZPhi.add (ZPhi.mul v.1 v.1) (ZPhi.mul v.2.1 v.2.1)) (ZPhi.mul v.2.2 v.2.2)
      let normsOk := (List.range 10).all fun i => normSq (dodecVec i) == ⟨3, 0⟩
      let fEntry (r c : Nat) : ZPhi :=
        let coord (v : ZPhi × ZPhi × ZPhi) (k : Nat) := if k == 0 then v.1 else if k == 1 then v.2.1 else v.2.2
        (List.range 10).foldl (fun acc i => ZPhi.add acc (ZPhi.mul (coord (dodecVec i) r) (coord (dodecVec i) c))) ZPhi.zero
      let tightOk := (List.range 3).all fun r => (List.range 3).all fun c =>
        fEntry r c == (if r == c then ⟨10, 0⟩ else ZPhi.zero)
      normsOk && tightOk := rfl

example (a : Int) :
    poly48 a =
      a ^ 8 - 4 * a ^ 7 + 8 * a ^ 6 - 12 * a ^ 5 + 30 * a ^ 4 + 20 * a ^ 3 - 8 * a ^ 2 - 4 * a + 1 := rfl

example (num den : Int) :
    poly48Homog num den =
      num ^ 8 - 4 * num ^ 7 * den + 8 * num ^ 6 * den ^ 2 - 12 * num ^ 5 * den ^ 3 +
      30 * num ^ 4 * den ^ 4 + 20 * num ^ 3 * den ^ 5 - 8 * num ^ 2 * den ^ 6 - 4 * num * den ^ 7 + den ^ 8 := rfl

example (x y : Z5_13) :
    Z5_13.mul x y =
      ⟨x.c0 * y.c0 + 5 * x.c5 * y.c5 + 13 * x.c13 * y.c13 + 65 * x.c65 * y.c65,
       x.c0 * y.c5 + x.c5 * y.c0 + 13 * x.c13 * y.c65 + 13 * x.c65 * y.c13,
       x.c0 * y.c13 + x.c13 * y.c0 + 5 * x.c5 * y.c65 + 5 * x.c65 * y.c5,
       x.c0 * y.c65 + x.c65 * y.c0 + x.c5 * y.c13 + x.c13 * y.c5⟩ := rfl

example : v512Scaled = ⟨0, 9477, 0, -2187⟩ := rfl
example : e512_1 = ⟨15, 3, 0, 0⟩ := rfl
example : e512_2 = ⟨45, -9, 0, 0⟩ := rfl
example : e512_3 = ⟨0, 12, 0, 0⟩ := rfl

example :
    check512Minpoly =
      let D : Int := 549250
      let W2 := Z5_13.mul v512Scaled v512Scaled
      let W4 := Z5_13.mul W2 W2
      let t4 := Z5_13.scale 1346274334462890625 W4
      let t2 := Z5_13.scale (6782886110446875 * D * D) W2
      let t0 := Z5_13.ofInt (282429536481 * D ^ 4)
      Z5_13.add (Z5_13.sub t4 t2) t0 == Z5_13.zero := rfl

example (x y : ZCos7) :
    ZCos7.mul x y =
      let d0 := x.c0 * y.c0
      let d1 := x.c0 * y.c1 + x.c1 * y.c0
      let d2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
      let d3 := x.c1 * y.c2 + x.c2 * y.c1
      let d4 := x.c2 * y.c2
      ⟨d0 + d3 - d4, d1 + 2 * d3 - d4, d2 - d3 + 3 * d4⟩ := rfl

example : r1A_sq_414_x16 = ⟨34, 1, -22⟩ := rfl
example : r1B_sq_414_x28 = ⟨177, -65, -45⟩ := rfl
example : vmin_414_x16384 = ⟨3229955, 1518474, -3294898⟩ := rfl

example (a3 a2 a1 a0 den : Int) (w : ZCos7) :
    evalCubicZCos7 a3 a2 a1 a0 den w =
      let w2 := ZCos7.mul w w
      let w3 := ZCos7.mul w2 w
      ZCos7.add (ZCos7.scale a3 w3) <|
      ZCos7.add (ZCos7.scale (a2 * den) w2) <|
      ZCos7.add (ZCos7.scale (a1 * den ^ 2) w)
                (ZCos7.ofInt (a0 * den ^ 3)) := rfl

/-! ## Family 1 (`ErasureFrames`): Plücker Syzygies, Sharp `8m` Bound, Golden 5-Cycle & Petersen ETF Catastrophe (13 Theorems) -/

example (a b c d : Vec2) :
    det2 a b * det2 c d - det2 a c * det2 b d + det2 a d * det2 b c = 0 :=
  ErasureFrames.Constructive.plucker_2_4 a b c d

example (v0 v1 v2 v3 v4 : Vec3) :
    det3 v0 v1 v2 * det3 v0 v3 v4 -
    det3 v0 v1 v3 * det3 v0 v2 v4 +
    det3 v0 v1 v4 * det3 v0 v2 v3 = 0 :=
  ErasureFrames.Constructive.plucker_3_5 v0 v1 v2 v3 v4

example (p1 p2 p3 p4 p5 p6 m : Int)
    (hm : 0 ≤ m)
    (hsyz : p1 * p2 - p3 * p4 + p5 * p6 = 0)
    (h1 : m ≤ p1 * p1) (h2 : m ≤ p2 * p2)
    (h3 : m ≤ p3 * p3) (h4 : m ≤ p4 * p4)
    (h5 : m ≤ p5 * p5) (h6 : m ≤ p6 * p6) :
    2 * m ≤ p1 * p1 ∨ 2 * m ≤ p2 * p2 ∨ 2 * m ≤ p3 * p3 ∨
    2 * m ≤ p4 * p4 ∨ 2 * m ≤ p5 * p5 ∨ 2 * m ≤ p6 * p6 :=
  ErasureFrames.Constructive.plucker_equivolumetric_impossibility p1 p2 p3 p4 p5 p6 m hm hsyz h1 h2 h3 h4 h5 h6

example (p1 p2 p3 p4 p5 p6 m : Int)
    (hm : 0 ≤ m)
    (hsyz : p1 * p2 - p3 * p4 + p5 * p6 = 0)
    (h1 : m ≤ p1 * p1) (h2 : m ≤ p2 * p2)
    (h3 : m ≤ p3 * p3) (h4 : m ≤ p4 * p4)
    (h5 : m ≤ p5 * p5) (h6 : m ≤ p6 * p6) :
    8 * m ≤ p1 * p1 + p2 * p2 + p3 * p3 + p4 * p4 + p5 * p5 + p6 * p6 :=
  ErasureFrames.Constructive.plucker_quad_sum_ge_8m p1 p2 p3 p4 p5 p6 m hm hsyz h1 h2 h3 h4 h5 h6

example :
    (70 : Int) * 70 - 98 * 100 + 70 * 70 = 0 ∧
    100 * (70 * 70 + 70 * 70 + 98 * 98 + 100 * 100 + 70 * 70 + 70 * 70) < 801 * 4900 :=
  ErasureFrames.plucker_8m_sharp_witness

example (x0 x1 x2 x3 x4 : Int)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    3125 * (x0 * x1 * x2 * x3 * x4) ≤ (x0 + x1 + x2 + x3 + x4) ^ 5 :=
  ErasureFrames.Constructive.am_gm_5 x0 x1 x2 x3 x4 h0 h1 h2 h3 h4

example (X Y Q s : Int)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hQ : 0 < Q) (hs : 0 < s)
    (hsum : X + Y = Q)
    (hX5 : s ^ 5 * Q ^ 4 ≤ X ^ 5)
    (hY10 : s ^ 5 * Q ^ 9 ≤ Y ^ 10) :
    0 ≤ Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10 ∧ 123 * s ^ 5 ≤ 2 * Q :=
  ErasureFrames.Constructive.golden_ratio_mahler_core X Y Q s hX hY hQ hs hsum hX5 hY10

example (b0 b1 b2 b3 b4 s : Int)
    (hs : 0 < s)
    (hb0 : 0 < b0) (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3 : 0 < b3) (hb4 : 0 < b4)
    (h01 : s * s + s * b3 ≤ b0 * b1)
    (h12 : s * s + s * b4 ≤ b1 * b2)
    (h23 : s * s + s * b0 ≤ b2 * b3)
    (h34 : s * s + s * b1 ≤ b3 * b4)
    (h40 : s * s + s * b2 ≤ b4 * b0) :
    0 ≤ (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) ^ 2 -
        15 * s ^ 2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) + 25 * s ^ 4 ∧
    15 * s ^ 2 ≤ 2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) :=
  ErasureFrames.Constructive.plucker_pentagon_5cycle_golden_bound b0 b1 b2 b3 b4 s hs hb0 hb1 hb2 hb3 hb4 h01 h12 h23 h34 h40

example :
    (55 : Int) * 55 + 55 * 89 ≤ 89 * 89 ∧
    100 * (5 * 89 ^ 2) < 1310 * 55 ^ 2 :=
  ErasureFrames.golden_5cycle_sharp_fibonacci_witness

example (s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 : Int)
    (h01 : s01 * s01 = 1) :
    detSym5SchurScaled s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 =
      1728 * detSym5Diag3 s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 :=
  ErasureFrames.Constructive.detSym5_schur_equiv s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 h01

example : ErasureFrames.Constructive.checkPetersenTightC = true ∧ petersenTrace = 30 :=
  ErasureFrames.Constructive.petersen_etf_is_tight

example : ErasureFrames.Constructive.tallyPetersen5C = (252, 90, 162) :=
  ErasureFrames.Constructive.petersen_etf_catastrophe

example : petersenSubDet5 0 2 6 8 9 = 0 :=
  ErasureFrames.petersen_etf_zero_witness

/-! ## Family 2 (`ErasureCertificates`): Tower Combinatorics, Exact Tight Witnesses, `(4,8)` Clifford 70-Minor Cert & Open Optima `(5,12)`/`(4,14)` (16 Theorems) -/

example (n d : Nat) (hd : d ≤ n) :
    (n - d) * choose n d = n * choose (n - 1) d :=
  ErasureCertificates.Constructive.tower_deletion_choose_id n d hd

example (n r d' : Nat) (h : r + d' ≤ n) :
    choose n r * choose (n - r) d' = choose (r + d') r * choose n (r + d') :=
  ErasureCertificates.Constructive.tower_projection_choose_id n r d' h

example (a0 a1 a2 b0 b1 b2 : Int) :
    (a0 * a0 + a1 * a1 + a2 * a2) * (b0 * b0 + b1 * b1 + b2 * b2) -
    (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 =
    (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 :=
  ErasureCertificates.Constructive.cauchy_binet_2x3 a0 a1 a2 b0 b1 b2

example (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) -
    (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
    (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
    (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 :=
  ErasureCertificates.Constructive.cauchy_binet_2x4 a0 a1 a2 a3 b0 b1 b2 b3

example : check46Tight = true ∧ ErasureCertificates.Constructive.tally46C = (15, 6) :=
  ErasureCertificates.Constructive.exact_4_6_witness

example : checkIcoNormAndTight = true ∧ tallyIco20 = (10, 10) :=
  ErasureCertificates.exact_3_6_icosahedron_witness

example : checkDodecNormAndTight = true ∧ ErasureCertificates.Constructive.tallyDodec120C = (120, 30) :=
  ErasureCertificates.Constructive.exact_3_10_dodecahedron_witness

example : ErasureCertificates.Constructive.checkClifford48C = true :=
  ErasureCertificates.Constructive.clifford_4_8_algebra

example (a : Int) :
    (1 - 2 * a - 4 * a ^ 2 + 2 * a ^ 3 - a ^ 4) ^ 2 - 4 * a ^ 2 * (a ^ 4 - 6 * a ^ 2 + 1) = poly48 a :=
  ErasureCertificates.Constructive.clifford_4_8_minpoly_bridge a

example :
    0 < poly48Homog 223121738 1000000000 ∧ poly48Homog 223121739 1000000000 < 0 :=
  ErasureCertificates.clifford_4_8_root_isolation

example : ErasureCertificates.Constructive.tally48All70C = (70, 20, 50) :=
  ErasureCertificates.Constructive.clifford_4_8_all_70_minors

example : check512Minpoly = true :=
  ErasureCertificates.exact_5_12_minpoly

example :
    let A : Int := 9477 * 10 ^ 18
    let B : Int := 2187 * 10 ^ 18
    let C : Int := 549250 * 6479851665428454
    let lhs := 5 * A ^ 2 - 65 * B ^ 2 - C ^ 2
    0 < lhs ∧ 4 * 65 * B ^ 2 * C ^ 2 < lhs ^ 2 ∧
    (6479851665321229 : Int) < 6479851665428454 :=
  ErasureCertificates.exact_5_12_strictly_above_live

example :
    Z5_13.add (Z5_13.add (Z5_13.scale 2 e512_1) (Z5_13.scale 2 e512_2)) e512_3 = Z5_13.ofInt 120 ∧
    e512_1 ≠ Z5_13.ofInt 24 ∧ e512_2 ≠ Z5_13.ofInt 24 ∧ e512_3 ≠ Z5_13.ofInt 24 :=
  ErasureCertificates.exact_5_12_eigenvalues_nontight

example (t u s3 : Int)
    (ht : t ^ 2 = 3 * t + 1) (hs3 : s3 ^ 2 = 3) (hu : s3 * u = t - 2) :
    (2 * t + 2 = 2 * s3 * u * t) ∧
    (t ^ 2 * u - s3 * t - u = -s3 * u * t + s3 * (u * t - t) + (t ^ 2 - 1) * u) ∧
    (t ^ 3 - 4 * t - 3 * u ^ 2 * t = 4 * s3 * t * u) :=
  ErasureCertificates.Constructive.exact_5_12_orbit_collapse t u s3 ht hs3 hu

example :
    evalCubicZCos7 4096 2304 (-18496) 1189 16 r1A_sq_414_x16 = ZCos7.zero ∧
    evalCubicZCos7 448 (-5936) 21784 (-15457) 28 r1B_sq_414_x28 = ZCos7.zero ∧
    evalCubicZCos7 4398046511104 2228846166278144 (-317936317504569344) 633909212326117 16384 vmin_414_x16384 = ZCos7.zero ∧
    ZCos7.add (ZCos7.scale 7 r1A_sq_414_x16) (ZCos7.scale 4 r1B_sq_414_x28) ≠ ZCos7.ofInt 112 :=
  ErasureCertificates.exact_4_14_cyclotomic_certificate

/-! ## Strict Constructive Axiom Pinning (`⊆ {propext, Quot.sound}`, `15/29` Zero-Axiom, `0 Classical.choice`, `0 sorryAx`) -/

/-- info: 'ErasureFrames.Constructive.plucker_2_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.plucker_2_4

/-- info: 'ErasureFrames.Constructive.plucker_3_5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.plucker_3_5

/-- info: 'ErasureFrames.Constructive.plucker_equivolumetric_impossibility' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.plucker_equivolumetric_impossibility

/-- info: 'ErasureFrames.Constructive.plucker_quad_sum_ge_8m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.plucker_quad_sum_ge_8m

/-- info: 'ErasureFrames.plucker_8m_sharp_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.plucker_8m_sharp_witness

/-- info: 'ErasureFrames.Constructive.am_gm_5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.am_gm_5

/-- info: 'ErasureFrames.Constructive.golden_ratio_mahler_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.golden_ratio_mahler_core

/-- info: 'ErasureFrames.Constructive.plucker_pentagon_5cycle_golden_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.plucker_pentagon_5cycle_golden_bound

/-- info: 'ErasureFrames.golden_5cycle_sharp_fibonacci_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.golden_5cycle_sharp_fibonacci_witness

/-- info: 'ErasureFrames.Constructive.detSym5_schur_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.detSym5_schur_equiv

/-- info: 'ErasureFrames.Constructive.petersen_etf_is_tight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.petersen_etf_is_tight

/-- info: 'ErasureFrames.Constructive.petersen_etf_catastrophe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.Constructive.petersen_etf_catastrophe

/-- info: 'ErasureFrames.petersen_etf_zero_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureFrames.petersen_etf_zero_witness

/-- info: 'ErasureCertificates.Constructive.tower_deletion_choose_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.tower_deletion_choose_id

/-- info: 'ErasureCertificates.Constructive.tower_projection_choose_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.tower_projection_choose_id

/-- info: 'ErasureCertificates.Constructive.cauchy_binet_2x3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.cauchy_binet_2x3

/-- info: 'ErasureCertificates.Constructive.cauchy_binet_2x4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.cauchy_binet_2x4

/-- info: 'ErasureCertificates.Constructive.exact_4_6_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.exact_4_6_witness

/-- info: 'ErasureCertificates.exact_3_6_icosahedron_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.exact_3_6_icosahedron_witness

/-- info: 'ErasureCertificates.Constructive.exact_3_10_dodecahedron_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.exact_3_10_dodecahedron_witness

/-- info: 'ErasureCertificates.Constructive.clifford_4_8_algebra' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.clifford_4_8_algebra

/-- info: 'ErasureCertificates.Constructive.clifford_4_8_minpoly_bridge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.clifford_4_8_minpoly_bridge

/-- info: 'ErasureCertificates.clifford_4_8_root_isolation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.clifford_4_8_root_isolation

/-- info: 'ErasureCertificates.Constructive.clifford_4_8_all_70_minors' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.clifford_4_8_all_70_minors

/-- info: 'ErasureCertificates.exact_5_12_minpoly' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.exact_5_12_minpoly

/-- info: 'ErasureCertificates.exact_5_12_strictly_above_live' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.exact_5_12_strictly_above_live

/-- info: 'ErasureCertificates.exact_5_12_eigenvalues_nontight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.exact_5_12_eigenvalues_nontight

/-- info: 'ErasureCertificates.Constructive.exact_5_12_orbit_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.Constructive.exact_5_12_orbit_collapse

/-- info: 'ErasureCertificates.exact_4_14_cyclotomic_certificate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErasureCertificates.exact_4_14_cyclotomic_certificate

end ErasureFrames.Challenge
