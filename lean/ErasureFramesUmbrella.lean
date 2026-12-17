import ErasureFrames
import ErasureCertificates

/-!
# Erasure-Frames-Frontier Constructive Umbrella Library (`ErasureFramesUmbrella.lean`)

Single-import umbrella module exporting both frozen core proof modules (`ErasureFrames`, 13
theorems, and `ErasureCertificates`, 16 theorems) together with strictly constructive
(`⊆ {propext, Quot.sound}`, `0 Classical.choice`, `0 sorryAx`) proofs and checkers for all 20
headline theorems whose frozen Lean 4.36.0 proofs or `BEq Int` definitions transitively depended
on `Classical.choice`:

- Frozen `ErasureFrames.lean` and `ErasureCertificates.lean` remain 100% untouched.
- 9 of 29 headline theorems already depend on zero axioms in the frozen modules.
- 14 `grind`-based theorems are re-proved constructively (`0 Classical.choice`) with identical
  types under `ErasureFrames.Constructive.*` and `ErasureCertificates.Constructive.*` using a
  verified zero-axiom multivariate `Int` polynomial normalizer (`IntPoly`) and constructive
  `omega`/`Nat`/`Int` arithmetic.
- 6 computational theorems whose frozen `def` statements use Lean 4.36.0 `BEq Int` (`==`, which
  transitively pulls `Classical.choice` in `Init`) are checked by zero-axiom `decide (a = b)`
  mirror checkers directly over the frozen zero-axiom witness data (`petersenGramEntry`,
  `petersenTrace`, `gram46`, `check46Tight`, `dodecVec`, `checkDodecNormAndTight`,
  `matA48`/`matB48`/`matC48`, `subsets4of6`).
-/

/-! ## Part 1: Verified Zero-Axiom Constructive Multivariate `Int` Polynomial Normalizer -/

namespace ErasureFramesUmbrella.IntPoly

inductive RPoly where
  | zero
  | const (c : Int)
  | node (v : Nat) (p0 p1 : RPoly)

private def mkConst : Int → RPoly
  | .ofNat 0 => .zero
  | c => .const c

private def mkNode (v : Nat) (p0 p1 : RPoly) : RPoly :=
  match p1 with
  | .zero => p0
  | _ => .node v p0 p1

private def evalRPoly (env : Nat → Int) : RPoly → Int
  | .zero => 0
  | .const c => c
  | .node v p0 p1 => evalRPoly env p0 + env v * evalRPoly env p1

private theorem evalRPoly_mkConst (env : Nat → Int) (c : Int) :
    evalRPoly env (mkConst c) = c := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m => rfl
  | negSucc n => rfl

private theorem evalRPoly_mkNode (env : Nat → Int) (v : Nat) (p0 p1 : RPoly) :
    evalRPoly env (mkNode v p0 p1) = evalRPoly env p0 + env v * evalRPoly env p1 := by
  cases p1 <;> simp [mkNode, evalRPoly]

private def rNeg : RPoly → RPoly
  | .zero => .zero
  | .const c => .const (Int.neg c)
  | .node v p0 p1 => .node v (rNeg p0) (rNeg p1)

private theorem evalRPoly_rNeg (env : Nat → Int) (p : RPoly) :
    evalRPoly env (rNeg p) = -evalRPoly env p := by
  induction p with
  | zero => rfl
  | const c => rfl
  | node v p0 p1 ih0 ih1 =>
    simp only [rNeg, evalRPoly, ih0, ih1, Int.mul_neg]
    omega

private def rAddConst (c : Int) : RPoly → RPoly
  | .zero => mkConst c
  | .const d => mkConst (Int.add c d)
  | .node w b0 b1 => .node w (rAddConst c b0) b1

private theorem evalRPoly_rAddConst (env : Nat → Int) (c : Int) (p : RPoly) :
    evalRPoly env (rAddConst c p) = c + evalRPoly env p := by
  induction p with
  | zero =>
    simp only [rAddConst, evalRPoly_mkConst, evalRPoly]
    omega
  | const d =>
    simp only [rAddConst, evalRPoly_mkConst, evalRPoly]
    rfl
  | node w b0 b1 ih0 _ =>
    simp only [rAddConst, evalRPoly, ih0]
    omega

private def rAddNode (v : Nat) (a0 a1 : RPoly) (add0 add1 : RPoly → RPoly) : RPoly → RPoly
  | .zero => .node v a0 a1
  | .const c => .node v (rAddConst c a0) a1
  | .node w b0 b1 =>
    match Nat.blt v w with
    | true => .node v (add0 (.node w b0 b1)) a1
    | false =>
      match Nat.blt w v with
      | true => .node w (rAddNode v a0 a1 add0 add1 b0) b1
      | false => mkNode v (add0 b0) (add1 b1)

private theorem evalRPoly_rAddNode (env : Nat → Int) (v : Nat) (a0 a1 : RPoly)
    (add0 add1 : RPoly → RPoly)
    (h0 : ∀ q, evalRPoly env (add0 q) = evalRPoly env a0 + evalRPoly env q)
    (h1 : ∀ q, evalRPoly env (add1 q) = evalRPoly env a1 + evalRPoly env q)
    (q : RPoly) :
    evalRPoly env (rAddNode v a0 a1 add0 add1 q) =
      (evalRPoly env a0 + env v * evalRPoly env a1) + evalRPoly env q := by
  induction q with
  | zero =>
    simp only [rAddNode, evalRPoly]
    omega
  | const c =>
    simp only [rAddNode, evalRPoly, evalRPoly_rAddConst]
    omega
  | node w b0 b1 ih0 _ =>
    unfold rAddNode
    cases hvw : Nat.blt v w with
    | true =>
      simp only [evalRPoly, h0]
      omega
    | false =>
      cases hwv : Nat.blt w v with
      | true =>
        simp only [evalRPoly, ih0]
        omega
      | false =>
        have hnv : ¬ v < w := by
          intro hlt
          have ht : Nat.blt v w = true := Nat.blt_eq.mpr hlt
          rw [ht] at hvw
          cases hvw
        have hnw : ¬ w < v := by
          intro hlt
          have ht : Nat.blt w v = true := Nat.blt_eq.mpr hlt
          rw [ht] at hwv
          cases hwv
        have hvw_eq : v = w := by omega
        subst hvw_eq
        simp only [evalRPoly_mkNode, evalRPoly, h0, h1, Int.mul_add]
        omega

private def rAdd : RPoly → RPoly → RPoly
  | .zero, q => q
  | .const c, q => rAddConst c q
  | .node v a0 a1, q => rAddNode v a0 a1 (rAdd a0) (rAdd a1) q

private theorem evalRPoly_rAdd (env : Nat → Int) (p q : RPoly) :
    evalRPoly env (rAdd p q) = evalRPoly env p + evalRPoly env q := by
  induction p generalizing q with
  | zero =>
    simp only [rAdd, evalRPoly]
    omega
  | const c =>
    simp only [rAdd, evalRPoly, evalRPoly_rAddConst]
  | node v a0 a1 ih0 ih1 =>
    simp only [rAdd, evalRPoly]
    exact evalRPoly_rAddNode env v a0 a1 (rAdd a0) (rAdd a1) ih0 ih1 q

private def rScale (c : Int) : RPoly → RPoly
  | .zero => .zero
  | .const d => mkConst (Int.mul c d)
  | .node w b0 b1 => mkNode w (rScale c b0) (rScale c b1)

private theorem evalRPoly_rScale (env : Nat → Int) (c : Int) (p : RPoly) :
    evalRPoly env (rScale c p) = c * evalRPoly env p := by
  induction p with
  | zero => simp [rScale, evalRPoly]
  | const d =>
    simp only [rScale, evalRPoly_mkConst, evalRPoly]
    rfl
  | node w b0 b1 ih0 ih1 =>
    simp only [rScale, evalRPoly_mkNode, evalRPoly, ih0, ih1, Int.mul_add]
    have hmul : env w * (c * evalRPoly env b1) = c * (env w * evalRPoly env b1) := by
      rw [← Int.mul_assoc, Int.mul_comm (env w) c, Int.mul_assoc]
    omega

private def rMulVar (v : Nat) : RPoly → RPoly
  | .zero => .zero
  | .const c => .node v .zero (.const c)
  | .node w b0 b1 =>
    match Nat.blt w v with
    | true => mkNode w (rMulVar v b0) (rMulVar v b1)
    | false => .node v .zero (.node w b0 b1)

private theorem evalRPoly_rMulVar (env : Nat → Int) (v : Nat) (p : RPoly) :
    evalRPoly env (rMulVar v p) = env v * evalRPoly env p := by
  induction p with
  | zero => simp [rMulVar, evalRPoly]
  | const c =>
    simp only [rMulVar, evalRPoly]
    omega
  | node w b0 b1 ih0 ih1 =>
    unfold rMulVar
    cases Nat.blt w v with
    | true =>
      simp only [evalRPoly_mkNode, evalRPoly, ih0, ih1, Int.mul_add]
      have hmul : env w * (env v * evalRPoly env b1) = env v * (env w * evalRPoly env b1) := by
        rw [← Int.mul_assoc, Int.mul_comm (env w) (env v), Int.mul_assoc]
      omega
    | false =>
      simp only [evalRPoly]
      omega

private def rMul : RPoly → RPoly → RPoly
  | .zero, _ => .zero
  | .const c, q => rScale c q
  | .node v a0 a1, q => rAdd (rMul a0 q) (rMulVar v (rMul a1 q))

private theorem evalRPoly_rMul (env : Nat → Int) (p q : RPoly) :
    evalRPoly env (rMul p q) = evalRPoly env p * evalRPoly env q := by
  induction p with
  | zero => simp [rMul, evalRPoly]
  | const c => simp only [rMul, evalRPoly, evalRPoly_rScale]
  | node v a0 a1 ih0 ih1 =>
    simp only [rMul, evalRPoly, evalRPoly_rAdd, evalRPoly_rMulVar, ih0, ih1, Int.add_mul, Int.mul_assoc]

private def rPow (p : RPoly) : Nat → RPoly
  | 0 => .const 1
  | 1 => p
  | n + 2 => rMul (rPow p (n + 1)) p

private theorem evalRPoly_rPow (env : Nat → Int) (p : RPoly) :
    ∀ n : Nat, evalRPoly env (rPow p n) = evalRPoly env p ^ n
  | 0 => by simp [rPow, evalRPoly]
  | 1 => by simp [rPow, Int.pow_one]
  | n + 2 => by
    rw [rPow, Int.pow_succ, evalRPoly_rMul, evalRPoly_rPow env p (n + 1)]

inductive Expr where
  | const (c : Int)
  | var (i : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | pow (a : Expr) (n : Nat)

def evalExpr (env : Nat → Int) : Expr → Int
  | .const c => c
  | .var i => env i
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .neg a => -evalExpr env a
  | .mul a b => evalExpr env a * evalExpr env b
  | .pow a n => evalExpr env a ^ n

def normExpr : Expr → RPoly
  | .const c => mkConst c
  | .var i => .node i .zero (.const 1)
  | .add a b => rAdd (normExpr a) (normExpr b)
  | .sub a b => rAdd (normExpr a) (rNeg (normExpr b))
  | .neg a => rNeg (normExpr a)
  | .mul a b => rMul (normExpr a) (normExpr b)
  | .pow a n => rPow (normExpr a) n

theorem evalRPoly_normExpr (env : Nat → Int) (e : Expr) :
    evalRPoly env (normExpr e) = evalExpr env e := by
  induction e with
  | const c =>
    simp only [normExpr, evalExpr, evalRPoly_mkConst]
  | var i =>
    simp only [normExpr, evalExpr, evalRPoly]
    omega
  | add a b iha ihb => simp only [normExpr, evalExpr, evalRPoly_rAdd, iha, ihb]
  | sub a b iha ihb =>
    simp only [normExpr, evalExpr, evalRPoly_rAdd, evalRPoly_rNeg, iha, ihb]
    omega
  | neg a iha => simp only [normExpr, evalExpr, evalRPoly_rNeg, iha]
  | mul a b iha ihb => simp only [normExpr, evalExpr, evalRPoly_rMul, iha, ihb]
  | pow a n iha => simp only [normExpr, evalExpr, evalRPoly_rPow, iha]

theorem eq_of_norm (env : Nat → Int) (e1 e2 : Expr) (h : normExpr e1 = normExpr e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [← evalRPoly_normExpr, ← evalRPoly_normExpr, h]

theorem eq_zero_of_norm (env : Nat → Int) (e : Expr) (h : normExpr e = .zero) :
    evalExpr env e = 0 := by
  rw [← evalRPoly_normExpr, h]
  rfl

end ErasureFramesUmbrella.IntPoly

/-! ## Part 2: Constructive Proofs & Zero-Axiom Checkers for `ErasureFrames` (10 of 13; 3 already zero-axiom) -/

namespace ErasureFrames.Constructive

open ErasureFrames
open ErasureFramesUmbrella.IntPoly

private abbrev E := Expr

private def eDet2 (ax ay bx by_ : E) : E :=
  .sub (.mul ax by_) (.mul ay bx)

private def eDet3 (ax ay az bx by_ bz cx cy cz : E) : E :=
  .add (.sub (.mul ax (.sub (.mul by_ cz) (.mul bz cy)))
             (.mul ay (.sub (.mul bx cz) (.mul bz cx))))
       (.mul az (.sub (.mul bx cy) (.mul by_ cx)))

theorem plucker_2_4 (a b c d : Vec2) :
    det2 a b * det2 c d - det2 a c * det2 b d + det2 a d * det2 b c = 0 := by
  let env : Nat → Int := fun
    | 0 => a.x | 1 => a.y | 2 => b.x | 3 => b.y
    | 4 => c.x | 5 => c.y | 6 => d.x | _ => d.y
  let ab := eDet2 (.var 0) (.var 1) (.var 2) (.var 3)
  let cd := eDet2 (.var 4) (.var 5) (.var 6) (.var 7)
  let ac := eDet2 (.var 0) (.var 1) (.var 4) (.var 5)
  let bd := eDet2 (.var 2) (.var 3) (.var 6) (.var 7)
  let ad := eDet2 (.var 0) (.var 1) (.var 6) (.var 7)
  let bc := eDet2 (.var 2) (.var 3) (.var 4) (.var 5)
  exact eq_zero_of_norm env (.add (.sub (.mul ab cd) (.mul ac bd)) (.mul ad bc)) rfl

private def ePlucker35 : E :=
  let d012 := eDet3 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
  let d034 := eDet3 (.var 0) (.var 1) (.var 2) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14)
  let d013 := eDet3 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 9) (.var 10) (.var 11)
  let d024 := eDet3 (.var 0) (.var 1) (.var 2) (.var 6) (.var 7) (.var 8) (.var 12) (.var 13) (.var 14)
  let d014 := eDet3 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 12) (.var 13) (.var 14)
  let d023 := eDet3 (.var 0) (.var 1) (.var 2) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
  .add (.sub (.mul d012 d034) (.mul d013 d024)) (.mul d014 d023)

private theorem normPlucker35 : normExpr ePlucker35 = .zero := rfl

theorem plucker_3_5 (v0 v1 v2 v3 v4 : Vec3) :
    det3 v0 v1 v2 * det3 v0 v3 v4 -
    det3 v0 v1 v3 * det3 v0 v2 v4 +
    det3 v0 v1 v4 * det3 v0 v2 v3 = 0 :=
  eq_zero_of_norm
    (fun
      | 0 => v0.x | 1 => v0.y | 2 => v0.z
      | 3 => v1.x | 4 => v1.y | 5 => v1.z
      | 6 => v2.x | 7 => v2.y | 8 => v2.z
      | 9 => v3.x | 10 => v3.y | 11 => v3.z
      | 12 => v4.x | 13 => v4.y | _ => v4.z)
    ePlucker35 normPlucker35

private theorem sq_nonneg_c (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have eq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private theorem pow_nonneg_c {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by rw [Int.pow_zero]; decide
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (pow_nonneg_c ha k) ha

private theorem pow_pos_c {a : Int} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => by rw [Int.pow_zero]; decide
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (pow_pos_c ha k) ha

private theorem pow_le_pow_left_c {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by rw [Int.pow_zero, Int.pow_zero]; decide
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hb : 0 ≤ b := Int.le_trans ha hab
    exact Int.mul_le_mul (pow_le_pow_left_c ha hab k) hab ha (pow_nonneg_c hb k)

private theorem am_gm_2_c (x y : Int) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have h : 0 ≤ (x - y) * (x - y) := sq_nonneg_c (x - y)
  let env : Nat → Int := fun | 0 => x | _ => y
  have eq : (x + y) * (x + y) - 4 * (x * y) = (x - y) * (x - y) :=
    eq_of_norm env
      (.sub (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.mul (.const 4) (.mul (.var 0) (.var 1))))
      (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1))) rfl
  omega

private theorem sq_le_sq_of_nonneg_c {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hdiff : 0 < a - b := by omega
    have hsum : 0 < a + b := by omega
    have hprod : 0 < (a - b) * (a + b) := Int.mul_pos hdiff hsum
    let env : Nat → Int := fun | 0 => a | _ => b
    have eq : a * a - b * b = (a - b) * (a + b) :=
      eq_of_norm env
        (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1))) rfl
    omega

private theorem prod_sq_ge_of_ge_c {a b m : Int} (hm : 0 ≤ m) (ha : m ≤ a * a) (hb : m ≤ b * b) :
    m * m ≤ (a * b) * (a * b) := by
  have h1 : m * m ≤ (a * a) * (b * b) := Int.mul_le_mul ha hb hm (sq_nonneg_c a)
  let env : Nat → Int := fun | 0 => a | _ => b
  have eq : (a * b) * (a * b) = (a * a) * (b * b) :=
    eq_of_norm env
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
  omega

private theorem natAbs_sq_c (x : Int) : (Int.natAbs x : Int) * (Int.natAbs x : Int) = x * x := by
  cases Int.natAbs_eq x with
  | inl h =>
    have : (Int.natAbs x : Int) = x := h.symm
    rw [this]
  | inr h =>
    have : (Int.natAbs x : Int) = -x := by omega
    rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem abs_prod_ge_c {a b m : Int} (hm : 0 ≤ m) (ha : m ≤ a * a) (hb : m ≤ b * b) :
    m ≤ Int.natAbs (a * b) := by
  have hsq : m * m ≤ (a * b) * (a * b) := prod_sq_ge_of_ge_c hm ha hb
  have habs_sq := natAbs_sq_c (a * b)
  exact sq_le_sq_of_nonneg_c hm (Int.natCast_nonneg _) (by omega)

private theorem sum_ge_4m_of_abs_ge_2m_c {a b m : Int} (hm : 0 ≤ m)
    (h : 2 * m ≤ (Int.natAbs (a * b) : Int)) :
    4 * m ≤ a * a + b * b := by
  have h4m : 0 ≤ 4 * m := by omega
  have hab : 0 ≤ a * a + b * b := by
    have h1 := sq_nonneg_c a
    have h2 := sq_nonneg_c b
    omega
  have habs_sq := natAbs_sq_c (a * b)
  have h2m_sq : (2 * m) * (2 * m) ≤ (a * b) * (a * b) := by
    have hmul := Int.mul_le_mul h h (by omega) (Int.natCast_nonneg _)
    omega
  have hamgm : 4 * ((a * a) * (b * b)) ≤ (a * a + b * b) * (a * a + b * b) :=
    am_gm_2_c (a * a) (b * b)
  let env : Nat → Int := fun | 0 => a | 1 => b | _ => m
  have eq1 : (4 * m) * (4 * m) = 4 * ((2 * m) * (2 * m)) :=
    eq_of_norm env
      (.mul (.mul (.const 4) (.var 2)) (.mul (.const 4) (.var 2)))
      (.mul (.const 4) (.mul (.mul (.const 2) (.var 2)) (.mul (.const 2) (.var 2)))) rfl
  have eq2 : (a * b) * (a * b) = (a * a) * (b * b) :=
    eq_of_norm env
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
  have hsq : (4 * m) * (4 * m) ≤ (a * a + b * b) * (a * a + b * b) := by omega
  exact sq_le_sq_of_nonneg_c h4m hab hsq

private theorem max_ge_2m_of_abs_ge_2m_c {a b m : Int} (hm : 0 ≤ m)
    (h : 2 * m ≤ (Int.natAbs (a * b) : Int)) :
    2 * m ≤ a * a ∨ 2 * m ≤ b * b := by
  have hsum := sum_ge_4m_of_abs_ge_2m_c hm h
  omega

private theorem three_term_max_abs_c (x y z : Int) (h : x - y + z = 0) :
    (Int.natAbs x : Int) = Int.natAbs y + Int.natAbs z ∨
    (Int.natAbs y : Int) = Int.natAbs x + Int.natAbs z ∨
    (Int.natAbs z : Int) = Int.natAbs x + Int.natAbs y := by
  omega

theorem plucker_equivolumetric_impossibility
    (p1 p2 p3 p4 p5 p6 m : Int)
    (hm : 0 ≤ m)
    (hsyz : p1 * p2 - p3 * p4 + p5 * p6 = 0)
    (h1 : m ≤ p1 * p1) (h2 : m ≤ p2 * p2)
    (h3 : m ≤ p3 * p3) (h4 : m ≤ p4 * p4)
    (h5 : m ≤ p5 * p5) (h6 : m ≤ p6 * p6) :
    2 * m ≤ p1 * p1 ∨ 2 * m ≤ p2 * p2 ∨ 2 * m ≤ p3 * p3 ∨
    2 * m ≤ p4 * p4 ∨ 2 * m ≤ p5 * p5 ∨ 2 * m ≤ p6 * p6 := by
  have hu := abs_prod_ge_c hm h1 h2
  have hv := abs_prod_ge_c hm h3 h4
  have hw := abs_prod_ge_c hm h5 h6
  rcases three_term_max_abs_c (p1 * p2) (p3 * p4) (p5 * p6) hsyz with hx | hy | hz
  · have h2m : 2 * m ≤ (Int.natAbs (p1 * p2) : Int) := by omega
    rcases max_ge_2m_of_abs_ge_2m_c hm h2m with h | h <;> simp_all
  · have h2m : 2 * m ≤ (Int.natAbs (p3 * p4) : Int) := by omega
    rcases max_ge_2m_of_abs_ge_2m_c hm h2m with h | h <;> simp_all
  · have h2m : 2 * m ≤ (Int.natAbs (p5 * p6) : Int) := by omega
    rcases max_ge_2m_of_abs_ge_2m_c hm h2m with h | h <;> simp_all

theorem plucker_quad_sum_ge_8m
    (p1 p2 p3 p4 p5 p6 m : Int)
    (hm : 0 ≤ m)
    (hsyz : p1 * p2 - p3 * p4 + p5 * p6 = 0)
    (h1 : m ≤ p1 * p1) (h2 : m ≤ p2 * p2)
    (h3 : m ≤ p3 * p3) (h4 : m ≤ p4 * p4)
    (h5 : m ≤ p5 * p5) (h6 : m ≤ p6 * p6) :
    8 * m ≤ p1 * p1 + p2 * p2 + p3 * p3 + p4 * p4 + p5 * p5 + p6 * p6 := by
  have hu := abs_prod_ge_c hm h1 h2
  have hv := abs_prod_ge_c hm h3 h4
  have hw := abs_prod_ge_c hm h5 h6
  rcases three_term_max_abs_c (p1 * p2) (p3 * p4) (p5 * p6) hsyz with hx | hy | hz
  · have h4 := sum_ge_4m_of_abs_ge_2m_c hm (by omega : 2 * m ≤ Int.natAbs (p1 * p2))
    omega
  · have h4 := sum_ge_4m_of_abs_ge_2m_c hm (by omega : 2 * m ≤ Int.natAbs (p3 * p4))
    omega
  · have h4 := sum_ge_4m_of_abs_ge_2m_c hm (by omega : 2 * m ≤ Int.natAbs (p5 * p6))
    omega

private theorem mul4_nonneg_c {a b c d : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b * c * d :=
  Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hb) hc) hd

private theorem am_gm_4_c (a b c d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) * (a + b) := am_gm_2_c a b
  have h2 : 4 * (c * d) ≤ (c + d) * (c + d) := am_gm_2_c c d
  have hcd : 0 ≤ 4 * (c * d) := Int.mul_nonneg (by decide) (Int.mul_nonneg hc hd)
  have h12 : (4 * (a * b)) * (4 * (c * d)) ≤ ((a + b) * (a + b)) * ((c + d) * (c + d)) :=
    Int.mul_le_mul h1 h2 hcd (sq_nonneg_c (a + b))
  have h3_raw : 4 * ((a + b) * (c + d)) ≤ (a + b + (c + d)) * (a + b + (c + d)) := am_gm_2_c (a + b) (c + d)
  have h3 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) * (a + b + c + d) := by
    have : a + b + (c + d) = a + b + c + d := by omega
    rw [this] at h3_raw
    exact h3_raw
  have h3nn : 0 ≤ 4 * ((a + b) * (c + d)) :=
    Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))
  have h3sq : (4 * ((a + b) * (c + d))) * (4 * ((a + b) * (c + d))) ≤
      ((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)) :=
    Int.mul_le_mul h3 h3 h3nn (sq_nonneg_c (a + b + c + d))
  let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | _ => d
  have eqL : 256 * (a * b * c * d) = 16 * ((4 * (a * b)) * (4 * (c * d))) :=
    eq_of_norm env
      (.mul (.const 256) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)))
      (.mul (.const 16) (.mul (.mul (.const 4) (.mul (.var 0) (.var 1))) (.mul (.const 4) (.mul (.var 2) (.var 3))))) rfl
  have eqM : (4 * ((a + b) * (c + d))) * (4 * ((a + b) * (c + d))) =
      16 * (((a + b) * (a + b)) * ((c + d) * (c + d))) :=
    eq_of_norm (fun | 0 => a + b | _ => c + d)
      (.mul (.mul (.const 4) (.mul (.var 0) (.var 1))) (.mul (.const 4) (.mul (.var 0) (.var 1))))
      (.mul (.const 16) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) rfl
  have eqR : (a + b + c + d) ^ 4 =
      ((a + b + c + d) * (a + b + c + d)) * ((a + b + c + d) * (a + b + c + d)) :=
    eq_of_norm (fun _ => a + b + c + d) (.pow (.var 0) 4) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) rfl
  omega

private theorem am_gm_pow4_combine_c (s1 s2 : Int) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) :
    256 * (s1 ^ 4 * s2 ^ 4) ≤ (s1 + s2) ^ 8 := by
  have h0 : 4 * (s1 * s2) ≤ (s1 + s2) ^ 2 := by
    have := am_gm_2_c s1 s2
    have eq : (s1 + s2) ^ 2 = (s1 + s2) * (s1 + s2) :=
      eq_of_norm (fun _ => s1 + s2) (.pow (.var 0) 2) (.mul (.var 0) (.var 0)) rfl
    omega
  have hnn : 0 ≤ 4 * (s1 * s2) := Int.mul_nonneg (by decide) (Int.mul_nonneg hs1 hs2)
  have h4 := pow_le_pow_left_c hnn h0 4
  have eqL : (4 * (s1 * s2)) ^ 4 = 256 * (s1 ^ 4 * s2 ^ 4) :=
    eq_of_norm (fun | 0 => s1 | _ => s2) (.pow (.mul (.const 4) (.mul (.var 0) (.var 1))) 4)
      (.mul (.const 256) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) rfl
  have eqR : ((s1 + s2) ^ 2) ^ 4 = (s1 + s2) ^ 8 :=
    eq_of_norm (fun _ => s1 + s2) (.pow (.pow (.var 0) 2) 4) (.pow (.var 0) 8) rfl
  omega

private theorem am_gm_8_aux_c (p1 p2 s1 s2 : Int)
    (hp2 : 0 ≤ p2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (ha : 256 * p1 ≤ s1 ^ 4) (hb : 256 * p2 ≤ s2 ^ 4) :
    (2 : Int) ^ 24 * (p1 * p2) ≤ (s1 + s2) ^ 8 := by
  have hab : (256 * p1) * (256 * p2) ≤ s1 ^ 4 * s2 ^ 4 :=
    Int.mul_le_mul ha hb (Int.mul_nonneg (by decide) hp2) (pow_nonneg_c hs1 4)
  have hc := am_gm_pow4_combine_c s1 s2 hs1 hs2
  let env : Nat → Int := fun | 0 => p1 | _ => p2
  have eqL : (2 : Int) ^ 24 * (p1 * p2) = 256 * ((256 * p1) * (256 * p2)) :=
    eq_of_norm env
      (.mul (.pow (.const 2) 24) (.mul (.var 0) (.var 1)))
      (.mul (.const 256) (.mul (.mul (.const 256) (.var 0)) (.mul (.const 256) (.var 1)))) rfl
  omega

private theorem mul8_split_c (x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 = (x0 * x1 * x2 * x3) * (x4 * x5 * x6 * x7) := by
  simp only [Int.mul_assoc]

private theorem am_gm_8_c (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) (h7 : 0 ≤ x7) :
    (2 : Int) ^ 24 * (x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7) ≤
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) ^ 8 := by
  have ha := am_gm_4_c x0 x1 x2 x3 h0 h1 h2 h3
  have hb := am_gm_4_c x4 x5 x6 x7 h4 h5 h6 h7
  have hcomb := am_gm_8_aux_c (x0 * x1 * x2 * x3) (x4 * x5 * x6 * x7)
    (x0 + x1 + x2 + x3) (x4 + x5 + x6 + x7)
    (mul4_nonneg_c h4 h5 h6 h7) (by omega) (by omega) ha hb
  have eqP := mul8_split_c x0 x1 x2 x3 x4 x5 x6 x7
  have eqS : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 = (x0 + x1 + x2 + x3) + (x4 + x5 + x6 + x7) := by omega
  rw [eqP, eqS]
  exact hcomb

private theorem mul5_pad_id_c (x0 x1 x2 x3 x4 S : Int) :
    5 * x0 * (5 * x1) * (5 * x2) * (5 * x3) * (5 * x4) * S * S * S =
      3125 * (x0 * x1 * x2 * x3 * x4) * S ^ 3 := by
  let env : Nat → Int := fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => S
  exact eq_of_norm env
    (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.const 5) (.var 0)) (.mul (.const 5) (.var 1)))
      (.mul (.const 5) (.var 2))) (.mul (.const 5) (.var 3))) (.mul (.const 5) (.var 4))) (.var 5)) (.var 5)) (.var 5))
    (.mul (.mul (.const 3125) (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))) (.pow (.var 5) 3)) rfl

private theorem am_gm_5_cancel_c (P S : Int) (hSpos : 0 < S)
    (h8 : (2 : Int) ^ 24 * (3125 * P * S ^ 3) ≤ (8 * S) ^ 8) :
    3125 * P ≤ S ^ 5 := by
  let env : Nat → Int := fun | 0 => P | _ => S
  have eqL : (2 : Int) ^ 24 * (3125 * P * S ^ 3) = ((2 : Int) ^ 24 * S ^ 3) * (3125 * P) :=
    eq_of_norm env
      (.mul (.pow (.const 2) 24) (.mul (.mul (.const 3125) (.var 0)) (.pow (.var 1) 3)))
      (.mul (.mul (.pow (.const 2) 24) (.pow (.var 1) 3)) (.mul (.const 3125) (.var 0))) rfl
  have eqR : (8 * S) ^ 8 = ((2 : Int) ^ 24 * S ^ 3) * S ^ 5 :=
    eq_of_norm env
      (.pow (.mul (.const 8) (.var 1)) 8)
      (.mul (.mul (.pow (.const 2) 24) (.pow (.var 1) 3)) (.pow (.var 1) 5)) rfl
  have hpos : 0 < (2 : Int) ^ 24 * S ^ 3 := Int.mul_pos (by decide) (pow_pos_c hSpos 3)
  have hmul : ((2 : Int) ^ 24 * S ^ 3) * (3125 * P) ≤ ((2 : Int) ^ 24 * S ^ 3) * S ^ 5 := by omega
  exact Int.le_of_mul_le_mul_left hmul hpos

theorem am_gm_5 (x0 x1 x2 x3 x4 : Int)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    3125 * (x0 * x1 * x2 * x3 * x4) ≤ (x0 + x1 + x2 + x3 + x4) ^ 5 := by
  by_cases hS : x0 + x1 + x2 + x3 + x4 = 0
  · have hx0 : x0 = 0 := by omega
    rw [hS, hx0]
    simp only [Int.zero_mul, Int.mul_zero]
    decide
  · have hSpos : 0 < x0 + x1 + x2 + x3 + x4 := by omega
    have h8 := am_gm_8_c (5 * x0) (5 * x1) (5 * x2) (5 * x3) (5 * x4)
      (x0 + x1 + x2 + x3 + x4) (x0 + x1 + x2 + x3 + x4) (x0 + x1 + x2 + x3 + x4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hsum : 5 * x0 + 5 * x1 + 5 * x2 + 5 * x3 + 5 * x4 +
        (x0 + x1 + x2 + x3 + x4) + (x0 + x1 + x2 + x3 + x4) + (x0 + x1 + x2 + x3 + x4) =
        8 * (x0 + x1 + x2 + x3 + x4) := by omega
    have hprod := mul5_pad_id_c x0 x1 x2 x3 x4 (x0 + x1 + x2 + x3 + x4)
    rw [hsum, hprod] at h8
    exact am_gm_5_cancel_c (x0 * x1 * x2 * x3 * x4) (x0 + x1 + x2 + x3 + x4) hSpos h8

private def cert1_c (u v : Int) : Int :=
  121 * u ^ 8 + 484 * u ^ 7 * v + 822 * u ^ 6 * v ^ 2 + 772 * u ^ 5 * v ^ 3 +
  455 * u ^ 4 * v ^ 4 + 188 * u ^ 3 * v ^ 5 + 57 * u ^ 2 * v ^ 6 + 11 * u * v ^ 7 + v ^ 8

private theorem cert1_nonneg_c {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ cert1_c u v := by
  unfold cert1_c
  have t0 : 0 ≤ 121 * u ^ 8 := Int.mul_nonneg (by decide) (pow_nonneg_c hu 8)
  have t1 : 0 ≤ 484 * u ^ 7 * v := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 7)) hv
  have t2 : 0 ≤ 822 * u ^ 6 * v ^ 2 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 6)) (pow_nonneg_c hv 2)
  have t3 : 0 ≤ 772 * u ^ 5 * v ^ 3 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 5)) (pow_nonneg_c hv 3)
  have t4 : 0 ≤ 455 * u ^ 4 * v ^ 4 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 4)) (pow_nonneg_c hv 4)
  have t5 : 0 ≤ 188 * u ^ 3 * v ^ 5 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 3)) (pow_nonneg_c hv 5)
  have t6 : 0 ≤ 57 * u ^ 2 * v ^ 6 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 2)) (pow_nonneg_c hv 6)
  have t7 : 0 ≤ 11 * u * v ^ 7 := Int.mul_nonneg (Int.mul_nonneg (by decide) hu) (pow_nonneg_c hv 7)
  have t8 : 0 ≤ v ^ 8 := pow_nonneg_c hv 8
  omega

private theorem cert1_pos_c {u v : Int} (hu : 0 < u) (hv : 0 ≤ v) : 0 < cert1_c u v := by
  unfold cert1_c
  have t0 : 0 < 121 * u ^ 8 := Int.mul_pos (by decide) (pow_pos_c hu 8)
  have t1 : 0 ≤ 484 * u ^ 7 * v := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c (Int.le_of_lt hu) 7)) hv
  have t2 : 0 ≤ 822 * u ^ 6 * v ^ 2 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c (Int.le_of_lt hu) 6)) (pow_nonneg_c hv 2)
  have t3 : 0 ≤ 772 * u ^ 5 * v ^ 3 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c (Int.le_of_lt hu) 5)) (pow_nonneg_c hv 3)
  have t4 : 0 ≤ 455 * u ^ 4 * v ^ 4 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c (Int.le_of_lt hu) 4)) (pow_nonneg_c hv 4)
  have t5 : 0 ≤ 188 * u ^ 3 * v ^ 5 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c (Int.le_of_lt hu) 3)) (pow_nonneg_c hv 5)
  have t6 : 0 ≤ 57 * u ^ 2 * v ^ 6 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c (Int.le_of_lt hu) 2)) (pow_nonneg_c hv 6)
  have t7 : 0 ≤ 11 * u * v ^ 7 := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hu)) (pow_nonneg_c hv 7)
  have t8 : 0 ≤ v ^ 8 := pow_nonneg_c hv 8
  omega

private def eCase1L : E :=
  let U : E := .var 0; let V : E := .var 1; let UV : E := .add U V
  let c1 : E :=
    .add (.add (.add (.add (.add (.add (.add (.add
      (.mul (.const 121) (.pow U 8))
      (.mul (.mul (.const 484) (.pow U 7)) V))
      (.mul (.mul (.const 822) (.pow U 6)) (.pow V 2)))
      (.mul (.mul (.const 772) (.pow U 5)) (.pow V 3)))
      (.mul (.mul (.const 455) (.pow U 4)) (.pow V 4)))
      (.mul (.mul (.const 188) (.pow U 3)) (.pow V 5)))
      (.mul (.mul (.const 57) (.pow U 2)) (.pow V 6)))
      (.mul (.mul (.const 11) U) (.pow V 7)))
      (.pow V 8)
  .mul (.add (.sub (.pow UV 2) (.mul (.mul (.const 3) U) UV)) (.pow U 2)) c1

private def eCase1R : E :=
  let U : E := .var 0; let V : E := .var 1; let UV : E := .add U V
  .add (.sub (.pow UV 10) (.mul (.mul (.const 123) (.pow U 5)) (.pow UV 5))) (.pow U 10)

private theorem normCase1 : normExpr eCase1L = normExpr eCase1R := rfl

private theorem poly_case1_id_c (u v : Int) :
    ((u + v) ^ 2 - 3 * u * (u + v) + u ^ 2) * cert1_c u v =
      (u + v) ^ 10 - 123 * u ^ 5 * (u + v) ^ 5 + u ^ 10 :=
  eq_of_norm (fun | 0 => u | _ => v) eCase1L eCase1R normCase1

private def cert2_c (u v : Int) : Int :=
  121 * u ^ 18 + 1331 * u ^ 17 * v + 6797 * u ^ 16 * v ^ 2 + 21748 * u ^ 15 * v ^ 3 +
  49530 * u ^ 14 * v ^ 4 + 86770 * u ^ 13 * v ^ 5 + 123370 * u ^ 12 * v ^ 6 +
  147380 * u ^ 11 * v ^ 7 + 150315 * u ^ 10 * v ^ 8 + 130965 * u ^ 9 * v ^ 9 +
  96647 * u ^ 8 * v ^ 10 + 59652 * u ^ 7 * v ^ 11 + 30329 * u ^ 6 * v ^ 12 +
  12461 * u ^ 5 * v ^ 13 + 4030 * u ^ 4 * v ^ 14 + 987 * u ^ 3 * v ^ 15 +
  172 * u ^ 2 * v ^ 16 + 19 * u * v ^ 17 + v ^ 18

private theorem cert2_nonneg_c {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ cert2_c u v := by
  unfold cert2_c
  have t0 : 0 ≤ 121 * u ^ 18 := Int.mul_nonneg (by decide) (pow_nonneg_c hu 18)
  have t1 : 0 ≤ 1331 * u ^ 17 * v := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 17)) hv
  have t2 : 0 ≤ 6797 * u ^ 16 * v ^ 2 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 16)) (pow_nonneg_c hv 2)
  have t3 : 0 ≤ 21748 * u ^ 15 * v ^ 3 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 15)) (pow_nonneg_c hv 3)
  have t4 : 0 ≤ 49530 * u ^ 14 * v ^ 4 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 14)) (pow_nonneg_c hv 4)
  have t5 : 0 ≤ 86770 * u ^ 13 * v ^ 5 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 13)) (pow_nonneg_c hv 5)
  have t6 : 0 ≤ 123370 * u ^ 12 * v ^ 6 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 12)) (pow_nonneg_c hv 6)
  have t7 : 0 ≤ 147380 * u ^ 11 * v ^ 7 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 11)) (pow_nonneg_c hv 7)
  have t8 : 0 ≤ 150315 * u ^ 10 * v ^ 8 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 10)) (pow_nonneg_c hv 8)
  have t9 : 0 ≤ 130965 * u ^ 9 * v ^ 9 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 9)) (pow_nonneg_c hv 9)
  have t10 : 0 ≤ 96647 * u ^ 8 * v ^ 10 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 8)) (pow_nonneg_c hv 10)
  have t11 : 0 ≤ 59652 * u ^ 7 * v ^ 11 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 7)) (pow_nonneg_c hv 11)
  have t12 : 0 ≤ 30329 * u ^ 6 * v ^ 12 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 6)) (pow_nonneg_c hv 12)
  have t13 : 0 ≤ 12461 * u ^ 5 * v ^ 13 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 5)) (pow_nonneg_c hv 13)
  have t14 : 0 ≤ 4030 * u ^ 4 * v ^ 14 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 4)) (pow_nonneg_c hv 14)
  have t15 : 0 ≤ 987 * u ^ 3 * v ^ 15 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 3)) (pow_nonneg_c hv 15)
  have t16 : 0 ≤ 172 * u ^ 2 * v ^ 16 := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_c hu 2)) (pow_nonneg_c hv 16)
  have t17 : 0 ≤ 19 * u * v ^ 17 := Int.mul_nonneg (Int.mul_nonneg (by decide) hu) (pow_nonneg_c hv 17)
  have t18 : 0 ≤ v ^ 18 := pow_nonneg_c hv 18
  omega

private def evalHom (u v : Int) : List Int → Int
  | [] => 0
  | c :: cs => c * u ^ cs.length + v * evalHom u v cs

private def evalHomSum (u v : Int) (k : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * u ^ cs.length * v ^ k + evalHomSum u v (k + 1) cs

private theorem evalHom_eq_sum (u v : Int) (p : List Int) :
    ∀ k : Nat, v ^ k * evalHom u v p = evalHomSum u v k p := by
  induction p with
  | nil => intro k; simp [evalHom, evalHomSum]
  | cons c cs ih =>
    intro k
    simp only [evalHom, evalHomSum, Int.mul_add]
    have h1 : v ^ k * (c * u ^ cs.length) = c * u ^ cs.length * v ^ k := Int.mul_comm _ _
    have h2 : v ^ k * (v * evalHom u v cs) = v ^ (k + 1) * evalHom u v cs := by
      rw [← Int.mul_assoc, ← Int.pow_succ]
    rw [h1, h2, ih (k + 1)]

private theorem evalHom_scale (u v a : Int) (p : List Int) :
    evalHom u v (p.map (Int.mul a)) = a * evalHom u v p := by
  induction p with
  | nil => simp [evalHom]
  | cons c cs ih =>
    simp only [List.map, List.length_map, evalHom, ih, Int.mul_add]
    have h1 : Int.mul a c * u ^ cs.length = a * (c * u ^ cs.length) := Int.mul_assoc a c (u ^ cs.length)
    have h2 : v * (a * evalHom u v cs) = a * (v * evalHom u v cs) := by
      rw [← Int.mul_assoc, Int.mul_comm v a, Int.mul_assoc]
    omega

private def homAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | x :: xs, y :: ys => Int.add x y :: homAdd xs ys

private theorem homAdd_len : ∀ p q : List Int, p.length = q.length → (homAdd p q).length = p.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [homAdd, List.length_cons, homAdd_len xs ys h]

private theorem evalHom_add (u v : Int) :
    ∀ p q : List Int, p.length = q.length → evalHom u v (homAdd p q) = evalHom u v p + evalHom u v q
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [homAdd, evalHom, homAdd_len xs ys h, evalHom_add u v xs ys h, Int.mul_add]
    have hadd : Int.add x y * u ^ xs.length = x * u ^ xs.length + y * u ^ xs.length := Int.add_mul x y _
    rw [hadd, ← h]
    omega

private theorem evalHom_append_zero (u v : Int) (p : List Int) :
    evalHom u v (p ++ [0]) = u * evalHom u v p := by
  induction p with
  | nil => simp [evalHom]
  | cons c cs ih =>
    simp only [List.cons_append, evalHom, List.length_append, List.length_singleton, Int.pow_succ, ih, Int.mul_add]
    have h1 : c * (u ^ cs.length * u) = u * (c * u ^ cs.length) := by
      rw [Int.mul_comm (u ^ cs.length) u, ← Int.mul_assoc, Int.mul_comm c u, Int.mul_assoc]
    have h2 : v * (u * evalHom u v cs) = u * (v * evalHom u v cs) := by
      rw [← Int.mul_assoc, Int.mul_comm v u, Int.mul_assoc]
    omega

private def homShiftU (p : List Int) : Nat → List Int
  | 0 => p
  | k + 1 => homShiftU (p ++ [0]) k

private theorem homShiftU_len (p : List Int) : ∀ k : Nat, (homShiftU p k).length = p.length + k
  | 0 => by simp [homShiftU]
  | k + 1 => by
    simp only [homShiftU, homShiftU_len (p ++ [0]) k, List.length_append, List.length_singleton]
    omega

private theorem evalHom_shiftU (u v : Int) (p : List Int) :
    ∀ k : Nat, evalHom u v (homShiftU p k) = u ^ k * evalHom u v p
  | 0 => by simp [homShiftU]
  | k + 1 => by
    simp only [homShiftU, Int.pow_succ]
    rw [evalHom_shiftU u v (p ++ [0]) k, evalHom_append_zero, Int.mul_assoc]

private def homMul : List Int → List Int → List Int
  | [], _ => []
  | [a], q => q.map (Int.mul a)
  | a :: b :: rest, q =>
    homAdd (homShiftU (q.map (Int.mul a)) (rest.length + 1)) (0 :: homMul (b :: rest) q)

private theorem homMul_len (c : Int) (cs : List Int) :
    ∀ p : List Int, ∀ a : Int, (homMul (a :: p) (c :: cs)).length = p.length + (c :: cs).length
  | [], a => by simp [homMul]
  | b :: rest, a => by
    simp only [homMul]
    have hlen : (homShiftU ((c :: cs).map (Int.mul a)) (rest.length + 1)).length =
        (0 :: homMul (b :: rest) (c :: cs)).length := by
      simp only [homShiftU_len, List.length_map, List.length_cons, homMul_len c cs rest b]
      omega
    rw [homAdd_len _ _ hlen]
    simp only [homShiftU_len, List.length_map, List.length_cons]
    omega

private theorem evalHom_mul (u v : Int) (c : Int) (cs : List Int) :
    ∀ p : List Int, evalHom u v (homMul p (c :: cs)) = evalHom u v p * evalHom u v (c :: cs)
  | [] => by simp [homMul, evalHom]
  | [a] => by
    simp only [homMul, evalHom_scale, evalHom, List.length_nil, Int.pow_zero, Int.mul_one, Int.mul_zero, Int.add_zero]
  | a :: b :: rest => by
    simp only [homMul]
    have hlen : (homShiftU ((c :: cs).map (Int.mul a)) (rest.length + 1)).length =
        (0 :: homMul (b :: rest) (c :: cs)).length := by
      simp only [homShiftU_len, List.length_map, List.length_cons, homMul_len c cs rest b]
      omega
    rw [evalHom_add u v _ _ hlen, evalHom_shiftU, evalHom_scale]
    have h0 : evalHom u v (0 :: homMul (b :: rest) (c :: cs)) =
        v * evalHom u v (homMul (b :: rest) (c :: cs)) := by
      simp [evalHom]
    rw [h0, evalHom_mul u v c cs (b :: rest)]
    show u ^ (rest.length + 1) * (a * evalHom u v (c :: cs)) +
        v * (evalHom u v (b :: rest) * evalHom u v (c :: cs)) =
      (a * u ^ (rest.length + 1) + v * evalHom u v (b :: rest)) * evalHom u v (c :: cs)
    rw [Int.add_mul]
    have h1 : u ^ (rest.length + 1) * (a * evalHom u v (c :: cs)) =
        a * u ^ (rest.length + 1) * evalHom u v (c :: cs) := by
      rw [← Int.mul_assoc, Int.mul_comm (u ^ (rest.length + 1)) a]
    have h2 : v * (evalHom u v (b :: rest) * evalHom u v (c :: cs)) =
        v * evalHom u v (b :: rest) * evalHom u v (c :: cs) := (Int.mul_assoc _ _ _).symm
    omega

private def homPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => homMul (homPow p k) p

private theorem homPow_ne_nil (c : Int) (cs : List Int) :
    ∀ k : Nat, ∃ a as, homPow (c :: cs) k = a :: as
  | 0 => ⟨1, [], rfl⟩
  | k + 1 => by
    rcases homPow_ne_nil c cs k with ⟨a, as, hk⟩
    have hlen : (homMul (a :: as) (c :: cs)).length = as.length + (c :: cs).length := homMul_len c cs as a
    cases h : homMul (a :: as) (c :: cs) with
    | nil =>
      rw [h] at hlen
      simp at hlen
    | cons x xs =>
      exact ⟨x, xs, by simp only [homPow, hk, h]⟩

private theorem homPow_len (c : Int) (cs : List Int) :
    ∀ k : Nat, (homPow (c :: cs) k).length = k * cs.length + 1
  | 0 => by simp [homPow]
  | k + 1 => by
    rcases homPow_ne_nil c cs k with ⟨a, as, hk⟩
    have hprev := homPow_len c cs k
    rw [hk, List.length_cons] at hprev
    simp only [homPow, hk, homMul_len c cs as a, List.length_cons]
    have hmul : (k + 1) * cs.length = k * cs.length + cs.length := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem evalHom_pow (u v : Int) (c : Int) (cs : List Int) :
    ∀ k : Nat, evalHom u v (homPow (c :: cs) k) = evalHom u v (c :: cs) ^ k
  | 0 => by simp [homPow, evalHom]
  | k + 1 => by
    simp only [homPow, Int.pow_succ]
    rw [evalHom_mul, evalHom_pow u v c cs k]

private def cert2Coeffs : List Int :=
  [121, 1331, 6797, 21748, 49530, 86770, 123370, 147380, 150315, 130965,
   96647, 59652, 30329, 12461, 4030, 987, 172, 19, 1]

private def case2LPoly : List Int := homMul [-1, 1, 1] cert2Coeffs

private def case2RPoly : List Int :=
  homAdd (homAdd (homPow [1, 1] 20) ((homShiftU (homPow [1, 1] 10) 10).map (Int.mul (-123))))
         (homShiftU [1] 20)

private theorem case2Poly_eq : case2LPoly = case2RPoly := rfl

private theorem poly_case2_id_c (u v : Int) :
    ((u + v) ^ 2 - u * (u + v) - u ^ 2) * cert2_c u v =
      (u + v) ^ 20 - 123 * u ^ 10 * (u + v) ^ 10 + u ^ 20 := by
  have hEq : evalHom u v case2LPoly = evalHom u v case2RPoly := by rw [case2Poly_eq]
  have hUV : evalHom u v [1, 1] = u + v := by
    simp [evalHom, Int.pow_one]
  have hFac : evalHom u v [-1, 1, 1] = (u + v) ^ 2 - u * (u + v) - u ^ 2 := by
    have hE : evalHom u v [-1, 1, 1] = -u ^ 2 + v * (u + v) := by
      simp [evalHom, Int.pow_one]
    rw [hE]
    exact eq_of_norm (fun | 0 => u | _ => v)
      (.add (.neg (.pow (.var 0) 2)) (.mul (.var 1) (.add (.var 0) (.var 1))))
      (.sub (.sub (.pow (.add (.var 0) (.var 1)) 2) (.mul (.var 0) (.add (.var 0) (.var 1)))) (.pow (.var 0) 2)) rfl
  have hCert : evalHom u v cert2Coeffs = cert2_c u v := by
    have hs := evalHom_eq_sum u v cert2Coeffs 0
    simp only [Int.pow_zero, Int.one_mul] at hs
    rw [hs]
    dsimp only [evalHomSum, cert2_c, cert2Coeffs]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Int.pow_zero, Int.pow_one, Int.mul_one, Int.one_mul, Int.add_zero]
    omega
  have hL : evalHom u v case2LPoly = ((u + v) ^ 2 - u * (u + v) - u ^ 2) * cert2_c u v := by
    unfold case2LPoly
    have hc : cert2Coeffs = 121 :: cert2Coeffs.tail := rfl
    rw [hc, evalHom_mul, ← hc, hFac, hCert]
  have hR : evalHom u v case2RPoly = (u + v) ^ 20 - 123 * u ^ 10 * (u + v) ^ 10 + u ^ 20 := by
    unfold case2RPoly
    have hl1 : (homPow [1, 1] 20).length = ((homShiftU (homPow [1, 1] 10) 10).map (Int.mul (-123))).length := by
      simp [homPow_len, homShiftU_len]
    have hl2 : (homAdd (homPow [1, 1] 20) ((homShiftU (homPow [1, 1] 10) 10).map (Int.mul (-123)))).length =
        (homShiftU [1] 20).length := by
      rw [homAdd_len _ _ hl1]
      simp [homPow_len, homShiftU_len]
    rw [evalHom_add u v _ _ hl2, evalHom_add u v _ _ hl1]
    rw [evalHom_pow, evalHom_scale, evalHom_shiftU, evalHom_pow, evalHom_shiftU, hUV]
    have h1 : evalHom u v [1] = 1 := by simp [evalHom]
    rw [h1, Int.mul_one]
    have hneg : (-123 : Int) * (u ^ 10 * (u + v) ^ 10) = -(123 * u ^ 10 * (u + v) ^ 10) := by
      rw [← Int.mul_assoc, Int.neg_mul, Int.neg_mul]
    omega
  rw [← hL, ← hR]
  exact hEq

private theorem quad_mono_down_c {a b B : Int}
    (ha : 0 ≤ a) (hab : a ≤ b) (hB : 0 < B)
    (hquad : 0 ≤ B ^ 2 - 123 * b * B + b ^ 2)
    (hsmall : 2 * b ≤ B) :
    0 ≤ B ^ 2 - 123 * a * B + a ^ 2 ∧ 123 * a ≤ 2 * B := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  let env : Nat → Int := fun | 0 => a | 1 => b | _ => B
  have hdiff : (B ^ 2 - 123 * a * B + a ^ 2) - (B ^ 2 - 123 * b * B + b ^ 2) =
      (b - a) * (123 * B - a - b) :=
    eq_of_norm env
      (.sub (.add (.sub (.pow (.var 2) 2) (.mul (.mul (.const 123) (.var 0)) (.var 2))) (.pow (.var 0) 2))
            (.add (.sub (.pow (.var 2) 2) (.mul (.mul (.const 123) (.var 1)) (.var 2))) (.pow (.var 1) 2)))
      (.mul (.sub (.var 1) (.var 0)) (.sub (.sub (.mul (.const 123) (.var 2)) (.var 0)) (.var 1))) rfl
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ 123 * B - a - b := by omega
  have hprod : 0 ≤ (b - a) * (123 * B - a - b) := Int.mul_nonneg h1 h2
  have hqa : 0 ≤ B ^ 2 - 123 * a * B + a ^ 2 := by omega
  have h123b : 123 * b ≤ 2 * B := by
    by_cases h : 123 * b ≤ 2 * B
    · exact h
    · have hB2 : 0 < B * B := Int.mul_pos hB hB
      have h4b2 : 4 * (b * b) ≤ B * B := by
        have hmul := Int.mul_le_mul hsmall hsmall (by omega) (by omega)
        have eq1 : (2 * b) * (2 * b) = 4 * (b * b) :=
          eq_of_norm env (.mul (.mul (.const 2) (.var 1)) (.mul (.const 2) (.var 1)))
            (.mul (.const 4) (.mul (.var 1) (.var 1))) rfl
        omega
      have h4mul : 4 * (2 * B) * B < 4 * (123 * b) * B := by
        have hlt : 4 * (2 * B) < 4 * (123 * b) := by omega
        exact Int.mul_lt_mul_of_pos_right hlt hB
      have hcontra : 4 * (B ^ 2 - 123 * b * B + b ^ 2) < 0 := by
        have eq1 : 4 * (B ^ 2 - 123 * b * B + b ^ 2) =
            4 * (B * B) - 4 * (123 * b) * B + 4 * (b * b) :=
          eq_of_norm env
            (.mul (.const 4) (.add (.sub (.pow (.var 2) 2) (.mul (.mul (.const 123) (.var 1)) (.var 2))) (.pow (.var 1) 2)))
            (.add (.sub (.mul (.const 4) (.mul (.var 2) (.var 2))) (.mul (.mul (.const 4) (.mul (.const 123) (.var 1))) (.var 2)))
                  (.mul (.const 4) (.mul (.var 1) (.var 1)))) rfl
        have eq2 : 4 * (2 * B) * B = 8 * (B * B) :=
          eq_of_norm env (.mul (.mul (.const 4) (.mul (.const 2) (.var 2))) (.var 2))
            (.mul (.const 8) (.mul (.var 2) (.var 2))) rfl
        omega
      omega
  exact ⟨hqa, by omega⟩

private theorem case2_3Y_le_2Q_c {X Y Q : Int} (hQ : 0 < Q) (hsum : X + Y = Q) (hgt : Y * Y < X * Q) :
    3 * Y ≤ 2 * Q := by
  by_cases h : 3 * Y ≤ 2 * Q
  · exact h
  · have h1 : 2 * Q < 3 * Y := by omega
    let env : Nat → Int := fun | 0 => X | 1 => Y | _ => Q
    have h9Y2 : 4 * (Q * Q) < 9 * (Y * Y) := by
      have hm1 := Int.mul_lt_mul_of_pos_left h1 (by omega : 0 < 2 * Q)
      have hm2 := Int.mul_lt_mul_of_pos_right h1 (by omega : 0 < 3 * Y)
      have eq1 : 2 * Q * (2 * Q) = 4 * (Q * Q) :=
        eq_of_norm env (.mul (.mul (.const 2) (.var 2)) (.mul (.const 2) (.var 2)))
          (.mul (.const 4) (.mul (.var 2) (.var 2))) rfl
      have eq2 : 3 * Y * (3 * Y) = 9 * (Y * Y) :=
        eq_of_norm env (.mul (.mul (.const 3) (.var 1)) (.mul (.const 3) (.var 1)))
          (.mul (.const 9) (.mul (.var 1) (.var 1))) rfl
      omega
    have h3X : 3 * X < Q := by omega
    have h9XQ : 9 * (X * Q) < 3 * (Q * Q) := by
      have hm := Int.mul_lt_mul_of_pos_right h3X hQ
      have eq1 : 9 * (X * Q) = 3 * (3 * X * Q) :=
        eq_of_norm env (.mul (.const 9) (.mul (.var 0) (.var 2)))
          (.mul (.const 3) (.mul (.mul (.const 3) (.var 0)) (.var 2))) rfl
      omega
    have hQ2 : 0 < Q * Q := Int.mul_pos hQ hQ
    omega

theorem golden_ratio_mahler_core (X Y Q s : Int)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hQ : 0 < Q) (hs : 0 < s)
    (hsum : X + Y = Q)
    (hX5 : s ^ 5 * Q ^ 4 ≤ X ^ 5)
    (hY10 : s ^ 5 * Q ^ 9 ≤ Y ^ 10) :
    0 ≤ Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10 ∧ 123 * s ^ 5 ≤ 2 * Q := by
  have hs5 : 0 < s ^ 5 := pow_pos_c hs 5
  have hQ4 : 0 < Q ^ 4 := pow_pos_c hQ 4
  have hQ5 : 0 < Q ^ 5 := pow_pos_c hQ 5
  have hQ8 : 0 < Q ^ 8 := pow_pos_c hQ 8
  have hQ9 : 0 < Q ^ 9 := pow_pos_c hQ 9
  have hQ10 : 0 < Q ^ 10 := pow_pos_c hQ 10
  have hQ18 : 0 < Q ^ 18 := pow_pos_c hQ 18
  let env : Nat → Int := fun | 0 => X | 1 => Y | 2 => Q | _ => s
  by_cases hcase : X * Q ≤ Y * Y
  · have hfac : 0 ≤ (X + Y) ^ 2 - 3 * X * (X + Y) + X ^ 2 := by
      have eq : (X + Y) ^ 2 - 3 * X * (X + Y) + X ^ 2 = Y * Y - X * (X + Y) :=
        eq_of_norm env
          (.add (.sub (.pow (.add (.var 0) (.var 1)) 2) (.mul (.mul (.const 3) (.var 0)) (.add (.var 0) (.var 1)))) (.pow (.var 0) 2))
          (.sub (.mul (.var 1) (.var 1)) (.mul (.var 0) (.add (.var 0) (.var 1)))) rfl
      rw [hsum] at eq
      rw [hsum]
      omega
    have hmul0 := Int.mul_nonneg hfac (cert1_nonneg_c hX hY)
    have hpid := poly_case1_id_c X Y
    rw [hsum] at hpid hmul0
    have hpoly : 0 ≤ (Q ^ 5) ^ 2 - 123 * X ^ 5 * Q ^ 5 + (X ^ 5) ^ 2 := by
      have eqp : (Q ^ 5) ^ 2 - 123 * X ^ 5 * Q ^ 5 + (X ^ 5) ^ 2 =
          Q ^ 10 - 123 * X ^ 5 * Q ^ 5 + X ^ 10 :=
        eq_of_norm env
          (.add (.sub (.pow (.pow (.var 2) 5) 2) (.mul (.mul (.const 123) (.pow (.var 0) 5)) (.pow (.var 2) 5))) (.pow (.pow (.var 0) 5) 2))
          (.add (.sub (.pow (.var 2) 10) (.mul (.mul (.const 123) (.pow (.var 0) 5)) (.pow (.var 2) 5))) (.pow (.var 0) 10)) rfl
      omega
    have h2XQ : 2 * X ≤ Q := by
      by_cases h : 2 * X ≤ Q
      · exact h
      · have hYX : Y < X := by omega
        have hY2 : Y * Y ≤ X * Y := Int.mul_le_mul_of_nonneg_right (by omega) hY
        have hXY : X * Y < X * X := Int.mul_lt_mul_of_pos_left hYX (by omega)
        have hXQ : X * X ≤ X * Q := Int.mul_le_mul_of_nonneg_left (by omega) hX
        omega
    have h2X5 : 2 * X ^ 5 ≤ Q ^ 5 := by
      have hp5 := pow_le_pow_left_c (by omega : 0 ≤ 2 * X) h2XQ 5
      have eq : (2 * X) ^ 5 = 32 * X ^ 5 :=
        eq_of_norm env (.pow (.mul (.const 2) (.var 0)) 5) (.mul (.const 32) (.pow (.var 0) 5)) rfl
      have hX5nn : 0 ≤ X ^ 5 := pow_nonneg_c hX 5
      omega
    have hm := quad_mono_down_c (Int.mul_nonneg (Int.le_of_lt hs5) (Int.le_of_lt hQ4)) hX5 hQ5 hpoly h2X5
    have eq1 : (Q ^ 5) ^ 2 - 123 * (s ^ 5 * Q ^ 4) * Q ^ 5 + (s ^ 5 * Q ^ 4) ^ 2 =
        Q ^ 8 * (Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10) :=
      eq_of_norm env
        (.add (.sub (.pow (.pow (.var 2) 5) 2) (.mul (.mul (.const 123) (.mul (.pow (.var 3) 5) (.pow (.var 2) 4))) (.pow (.var 2) 5)))
              (.pow (.mul (.pow (.var 3) 5) (.pow (.var 2) 4)) 2))
        (.mul (.pow (.var 2) 8) (.add (.sub (.pow (.var 2) 2) (.mul (.mul (.const 123) (.pow (.var 3) 5)) (.var 2))) (.pow (.var 3) 10))) rfl
    have eq2 : 2 * Q ^ 5 - 123 * (s ^ 5 * Q ^ 4) = Q ^ 4 * (2 * Q - 123 * s ^ 5) :=
      eq_of_norm env
        (.sub (.mul (.const 2) (.pow (.var 2) 5)) (.mul (.const 123) (.mul (.pow (.var 3) 5) (.pow (.var 2) 4))))
        (.mul (.pow (.var 2) 4) (.sub (.mul (.const 2) (.var 2)) (.mul (.const 123) (.pow (.var 3) 5)))) rfl
    have h1 : 0 ≤ Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10 := by
      have : Q ^ 8 * 0 ≤ Q ^ 8 * (Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10) := by omega
      exact Int.le_of_mul_le_mul_left this hQ8
    have h2 : 123 * s ^ 5 ≤ 2 * Q := by
      have : Q ^ 4 * 0 ≤ Q ^ 4 * (2 * Q - 123 * s ^ 5) := by omega
      have hge := Int.le_of_mul_le_mul_left this hQ4
      omega
    exact ⟨h1, h2⟩
  · have hsum' : Y + X = Q := by omega
    have hfac : 0 ≤ (Y + X) ^ 2 - Y * (Y + X) - Y ^ 2 := by
      have eq : (Y + X) ^ 2 - Y * (Y + X) - Y ^ 2 = X * (X + Y) - Y * Y :=
        eq_of_norm env
          (.sub (.sub (.pow (.add (.var 1) (.var 0)) 2) (.mul (.var 1) (.add (.var 1) (.var 0)))) (.pow (.var 1) 2))
          (.sub (.mul (.var 0) (.add (.var 0) (.var 1))) (.mul (.var 1) (.var 1))) rfl
      rw [hsum] at eq
      omega
    have hmul0 := Int.mul_nonneg hfac (cert2_nonneg_c hY hX)
    have hpid := poly_case2_id_c Y X
    rw [hsum'] at hpid hmul0
    have hpoly : 0 ≤ (Q ^ 10) ^ 2 - 123 * Y ^ 10 * Q ^ 10 + (Y ^ 10) ^ 2 := by
      have eqp : (Q ^ 10) ^ 2 - 123 * Y ^ 10 * Q ^ 10 + (Y ^ 10) ^ 2 =
          Q ^ 20 - 123 * Y ^ 10 * Q ^ 10 + Y ^ 20 :=
        eq_of_norm env
          (.add (.sub (.pow (.pow (.var 2) 10) 2) (.mul (.mul (.const 123) (.pow (.var 1) 10)) (.pow (.var 2) 10))) (.pow (.pow (.var 1) 10) 2))
          (.add (.sub (.pow (.var 2) 20) (.mul (.mul (.const 123) (.pow (.var 1) 10)) (.pow (.var 2) 10))) (.pow (.var 1) 20)) rfl
      omega
    have h3Y : 3 * Y ≤ 2 * Q := case2_3Y_le_2Q_c hQ hsum (by omega)
    have h2Y10 : 2 * Y ^ 10 ≤ Q ^ 10 := by
      have hp10 := pow_le_pow_left_c (by omega : 0 ≤ 3 * Y) h3Y 10
      have eqL : (3 * Y) ^ 10 = 59049 * Y ^ 10 :=
        eq_of_norm env (.pow (.mul (.const 3) (.var 1)) 10) (.mul (.const 59049) (.pow (.var 1) 10)) rfl
      have eqR : (2 * Q) ^ 10 = 1024 * Q ^ 10 :=
        eq_of_norm env (.pow (.mul (.const 2) (.var 2)) 10) (.mul (.const 1024) (.pow (.var 2) 10)) rfl
      have hY10nn : 0 ≤ Y ^ 10 := pow_nonneg_c hY 10
      omega
    have hm := quad_mono_down_c (Int.mul_nonneg (Int.le_of_lt hs5) (Int.le_of_lt hQ9)) hY10 hQ10 hpoly h2Y10
    have eq1 : (Q ^ 10) ^ 2 - 123 * (s ^ 5 * Q ^ 9) * Q ^ 10 + (s ^ 5 * Q ^ 9) ^ 2 =
        Q ^ 18 * (Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10) :=
      eq_of_norm env
        (.add (.sub (.pow (.pow (.var 2) 10) 2) (.mul (.mul (.const 123) (.mul (.pow (.var 3) 5) (.pow (.var 2) 9))) (.pow (.var 2) 10)))
              (.pow (.mul (.pow (.var 3) 5) (.pow (.var 2) 9)) 2))
        (.mul (.pow (.var 2) 18) (.add (.sub (.pow (.var 2) 2) (.mul (.mul (.const 123) (.pow (.var 3) 5)) (.var 2))) (.pow (.var 3) 10))) rfl
    have eq2 : 2 * Q ^ 10 - 123 * (s ^ 5 * Q ^ 9) = Q ^ 9 * (2 * Q - 123 * s ^ 5) :=
      eq_of_norm env
        (.sub (.mul (.const 2) (.pow (.var 2) 10)) (.mul (.const 123) (.mul (.pow (.var 3) 5) (.pow (.var 2) 9))))
        (.mul (.pow (.var 2) 9) (.sub (.mul (.const 2) (.var 2)) (.mul (.const 123) (.pow (.var 3) 5)))) rfl
    have h1 : 0 ≤ Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10 := by
      have : Q ^ 18 * 0 ≤ Q ^ 18 * (Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10) := by omega
      exact Int.le_of_mul_le_mul_left this hQ18
    have h2 : 123 * s ^ 5 ≤ 2 * Q := by
      have : Q ^ 9 * 0 ≤ Q ^ 9 * (2 * Q - 123 * s ^ 5) := by omega
      have hge := Int.le_of_mul_le_mul_left this hQ9
      omega
    exact ⟨h1, h2⟩

private theorem lift_5th_power_aux_c (S_b t : Int) (hS : 0 < S_b) (ht : 0 < t)
    (hpow : 0 ≤ S_b ^ 10 - 123 * t ^ 5 * S_b ^ 5 + t ^ 10)
    (hlarge : 123 * t ^ 5 ≤ 2 * S_b ^ 5) :
    0 ≤ S_b ^ 2 - 3 * t * S_b + t ^ 2 ∧ 3 * t ≤ 2 * S_b := by
  let env : Nat → Int := fun | 0 => S_b | _ => t
  have h2S : 3 * t ≤ 2 * S_b := by
    by_cases h : 3 * t ≤ 2 * S_b
    · exact h
    · have hlt : 2 * S_b ≤ 3 * t := by omega
      have hp5 := pow_le_pow_left_c (by omega : 0 ≤ 2 * S_b) hlt 5
      have eqL : (2 * S_b) ^ 5 = 32 * S_b ^ 5 :=
        eq_of_norm env (.pow (.mul (.const 2) (.var 0)) 5) (.mul (.const 32) (.pow (.var 0) 5)) rfl
      have eqR : (3 * t) ^ 5 = 243 * t ^ 5 :=
        eq_of_norm env (.pow (.mul (.const 3) (.var 1)) 5) (.mul (.const 243) (.pow (.var 1) 5)) rfl
      have ht5 : 0 < t ^ 5 := pow_pos_c ht 5
      omega
  have hSt : 0 ≤ S_b - t := by omega
  have hc1pos := cert1_pos_c ht hSt
  have hpid := poly_case1_id_c t (S_b - t)
  have hts : t + (S_b - t) = S_b := by omega
  rw [hts] at hpid
  have hq : 0 ≤ S_b ^ 2 - 3 * t * S_b + t ^ 2 := by
    by_cases h : 0 ≤ S_b ^ 2 - 3 * t * S_b + t ^ 2
    · exact h
    · have hneg : S_b ^ 2 - 3 * t * S_b + t ^ 2 < 0 := by omega
      have hprod : (S_b ^ 2 - 3 * t * S_b + t ^ 2) * cert1_c t (S_b - t) < 0 :=
        Int.mul_neg_of_neg_of_pos hneg hc1pos
      omega
  exact ⟨hq, h2S⟩

private theorem pentagon_bridge_core_c (X Y Q P S_b s : Int)
    (hs : 0 < s) (hP : 0 < P) (hQ : 0 < Q) (hS : 0 < S_b)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : X + Y = 5 * Q)
    (hP2 : s ^ 5 * Q ≤ P ^ 2)
    (hX5 : 3125 * s ^ 5 * Q ^ 4 ≤ X ^ 5)
    (hY5 : 3125 * P * Q ^ 4 ≤ Y ^ 5)
    (hSb5 : 3125 * P ^ 2 ≤ S_b ^ 5) :
    0 ≤ S_b ^ 2 - 15 * s ^ 2 * S_b + 25 * s ^ 4 ∧ 15 * s ^ 2 ≤ 2 * S_b := by
  let env : Nat → Int := fun | 0 => X | 1 => Y | 2 => Q | 3 => P | 4 => S_b | _ => s
  have hX'5 : (5 * s) ^ 5 * (3125 * Q) ^ 4 ≤ (625 * X) ^ 5 := by
    have hm := Int.mul_le_mul_of_nonneg_left hX5 (by decide : (0 : Int) ≤ 625 ^ 5)
    have eqL : 625 ^ 5 * (3125 * s ^ 5 * Q ^ 4) = (5 * s) ^ 5 * (3125 * Q) ^ 4 :=
      eq_of_norm env
        (.mul (.pow (.const 625) 5) (.mul (.mul (.const 3125) (.pow (.var 5) 5)) (.pow (.var 2) 4)))
        (.mul (.pow (.mul (.const 5) (.var 5)) 5) (.pow (.mul (.const 3125) (.var 2)) 4)) rfl
    have eqR : 625 ^ 5 * X ^ 5 = (625 * X) ^ 5 :=
      eq_of_norm env (.mul (.pow (.const 625) 5) (.pow (.var 0) 5)) (.pow (.mul (.const 625) (.var 0)) 5) rfl
    omega
  have hY'10 : (5 * s) ^ 5 * (3125 * Q) ^ 9 ≤ (625 * Y) ^ 10 := by
    have hY5nn : 0 ≤ 3125 * P * Q ^ 4 :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hP)) (pow_nonneg_c (Int.le_of_lt hQ) 4)
    have hY10_raw : (3125 * P * Q ^ 4) * (3125 * P * Q ^ 4) ≤ Y ^ 5 * Y ^ 5 :=
      Int.mul_le_mul hY5 hY5 hY5nn (pow_nonneg_c hY 5)
    have hP2Q8 : (3125 : Int) ^ 2 * (s ^ 5 * Q) * Q ^ 8 ≤ (3125 * P * Q ^ 4) * (3125 * P * Q ^ 4) := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hP2 (by decide : (0 : Int) ≤ 3125 ^ 2)
      have hm2 := Int.mul_le_mul_of_nonneg_right hm1 (pow_nonneg_c (Int.le_of_lt hQ) 8)
      have eqR : 3125 ^ 2 * P ^ 2 * Q ^ 8 = (3125 * P * Q ^ 4) * (3125 * P * Q ^ 4) :=
        eq_of_norm env
          (.mul (.mul (.pow (.const 3125) 2) (.pow (.var 3) 2)) (.pow (.var 2) 8))
          (.mul (.mul (.mul (.const 3125) (.var 3)) (.pow (.var 2) 4)) (.mul (.mul (.const 3125) (.var 3)) (.pow (.var 2) 4))) rfl
      omega
    have hY10_q : (3125 : Int) ^ 2 * s ^ 5 * Q ^ 9 ≤ Y ^ 10 := by
      have eq1 : (3125 : Int) ^ 2 * (s ^ 5 * Q) * Q ^ 8 = (3125 : Int) ^ 2 * s ^ 5 * Q ^ 9 :=
        eq_of_norm env
          (.mul (.mul (.pow (.const 3125) 2) (.mul (.pow (.var 5) 5) (.var 2))) (.pow (.var 2) 8))
          (.mul (.mul (.pow (.const 3125) 2) (.pow (.var 5) 5)) (.pow (.var 2) 9)) rfl
      have eq2 : Y ^ 5 * Y ^ 5 = Y ^ 10 :=
        eq_of_norm env (.mul (.pow (.var 1) 5) (.pow (.var 1) 5)) (.pow (.var 1) 10) rfl
      omega
    have hm := Int.mul_le_mul_of_nonneg_left hY10_q (by decide : (0 : Int) ≤ 625 ^ 10)
    have eqL : 625 ^ 10 * ((3125 : Int) ^ 2 * s ^ 5 * Q ^ 9) = (5 * s) ^ 5 * (3125 * Q) ^ 9 :=
      eq_of_norm env
        (.mul (.pow (.const 625) 10) (.mul (.mul (.pow (.const 3125) 2) (.pow (.var 5) 5)) (.pow (.var 2) 9)))
        (.mul (.pow (.mul (.const 5) (.var 5)) 5) (.pow (.mul (.const 3125) (.var 2)) 9)) rfl
    have eqR : 625 ^ 10 * Y ^ 10 = (625 * Y) ^ 10 :=
      eq_of_norm env (.mul (.pow (.const 625) 10) (.pow (.var 1) 10)) (.pow (.mul (.const 625) (.var 1)) 10) rfl
    omega
  have hcore := golden_ratio_mahler_core (625 * X) (625 * Y) (3125 * Q) (5 * s)
    (by omega) (by omega) (by omega) (by omega) (by omega) hX'5 hY'10
  have hQ_quad : 0 ≤ Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10 := by
    have eq1 : (3125 * Q) ^ 2 - 123 * (5 * s) ^ 5 * (3125 * Q) + (5 * s) ^ 10 =
        3125 ^ 2 * (Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10) :=
      eq_of_norm env
        (.add (.sub (.pow (.mul (.const 3125) (.var 2)) 2) (.mul (.mul (.const 123) (.pow (.mul (.const 5) (.var 5)) 5)) (.mul (.const 3125) (.var 2))))
              (.pow (.mul (.const 5) (.var 5)) 10))
        (.mul (.pow (.const 3125) 2) (.add (.sub (.pow (.var 2) 2) (.mul (.mul (.const 123) (.pow (.var 5) 5)) (.var 2))) (.pow (.var 5) 10))) rfl
    have hm : (3125 : Int) ^ 2 * 0 ≤ 3125 ^ 2 * (Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10) := by omega
    exact Int.le_of_mul_le_mul_left hm (by decide)
  have hQ_big : 123 * s ^ 5 ≤ 2 * Q := by
    have eq2 : 2 * (3125 * Q) - 123 * (5 * s) ^ 5 = 3125 * (2 * Q - 123 * s ^ 5) :=
      eq_of_norm env
        (.sub (.mul (.const 2) (.mul (.const 3125) (.var 2))) (.mul (.const 123) (.pow (.mul (.const 5) (.var 5)) 5)))
        (.mul (.const 3125) (.sub (.mul (.const 2) (.var 2)) (.mul (.const 123) (.pow (.var 5) 5)))) rfl
    omega
  have hSb5_ge : 3125 * s ^ 5 * Q ≤ S_b ^ 5 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hP2 (by decide : (0 : Int) ≤ 3125)
    have eqL : 3125 * (s ^ 5 * Q) = 3125 * s ^ 5 * Q := (Int.mul_assoc 3125 (s ^ 5) Q).symm
    omega
  have hW0_big : 123 * (5 * s ^ 2) ^ 5 ≤ 2 * (3125 * s ^ 5 * Q) := by
    have hm := Int.mul_le_mul_of_nonneg_left hQ_big
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 3125) (pow_nonneg_c (Int.le_of_lt hs) 5))
    have eqL : 3125 * s ^ 5 * (123 * s ^ 5) = 123 * (5 * s ^ 2) ^ 5 :=
      eq_of_norm env
        (.mul (.mul (.const 3125) (.pow (.var 5) 5)) (.mul (.const 123) (.pow (.var 5) 5)))
        (.mul (.const 123) (.pow (.mul (.const 5) (.pow (.var 5) 2)) 5)) rfl
    have eqR : 3125 * s ^ 5 * (2 * Q) = 2 * (3125 * s ^ 5 * Q) :=
      eq_of_norm env
        (.mul (.mul (.const 3125) (.pow (.var 5) 5)) (.mul (.const 2) (.var 2)))
        (.mul (.const 2) (.mul (.mul (.const 3125) (.pow (.var 5) 5)) (.var 2))) rfl
    omega
  have hW0_quad : 0 ≤ (3125 * s ^ 5 * Q) ^ 2 - 123 * (5 * s ^ 2) ^ 5 * (3125 * s ^ 5 * Q) + ((5 * s ^ 2) ^ 5) ^ 2 := by
    have hm := Int.mul_le_mul_of_nonneg_left hQ_quad
      (pow_nonneg_c (Int.mul_nonneg (by decide : (0 : Int) ≤ 3125) (pow_nonneg_c (Int.le_of_lt hs) 5)) 2)
    have eq : (3125 * s ^ 5) ^ 2 * (Q ^ 2 - 123 * s ^ 5 * Q + s ^ 10) =
        (3125 * s ^ 5 * Q) ^ 2 - 123 * (5 * s ^ 2) ^ 5 * (3125 * s ^ 5 * Q) + ((5 * s ^ 2) ^ 5) ^ 2 :=
      eq_of_norm env
        (.mul (.pow (.mul (.const 3125) (.pow (.var 5) 5)) 2) (.add (.sub (.pow (.var 2) 2) (.mul (.mul (.const 123) (.pow (.var 5) 5)) (.var 2))) (.pow (.var 5) 10)))
        (.add (.sub (.pow (.mul (.mul (.const 3125) (.pow (.var 5) 5)) (.var 2)) 2)
                    (.mul (.mul (.const 123) (.pow (.mul (.const 5) (.pow (.var 5) 2)) 5)) (.mul (.mul (.const 3125) (.pow (.var 5) 5)) (.var 2))))
              (.pow (.pow (.mul (.const 5) (.pow (.var 5) 2)) 5) 2)) rfl
    omega
  have hSb5_quad : 0 ≤ S_b ^ 10 - 123 * (5 * s ^ 2) ^ 5 * S_b ^ 5 + (5 * s ^ 2) ^ 10 := by
    have eqSb : S_b ^ 10 = (S_b ^ 5) ^ 2 := eq_of_norm (fun _ => S_b) (.pow (.var 0) 10) (.pow (.pow (.var 0) 5) 2) rfl
    have eqT10 : (5 * s ^ 2) ^ 10 = ((5 * s ^ 2) ^ 5) ^ 2 :=
      eq_of_norm (fun _ => 5 * s ^ 2) (.pow (.var 0) 10) (.pow (.pow (.var 0) 5) 2) rfl
    have hdiff : ((S_b ^ 5) ^ 2 - 123 * (5 * s ^ 2) ^ 5 * S_b ^ 5 + ((5 * s ^ 2) ^ 5) ^ 2) -
        ((3125 * s ^ 5 * Q) ^ 2 - 123 * (5 * s ^ 2) ^ 5 * (3125 * s ^ 5 * Q) + ((5 * s ^ 2) ^ 5) ^ 2) =
        (S_b ^ 5 - 3125 * s ^ 5 * Q) * (S_b ^ 5 + 3125 * s ^ 5 * Q - 123 * (5 * s ^ 2) ^ 5) :=
      eq_of_norm (fun | 0 => S_b ^ 5 | 1 => 3125 * s ^ 5 * Q | _ => (5 * s ^ 2) ^ 5)
        (.sub (.add (.sub (.pow (.var 0) 2) (.mul (.mul (.const 123) (.var 2)) (.var 0))) (.pow (.var 2) 2))
              (.add (.sub (.pow (.var 1) 2) (.mul (.mul (.const 123) (.var 2)) (.var 1))) (.pow (.var 2) 2)))
        (.mul (.sub (.var 0) (.var 1)) (.sub (.add (.var 0) (.var 1)) (.mul (.const 123) (.var 2)))) rfl
    have hprod := Int.mul_nonneg (by omega : 0 ≤ S_b ^ 5 - 3125 * s ^ 5 * Q)
      (by omega : 0 ≤ S_b ^ 5 + 3125 * s ^ 5 * Q - 123 * (5 * s ^ 2) ^ 5)
    omega
  have hlift := lift_5th_power_aux_c S_b (5 * s ^ 2) hS (Int.mul_pos (by decide) (pow_pos_c hs 2)) hSb5_quad (by omega)
  have eqq : S_b ^ 2 - 3 * (5 * s ^ 2) * S_b + (5 * s ^ 2) ^ 2 = S_b ^ 2 - 15 * s ^ 2 * S_b + 25 * s ^ 4 :=
    eq_of_norm env
      (.add (.sub (.pow (.var 4) 2) (.mul (.mul (.const 3) (.mul (.const 5) (.pow (.var 5) 2))) (.var 4))) (.pow (.mul (.const 5) (.pow (.var 5) 2)) 2))
      (.add (.sub (.pow (.var 4) 2) (.mul (.mul (.const 15) (.pow (.var 5) 2)) (.var 4))) (.mul (.const 25) (.pow (.var 5) 4))) rfl
  have eq2 : 3 * (5 * s ^ 2) = 15 * s ^ 2 :=
    eq_of_norm env (.mul (.const 3) (.mul (.const 5) (.pow (.var 5) 2))) (.mul (.const 15) (.pow (.var 5) 2)) rfl
  have h1 := hlift.1
  have h2 := hlift.2
  exact ⟨by omega, by omega⟩

private theorem mahler_sum_id_c (s b0 b1 b2 b3 b4 : Int) :
    (s * ((s + b1) * (s + b2) * (s + b3) * (s + b4)) +
     s * ((s + b0) * (s + b2) * (s + b3) * (s + b4)) +
     s * ((s + b0) * (s + b1) * (s + b3) * (s + b4)) +
     s * ((s + b0) * (s + b1) * (s + b2) * (s + b4)) +
     s * ((s + b0) * (s + b1) * (s + b2) * (s + b3))) +
    (b0 * ((s + b1) * (s + b2) * (s + b3) * (s + b4)) +
     b1 * ((s + b0) * (s + b2) * (s + b3) * (s + b4)) +
     b2 * ((s + b0) * (s + b1) * (s + b3) * (s + b4)) +
     b3 * ((s + b0) * (s + b1) * (s + b2) * (s + b4)) +
     b4 * ((s + b0) * (s + b1) * (s + b2) * (s + b3))) =
    5 * ((s + b0) * (s + b1) * (s + b2) * (s + b3) * (s + b4)) := by
  let q0 := s + b0; let q1 := s + b1; let q2 := s + b2; let q3 := s + b3; let q4 := s + b4
  have h0 : s * (q1 * q2 * q3 * q4) + b0 * (q1 * q2 * q3 * q4) = q0 * q1 * q2 * q3 * q4 := by
    rw [← Int.add_mul]; simp only [q0, Int.mul_assoc]
  have h1 : s * (q0 * q2 * q3 * q4) + b1 * (q0 * q2 * q3 * q4) = q0 * q1 * q2 * q3 * q4 := by
    rw [← Int.add_mul]
    let env : Nat → Int := fun | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3 | _ => q4
    exact eq_of_norm env
      (.mul (.var 1) (.mul (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.var 4)))
      (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) rfl
  have h2 : s * (q0 * q1 * q3 * q4) + b2 * (q0 * q1 * q3 * q4) = q0 * q1 * q2 * q3 * q4 := by
    rw [← Int.add_mul]
    let env : Nat → Int := fun | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3 | _ => q4
    exact eq_of_norm env
      (.mul (.var 2) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 4)))
      (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) rfl
  have h3 : s * (q0 * q1 * q2 * q4) + b3 * (q0 * q1 * q2 * q4) = q0 * q1 * q2 * q3 * q4 := by
    rw [← Int.add_mul]
    let env : Nat → Int := fun | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3 | _ => q4
    exact eq_of_norm env
      (.mul (.var 3) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 4)))
      (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) rfl
  have h4 : s * (q0 * q1 * q2 * q3) + b4 * (q0 * q1 * q2 * q3) = q0 * q1 * q2 * q3 * q4 := by
    rw [← Int.add_mul]
    let env : Nat → Int := fun | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3 | _ => q4
    exact eq_of_norm env
      (.mul (.var 4) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)))
      (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) rfl
  change (s * (q1 * q2 * q3 * q4) + s * (q0 * q2 * q3 * q4) + s * (q0 * q1 * q3 * q4) +
          s * (q0 * q1 * q2 * q4) + s * (q0 * q1 * q2 * q3)) +
         (b0 * (q1 * q2 * q3 * q4) + b1 * (q0 * q2 * q3 * q4) + b2 * (q0 * q1 * q3 * q4) +
          b3 * (q0 * q1 * q2 * q4) + b4 * (q0 * q1 * q2 * q3)) =
         5 * (q0 * q1 * q2 * q3 * q4)
  omega

private def eProd5CofSL : E :=
  let vs : E := .var 0; let v0 : E := .var 1; let v1 : E := .var 2
  let v2 : E := .var 3; let v3 : E := .var 4; let v4 : E := .var 5
  .mul (.const 3125)
    (.mul (.mul (.mul (.mul
      (.mul vs (.mul (.mul (.mul v1 v2) v3) v4))
      (.mul vs (.mul (.mul (.mul v0 v2) v3) v4)))
      (.mul vs (.mul (.mul (.mul v0 v1) v3) v4)))
      (.mul vs (.mul (.mul (.mul v0 v1) v2) v4)))
      (.mul vs (.mul (.mul (.mul v0 v1) v2) v3)))

private def eProd5CofSR : E :=
  let vs : E := .var 0; let v0 : E := .var 1; let v1 : E := .var 2
  let v2 : E := .var 3; let v3 : E := .var 4; let v4 : E := .var 5
  .mul (.mul (.const 3125) (.pow vs 5)) (.pow (.mul (.mul (.mul (.mul v0 v1) v2) v3) v4) 4)

private theorem normProd5CofS : normExpr eProd5CofSL = normExpr eProd5CofSR := rfl

private theorem prod5_cof_s_id_c (s q0 q1 q2 q3 q4 : Int) :
    3125 * (s * (q1 * q2 * q3 * q4) * (s * (q0 * q2 * q3 * q4)) *
      (s * (q0 * q1 * q3 * q4)) * (s * (q0 * q1 * q2 * q4)) *
      (s * (q0 * q1 * q2 * q3))) =
    3125 * s ^ 5 * (q0 * q1 * q2 * q3 * q4) ^ 4 :=
  eq_of_norm (fun | 0 => s | 1 => q0 | 2 => q1 | 3 => q2 | 4 => q3 | _ => q4)
    eProd5CofSL eProd5CofSR normProd5CofS

private def eProd5CofBL : E :=
  let b0e : E := .var 0; let b1e : E := .var 1; let b2e : E := .var 2; let b3e : E := .var 3; let b4e : E := .var 4
  let q0e : E := .var 5; let q1e : E := .var 6; let q2e : E := .var 7; let q3e : E := .var 8; let q4e : E := .var 9
  .mul (.const 3125)
    (.mul (.mul (.mul (.mul
      (.mul b0e (.mul (.mul (.mul q1e q2e) q3e) q4e))
      (.mul b1e (.mul (.mul (.mul q0e q2e) q3e) q4e)))
      (.mul b2e (.mul (.mul (.mul q0e q1e) q3e) q4e)))
      (.mul b3e (.mul (.mul (.mul q0e q1e) q2e) q4e)))
      (.mul b4e (.mul (.mul (.mul q0e q1e) q2e) q3e)))

private def eProd5CofBR : E :=
  let b0e : E := .var 0; let b1e : E := .var 1; let b2e : E := .var 2; let b3e : E := .var 3; let b4e : E := .var 4
  let q0e : E := .var 5; let q1e : E := .var 6; let q2e : E := .var 7; let q3e : E := .var 8; let q4e : E := .var 9
  .mul (.mul (.const 3125) (.mul (.mul (.mul (.mul b0e b1e) b2e) b3e) b4e))
        (.pow (.mul (.mul (.mul (.mul q0e q1e) q2e) q3e) q4e) 4)

private theorem normProd5CofB : normExpr eProd5CofBL = normExpr eProd5CofBR := rfl

private theorem prod5_cof_b_id_c (b0 b1 b2 b3 b4 q0 q1 q2 q3 q4 : Int) :
    3125 * (b0 * (q1 * q2 * q3 * q4) * (b1 * (q0 * q2 * q3 * q4)) *
      (b2 * (q0 * q1 * q3 * q4)) * (b3 * (q0 * q1 * q2 * q4)) *
      (b4 * (q0 * q1 * q2 * q3))) =
    3125 * (b0 * b1 * b2 * b3 * b4) * (q0 * q1 * q2 * q3 * q4) ^ 4 :=
  eq_of_norm
    (fun
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4
      | 5 => q0 | 6 => q1 | 7 => q2 | 8 => q3 | _ => q4)
    eProd5CofBL eProd5CofBR normProd5CofB

private theorem prod5_sq_id_c (b0 b1 b2 b3 b4 : Int) :
    b0 ^ 2 * b1 ^ 2 * b2 ^ 2 * b3 ^ 2 * b4 ^ 2 = (b0 * b1 * b2 * b3 * b4) ^ 2 := by
  let env : Nat → Int := fun | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
  exact eq_of_norm env
    (.mul (.mul (.mul (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)) (.pow (.var 2) 2)) (.pow (.var 3) 2)) (.pow (.var 4) 2))
    (.pow (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) 2) rfl

theorem plucker_pentagon_5cycle_golden_bound
    (b0 b1 b2 b3 b4 s : Int)
    (hs : 0 < s)
    (hb0 : 0 < b0) (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3 : 0 < b3) (hb4 : 0 < b4)
    (h01 : s * s + s * b3 ≤ b0 * b1)
    (h12 : s * s + s * b4 ≤ b1 * b2)
    (h23 : s * s + s * b0 ≤ b2 * b3)
    (h34 : s * s + s * b1 ≤ b3 * b4)
    (h40 : s * s + s * b2 ≤ b4 * b0) :
    0 ≤ (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) ^ 2 -
        15 * s ^ 2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) + 25 * s ^ 4 ∧
    15 * s ^ 2 ≤ 2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) := by
  have hPpos : 0 < b0 * b1 * b2 * b3 * b4 :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hb0 hb1) hb2) hb3) hb4
  have hq0 : 0 < s + b0 := by omega
  have hq1 : 0 < s + b1 := by omega
  have hq2 : 0 < s + b2 := by omega
  have hq3 : 0 < s + b3 := by omega
  have hq4 : 0 < s + b4 := by omega
  have hQpos : 0 < (s + b0) * (s + b1) * (s + b2) * (s + b3) * (s + b4) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hq0 hq1) hq2) hq3) hq4
  have hm0 : s * (s + b3) ≤ b0 * b1 := by rw [Int.mul_add]; exact h01
  have hm1 : s * (s + b4) ≤ b1 * b2 := by rw [Int.mul_add]; exact h12
  have hm2 : s * (s + b0) ≤ b2 * b3 := by rw [Int.mul_add]; exact h23
  have hm3 : s * (s + b1) ≤ b3 * b4 := by rw [Int.mul_add]; exact h34
  have hm4 : s * (s + b2) ≤ b4 * b0 := by rw [Int.mul_add]; exact h40
  have p01 := Int.mul_le_mul hm0 hm1 (Int.le_of_lt (Int.mul_pos hs hq4)) (Int.le_of_lt (Int.mul_pos hb0 hb1))
  have p012 := Int.mul_le_mul p01 hm2 (Int.le_of_lt (Int.mul_pos hs hq0))
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hb0 hb1) (Int.mul_pos hb1 hb2)))
  have p0123 := Int.mul_le_mul p012 hm3 (Int.le_of_lt (Int.mul_pos hs hq1))
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos hb0 hb1) (Int.mul_pos hb1 hb2)) (Int.mul_pos hb2 hb3)))
  have p01234 := Int.mul_le_mul p0123 hm4 (Int.le_of_lt (Int.mul_pos hs hq2))
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hb0 hb1) (Int.mul_pos hb1 hb2)) (Int.mul_pos hb2 hb3)) (Int.mul_pos hb3 hb4)))
  have hP2_ge : s ^ 5 * ((s + b0) * (s + b1) * (s + b2) * (s + b3) * (s + b4)) ≤ (b0 * b1 * b2 * b3 * b4) ^ 2 := by
    let envQ : Nat → Int := fun | 0 => s | 1 => s + b0 | 2 => s + b1 | 3 => s + b2 | 4 => s + b3 | _ => s + b4
    have eqL : s * (s + b3) * (s * (s + b4)) * (s * (s + b0)) * (s * (s + b1)) * (s * (s + b2)) =
        s ^ 5 * ((s + b0) * (s + b1) * (s + b2) * (s + b3) * (s + b4)) :=
      eq_of_norm envQ
        (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 4)) (.mul (.var 0) (.var 5))) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.var 3)))
        (.mul (.pow (.var 0) 5) (.mul (.mul (.mul (.mul (.var 1) (.var 2)) (.var 3)) (.var 4)) (.var 5))) rfl
    let envB : Nat → Int := fun | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
    have eqR : b0 * b1 * (b1 * b2) * (b2 * b3) * (b3 * b4) * (b4 * b0) = (b0 * b1 * b2 * b3 * b4) ^ 2 :=
      eq_of_norm envB
        (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.var 3))) (.mul (.var 3) (.var 4))) (.mul (.var 4) (.var 0)))
        (.pow (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) 2) rfl
    omega
  have hc0 : 0 ≤ (s + b1) * (s + b2) * (s + b3) * (s + b4) :=
    mul4_nonneg_c (Int.le_of_lt hq1) (Int.le_of_lt hq2) (Int.le_of_lt hq3) (Int.le_of_lt hq4)
  have hc1 : 0 ≤ (s + b0) * (s + b2) * (s + b3) * (s + b4) :=
    mul4_nonneg_c (Int.le_of_lt hq0) (Int.le_of_lt hq2) (Int.le_of_lt hq3) (Int.le_of_lt hq4)
  have hc2 : 0 ≤ (s + b0) * (s + b1) * (s + b3) * (s + b4) :=
    mul4_nonneg_c (Int.le_of_lt hq0) (Int.le_of_lt hq1) (Int.le_of_lt hq3) (Int.le_of_lt hq4)
  have hc3 : 0 ≤ (s + b0) * (s + b1) * (s + b2) * (s + b4) :=
    mul4_nonneg_c (Int.le_of_lt hq0) (Int.le_of_lt hq1) (Int.le_of_lt hq2) (Int.le_of_lt hq4)
  have hc4 : 0 ≤ (s + b0) * (s + b1) * (s + b2) * (s + b3) :=
    mul4_nonneg_c (Int.le_of_lt hq0) (Int.le_of_lt hq1) (Int.le_of_lt hq2) (Int.le_of_lt hq3)
  have hamX := am_gm_5
    (s * ((s + b1) * (s + b2) * (s + b3) * (s + b4)))
    (s * ((s + b0) * (s + b2) * (s + b3) * (s + b4)))
    (s * ((s + b0) * (s + b1) * (s + b3) * (s + b4)))
    (s * ((s + b0) * (s + b1) * (s + b2) * (s + b4)))
    (s * ((s + b0) * (s + b1) * (s + b2) * (s + b3)))
    (Int.mul_nonneg (Int.le_of_lt hs) hc0) (Int.mul_nonneg (Int.le_of_lt hs) hc1)
    (Int.mul_nonneg (Int.le_of_lt hs) hc2) (Int.mul_nonneg (Int.le_of_lt hs) hc3)
    (Int.mul_nonneg (Int.le_of_lt hs) hc4)
  have hamY := am_gm_5
    (b0 * ((s + b1) * (s + b2) * (s + b3) * (s + b4)))
    (b1 * ((s + b0) * (s + b2) * (s + b3) * (s + b4)))
    (b2 * ((s + b0) * (s + b1) * (s + b3) * (s + b4)))
    (b3 * ((s + b0) * (s + b1) * (s + b2) * (s + b4)))
    (b4 * ((s + b0) * (s + b1) * (s + b2) * (s + b3)))
    (Int.mul_nonneg (Int.le_of_lt hb0) hc0) (Int.mul_nonneg (Int.le_of_lt hb1) hc1)
    (Int.mul_nonneg (Int.le_of_lt hb2) hc2) (Int.mul_nonneg (Int.le_of_lt hb3) hc3)
    (Int.mul_nonneg (Int.le_of_lt hb4) hc4)
  have hamS := am_gm_5 (b0 ^ 2) (b1 ^ 2) (b2 ^ 2) (b3 ^ 2) (b4 ^ 2)
    (pow_nonneg_c (Int.le_of_lt hb0) 2) (pow_nonneg_c (Int.le_of_lt hb1) 2)
    (pow_nonneg_c (Int.le_of_lt hb2) 2) (pow_nonneg_c (Int.le_of_lt hb3) 2)
    (pow_nonneg_c (Int.le_of_lt hb4) 2)
  have hXnn : 0 ≤ s * ((s + b1) * (s + b2) * (s + b3) * (s + b4)) +
      s * ((s + b0) * (s + b2) * (s + b3) * (s + b4)) +
      s * ((s + b0) * (s + b1) * (s + b3) * (s + b4)) +
      s * ((s + b0) * (s + b1) * (s + b2) * (s + b4)) +
      s * ((s + b0) * (s + b1) * (s + b2) * (s + b3)) := by
    have a0 := Int.mul_nonneg (Int.le_of_lt hs) hc0
    have a1 := Int.mul_nonneg (Int.le_of_lt hs) hc1
    have a2 := Int.mul_nonneg (Int.le_of_lt hs) hc2
    have a3 := Int.mul_nonneg (Int.le_of_lt hs) hc3
    have a4 := Int.mul_nonneg (Int.le_of_lt hs) hc4
    omega
  have hYnn : 0 ≤ b0 * ((s + b1) * (s + b2) * (s + b3) * (s + b4)) +
      b1 * ((s + b0) * (s + b2) * (s + b3) * (s + b4)) +
      b2 * ((s + b0) * (s + b1) * (s + b3) * (s + b4)) +
      b3 * ((s + b0) * (s + b1) * (s + b2) * (s + b4)) +
      b4 * ((s + b0) * (s + b1) * (s + b2) * (s + b3)) := by
    have a0 := Int.mul_nonneg (Int.le_of_lt hb0) hc0
    have a1 := Int.mul_nonneg (Int.le_of_lt hb1) hc1
    have a2 := Int.mul_nonneg (Int.le_of_lt hb2) hc2
    have a3 := Int.mul_nonneg (Int.le_of_lt hb3) hc3
    have a4 := Int.mul_nonneg (Int.le_of_lt hb4) hc4
    omega
  have hXY := mahler_sum_id_c s b0 b1 b2 b3 b4
  have eqX := prod5_cof_s_id_c s (s + b0) (s + b1) (s + b2) (s + b3) (s + b4)
  have eqY := prod5_cof_b_id_c b0 b1 b2 b3 b4 (s + b0) (s + b1) (s + b2) (s + b3) (s + b4)
  have eqS := prod5_sq_id_c b0 b1 b2 b3 b4
  rw [eqX] at hamX
  rw [eqY] at hamY
  rw [eqS] at hamS
  have hSb_pos : 0 < b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 := by
    have a0 := pow_pos_c hb0 2
    have a1 := pow_nonneg_c (Int.le_of_lt hb1) 2
    have a2 := pow_nonneg_c (Int.le_of_lt hb2) 2
    have a3 := pow_nonneg_c (Int.le_of_lt hb3) 2
    have a4 := pow_nonneg_c (Int.le_of_lt hb4) 2
    omega
  exact pentagon_bridge_core_c _ _ _ _ _ s hs hPpos hQpos hSb_pos hXnn hYnn hXY hP2_ge hamX hamY hamS

private theorem int_sq_eq_one {x : Int} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  by_cases h1 : x = 1
  · exact Or.inl h1
  · by_cases hm1 : x = -1
    · exact Or.inr hm1
    · by_cases h0 : x = 0
      · subst h0; omega
      · by_cases hpos : 2 ≤ x
        · have : 4 ≤ x * x := Int.mul_le_mul hpos hpos (by decide) (by omega)
          omega
        · have hneg : x ≤ -2 := by omega
          have h2 : 2 ≤ -x := by omega
          have h4 : 4 ≤ (-x) * (-x) := Int.mul_le_mul h2 h2 (by decide) (by omega)
          have eq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          omega

private abbrev Col3 := Int × Int × Int
private abbrev Col4 := Int × Int × Int × Int

private def smul3 (k : Int) (v : Col3) : Col3 := (k * v.1, k * v.2.1, k * v.2.2)
private def sub3 (u v : Col3) : Col3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

private def det2C (a00 a01 a10 a11 : Int) : Int :=
  a00 * a11 - a01 * a10

private def det3C (c0 c1 c2 : Col3) : Int :=
  c0.1 * det2C c1.2.1 c2.2.1 c1.2.2 c2.2.2 -
  c1.1 * det2C c0.2.1 c2.2.1 c0.2.2 c2.2.2 +
  c2.1 * det2C c0.2.1 c1.2.1 c0.2.2 c1.2.2

private def eDet2M (a00 a01 a10 a11 : E) : E :=
  .sub (.mul a00 a11) (.mul a01 a10)

private def eDet3M (a00 a01 a02 a10 a11 a12 a20 a21 a22 : E) : E :=
  .add (.sub (.mul a00 (eDet2M a11 a12 a21 a22))
             (.mul a01 (eDet2M a10 a12 a20 a22)))
       (.mul a02 (eDet2M a10 a11 a20 a21))

private theorem det3C_swap01 (a b c : Col3) : det3C a b c = -det3C b a c := by
  let env : Nat → Int := fun
    | 0 => a.1 | 1 => a.2.1 | 2 => a.2.2
    | 3 => b.1 | 4 => b.2.1 | 5 => b.2.2
    | 6 => c.1 | 7 => c.2.1 | _ => c.2.2
  exact eq_of_norm env
    (eDet3M (.var 0) (.var 3) (.var 6) (.var 1) (.var 4) (.var 7) (.var 2) (.var 5) (.var 8))
    (.neg (eDet3M (.var 3) (.var 0) (.var 6) (.var 4) (.var 1) (.var 7) (.var 5) (.var 2) (.var 8))) rfl

private theorem det3C_swap12 (a b c : Col3) : det3C a b c = -det3C a c b := by
  let env : Nat → Int := fun
    | 0 => a.1 | 1 => a.2.1 | 2 => a.2.2
    | 3 => b.1 | 4 => b.2.1 | 5 => b.2.2
    | 6 => c.1 | 7 => c.2.1 | _ => c.2.2
  exact eq_of_norm env
    (eDet3M (.var 0) (.var 3) (.var 6) (.var 1) (.var 4) (.var 7) (.var 2) (.var 5) (.var 8))
    (.neg (eDet3M (.var 0) (.var 6) (.var 3) (.var 1) (.var 7) (.var 4) (.var 2) (.var 8) (.var 5))) rfl

private theorem det3C_dup01 (u c : Col3) : det3C u u c = 0 := by
  have h := det3C_swap01 u u c
  omega

private theorem det3C_dup12 (a u : Col3) : det3C a u u = 0 := by
  have h := det3C_swap12 a u u
  omega

private theorem det3C_dup02 (u b : Col3) : det3C u b u = 0 := by
  rw [det3C_swap12, det3C_dup01]
  rfl

private theorem det3C_lin0 (s t : Int) (u v b c : Col3) :
    det3C (sub3 (smul3 s u) (smul3 t v)) b c = s * det3C u b c - t * det3C v b c := by
  let env : Nat → Int := fun
    | 0 => s | 1 => t
    | 2 => u.1 | 3 => u.2.1 | 4 => u.2.2
    | 5 => v.1 | 6 => v.2.1 | 7 => v.2.2
    | 8 => b.1 | 9 => b.2.1 | 10 => b.2.2
    | 11 => c.1 | 12 => c.2.1 | _ => c.2.2
  let w0 : E := .sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 5))
  let w1 : E := .sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 6))
  let w2 : E := .sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 7))
  exact eq_of_norm env
    (eDet3M w0 (.var 8) (.var 11) w1 (.var 9) (.var 12) w2 (.var 10) (.var 13))
    (.sub (.mul (.var 0) (eDet3M (.var 2) (.var 8) (.var 11) (.var 3) (.var 9) (.var 12) (.var 4) (.var 10) (.var 13)))
          (.mul (.var 1) (eDet3M (.var 5) (.var 8) (.var 11) (.var 6) (.var 9) (.var 12) (.var 7) (.var 10) (.var 13)))) rfl

private theorem det3C_lin1 (s t : Int) (a u v c : Col3) :
    det3C a (sub3 (smul3 s u) (smul3 t v)) c = s * det3C a u c - t * det3C a v c := by
  rw [det3C_swap01, det3C_lin0, det3C_swap01 u a c, det3C_swap01 v a c]
  rw [Int.mul_neg, Int.mul_neg]
  omega

private theorem det3C_lin2 (s t : Int) (a b u v : Col3) :
    det3C a b (sub3 (smul3 s u) (smul3 t v)) = s * det3C a b u - t * det3C a b v := by
  rw [det3C_swap12, det3C_lin1, det3C_swap12 a u b, det3C_swap12 a v b]
  rw [Int.mul_neg, Int.mul_neg]
  omega

private theorem bareiss_3 (a00 a01 a02 a03 : Int) (c0 c1 c2 c3 : Col3) :
    det3C (sub3 (smul3 a00 c1) (smul3 a01 c0))
          (sub3 (smul3 a00 c2) (smul3 a02 c0))
          (sub3 (smul3 a00 c3) (smul3 a03 c0)) =
      a00 * a00 * (a00 * det3C c1 c2 c3 - a01 * det3C c0 c2 c3 + a02 * det3C c0 c1 c3 - a03 * det3C c0 c1 c2) := by
  rw [det3C_lin0, det3C_lin1, det3C_lin1, det3C_lin2, det3C_lin2, det3C_lin2, det3C_lin2]
  rw [det3C_dup01, det3C_dup02, det3C_dup12, det3C_dup01]
  rw [det3C_swap01 c1 c0 c3, det3C_swap12 c1 c2 c0, det3C_swap01 c1 c0 c2]
  let env : Nat → Int := fun
    | 0 => a00 | 1 => a01 | 2 => a02 | 3 => a03
    | 4 => det3C c1 c2 c3 | 5 => det3C c0 c2 c3 | 6 => det3C c0 c1 c3 | _ => det3C c0 c1 c2
  let k0 : E := .var 0; let k1 : E := .var 1; let k2 : E := .var 2; let k3 : E := .var 3
  let d0 : E := .var 4; let d1 : E := .var 5; let d2 : E := .var 6; let d3 : E := .var 7
  let z : E := .const 0
  exact eq_of_norm env
    (.sub
      (.mul k0 (.sub (.mul k0 (.sub (.mul k0 d0) (.mul k3 (.neg (.neg d3)))))
                     (.mul k2 (.sub (.mul k0 (.neg d2)) (.mul k3 z)))))
      (.mul k1 (.sub (.mul k0 (.sub (.mul k0 d1) (.mul k3 z)))
                     (.mul k2 (.sub (.mul k0 z) (.mul k3 z))))))
    (.mul (.mul k0 k0) (.sub (.add (.sub (.mul k0 d0) (.mul k1 d1)) (.mul k2 d2)) (.mul k3 d3))) rfl

private def smul4 (k : Int) (v : Col4) : Col4 := (k * v.1, k * v.2.1, k * v.2.2.1, k * v.2.2.2)
private def sub4 (u v : Col4) : Col4 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2)
private def tail4 (v : Col4) : Col3 := (v.2.1, v.2.2.1, v.2.2.2)

private def det4C (c0 c1 c2 c3 : Col4) : Int :=
  c0.1 * det3C (tail4 c1) (tail4 c2) (tail4 c3) -
  c1.1 * det3C (tail4 c0) (tail4 c2) (tail4 c3) +
  c2.1 * det3C (tail4 c0) (tail4 c1) (tail4 c3) -
  c3.1 * det3C (tail4 c0) (tail4 c1) (tail4 c2)

private theorem det4C_eq (c0 c1 c2 c3 : Col4) :
    det4C c0 c1 c2 c3 =
      c0.1 * det3C (tail4 c1) (tail4 c2) (tail4 c3) -
      c1.1 * det3C (tail4 c0) (tail4 c2) (tail4 c3) +
      c2.1 * det3C (tail4 c0) (tail4 c1) (tail4 c3) -
      c3.1 * det3C (tail4 c0) (tail4 c1) (tail4 c2) := rfl

private theorem det4C_swap01 (c0 c1 c2 c3 : Col4) : det4C c0 c1 c2 c3 = -det4C c1 c0 c2 c3 := by
  rw [det4C_eq, det4C_eq]
  rw [det3C_swap01 (tail4 c1) (tail4 c0) (tail4 c3), det3C_swap01 (tail4 c1) (tail4 c0) (tail4 c2)]
  rw [Int.mul_neg, Int.mul_neg]
  omega

private theorem det4C_swap12 (c0 c1 c2 c3 : Col4) : det4C c0 c1 c2 c3 = -det4C c0 c2 c1 c3 := by
  rw [det4C_eq, det4C_eq]
  rw [det3C_swap01 (tail4 c2) (tail4 c1) (tail4 c3), det3C_swap12 (tail4 c0) (tail4 c2) (tail4 c1)]
  rw [Int.mul_neg, Int.mul_neg]
  omega

private theorem det4C_swap23 (c0 c1 c2 c3 : Col4) : det4C c0 c1 c2 c3 = -det4C c0 c1 c3 c2 := by
  rw [det4C_eq, det4C_eq]
  rw [det3C_swap12 (tail4 c1) (tail4 c3) (tail4 c2), det3C_swap12 (tail4 c0) (tail4 c3) (tail4 c2)]
  rw [Int.mul_neg, Int.mul_neg]
  omega

private theorem det4C_dup01 (u c2 c3 : Col4) : det4C u u c2 c3 = 0 := by
  have h := det4C_swap01 u u c2 c3
  omega

private theorem det4C_dup12 (c0 u c3 : Col4) : det4C c0 u u c3 = 0 := by
  have h := det4C_swap12 c0 u u c3
  omega

private theorem det4C_dup23 (c0 c1 u : Col4) : det4C c0 c1 u u = 0 := by
  have h := det4C_swap23 c0 c1 u u
  omega

private theorem det4C_dup02 (u c1 c3 : Col4) : det4C u c1 u c3 = 0 := by
  rw [det4C_swap12, det4C_dup01]
  rfl

private theorem det4C_dup03 (u c1 c2 : Col4) : det4C u c1 c2 u = 0 := by
  rw [det4C_swap23, det4C_dup02]
  rfl

private theorem det4C_dup13 (c0 u c2 : Col4) : det4C c0 u c2 u = 0 := by
  rw [det4C_swap23, det4C_dup12]
  rfl

private theorem det4C_lin0 (s t : Int) (u v c1 c2 c3 : Col4) :
    det4C (sub4 (smul4 s u) (smul4 t v)) c1 c2 c3 = s * det4C u c1 c2 c3 - t * det4C v c1 c2 c3 := by
  rw [det4C_eq, det4C_eq, det4C_eq]
  change (s * u.1 - t * v.1) * det3C (tail4 c1) (tail4 c2) (tail4 c3) -
      c1.1 * det3C (sub3 (smul3 s (tail4 u)) (smul3 t (tail4 v))) (tail4 c2) (tail4 c3) +
      c2.1 * det3C (sub3 (smul3 s (tail4 u)) (smul3 t (tail4 v))) (tail4 c1) (tail4 c3) -
      c3.1 * det3C (sub3 (smul3 s (tail4 u)) (smul3 t (tail4 v))) (tail4 c1) (tail4 c2) = _
  rw [det3C_lin0, det3C_lin0, det3C_lin0]
  let env : Nat → Int := fun
    | 0 => s | 1 => t | 2 => u.1 | 3 => v.1
    | 4 => c1.1 | 5 => c2.1 | 6 => c3.1
    | 7 => det3C (tail4 c1) (tail4 c2) (tail4 c3)
    | 8 => det3C (tail4 u) (tail4 c2) (tail4 c3) | 9 => det3C (tail4 v) (tail4 c2) (tail4 c3)
    | 10 => det3C (tail4 u) (tail4 c1) (tail4 c3) | 11 => det3C (tail4 v) (tail4 c1) (tail4 c3)
    | 12 => det3C (tail4 u) (tail4 c1) (tail4 c2) | _ => det3C (tail4 v) (tail4 c1) (tail4 c2)
  exact eq_of_norm env
    (.sub (.add (.sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 7))
                      (.mul (.var 4) (.sub (.mul (.var 0) (.var 8)) (.mul (.var 1) (.var 9)))))
                (.mul (.var 5) (.sub (.mul (.var 0) (.var 10)) (.mul (.var 1) (.var 11)))))
          (.mul (.var 6) (.sub (.mul (.var 0) (.var 12)) (.mul (.var 1) (.var 13)))))
    (.sub (.mul (.var 0) (.sub (.add (.sub (.mul (.var 2) (.var 7)) (.mul (.var 4) (.var 8))) (.mul (.var 5) (.var 10))) (.mul (.var 6) (.var 12))))
          (.mul (.var 1) (.sub (.add (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 9))) (.mul (.var 5) (.var 11))) (.mul (.var 6) (.var 13))))) rfl

private theorem det4C_lin1 (s t : Int) (c0 u v c2 c3 : Col4) :
    det4C c0 (sub4 (smul4 s u) (smul4 t v)) c2 c3 = s * det4C c0 u c2 c3 - t * det4C c0 v c2 c3 := by
  rw [det4C_swap01, det4C_lin0, det4C_swap01 u c0 c2 c3, det4C_swap01 v c0 c2 c3]
  rw [Int.mul_neg, Int.mul_neg]
  omega

private theorem det4C_lin2 (s t : Int) (c0 c1 u v c3 : Col4) :
    det4C c0 c1 (sub4 (smul4 s u) (smul4 t v)) c3 = s * det4C c0 c1 u c3 - t * det4C c0 c1 v c3 := by
  rw [det4C_swap12, det4C_lin1, det4C_swap12 c0 u c1 c3, det4C_swap12 c0 v c1 c3]
  rw [Int.mul_neg, Int.mul_neg]
  omega

private theorem det4C_lin3 (s t : Int) (c0 c1 c2 u v : Col4) :
    det4C c0 c1 c2 (sub4 (smul4 s u) (smul4 t v)) = s * det4C c0 c1 c2 u - t * det4C c0 c1 c2 v := by
  rw [det4C_swap23, det4C_lin2, det4C_swap23 c0 c1 u c2, det4C_swap23 c0 c1 v c2]
  rw [Int.mul_neg, Int.mul_neg]
  omega

private def eBareiss4L : E :=
  let k0 : E := .var 0; let k1 : E := .var 1; let k2 : E := .var 2; let k3 : E := .var 3; let k4 : E := .var 4
  let d0 : E := .var 5; let d1 : E := .var 6; let d2 : E := .var 7; let d3 : E := .var 8; let d4 : E := .var 9
  let z : E := .const 0
  let ssub (a b : E) := Expr.sub (Expr.mul k0 a) (Expr.mul k4 b)
  .sub
    (.mul k0 (.sub (.mul k0 (.sub (.mul k0 (ssub d0 (.neg (.neg (.neg d4)))))
                                  (.mul k3 (ssub (.neg (.neg d3)) z))))
                   (.mul k2 (.sub (.mul k0 (ssub (.neg d2) z))
                                  (.mul k3 (ssub z z))))))
    (.mul k1 (.sub (.mul k0 (.sub (.mul k0 (ssub d1 z))
                                  (.mul k3 (ssub z z))))
                   (.mul k2 (.sub (.mul k0 (ssub z z))
                                  (.mul k3 (ssub z z))))))

private def eBareiss4R : E :=
  let k0 : E := .var 0; let k1 : E := .var 1; let k2 : E := .var 2; let k3 : E := .var 3; let k4 : E := .var 4
  let d0 : E := .var 5; let d1 : E := .var 6; let d2 : E := .var 7; let d3 : E := .var 8; let d4 : E := .var 9
  .mul (.mul (.mul k0 k0) k0)
    (.add (.sub (.add (.sub (.mul k0 d0) (.mul k1 d1)) (.mul k2 d2)) (.mul k3 d3)) (.mul k4 d4))

private theorem normBareiss4 : normExpr eBareiss4L = normExpr eBareiss4R := rfl

private theorem bareiss_4 (a00 a01 a02 a03 a04 : Int) (c0 c1 c2 c3 c4 : Col4) :
    det4C (sub4 (smul4 a00 c1) (smul4 a01 c0))
          (sub4 (smul4 a00 c2) (smul4 a02 c0))
          (sub4 (smul4 a00 c3) (smul4 a03 c0))
          (sub4 (smul4 a00 c4) (smul4 a04 c0)) =
      a00 * a00 * a00 *
        (a00 * det4C c1 c2 c3 c4 - a01 * det4C c0 c2 c3 c4 +
         a02 * det4C c0 c1 c3 c4 - a03 * det4C c0 c1 c2 c4 + a04 * det4C c0 c1 c2 c3) := by
  rw [det4C_lin0, det4C_lin1, det4C_lin1]
  rw [det4C_lin2, det4C_lin2, det4C_lin2, det4C_lin2]
  rw [det4C_lin3, det4C_lin3, det4C_lin3, det4C_lin3, det4C_lin3, det4C_lin3, det4C_lin3, det4C_lin3]
  simp only [det4C_dup01, det4C_dup02, det4C_dup03, det4C_dup12, det4C_dup13, det4C_dup23]
  rw [det4C_swap01 c1 c0 c3 c4]
  rw [det4C_swap12 c1 c2 c0 c4, det4C_swap01 c1 c0 c2 c4]
  rw [det4C_swap23 c1 c2 c3 c0, det4C_swap12 c1 c2 c0 c3, det4C_swap01 c1 c0 c2 c3]
  exact eq_of_norm
    (fun
      | 0 => a00 | 1 => a01 | 2 => a02 | 3 => a03 | 4 => a04
      | 5 => det4C c1 c2 c3 c4 | 6 => det4C c0 c2 c3 c4
      | 7 => det4C c0 c1 c3 c4 | 8 => det4C c0 c1 c2 c4 | _ => det4C c0 c1 c2 c3)
    eBareiss4L eBareiss4R normBareiss4

theorem detSym5_schur_equiv (s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 : Int)
    (h01 : s01 * s01 = 1) :
    detSym5SchurScaled s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 =
      1728 * detSym5Diag3 s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 := by
  let c0 : Col4 := (s01, s02, s03, s04)
  let c1 : Col4 := (3, s12, s13, s14)
  let c2 : Col4 := (s12, 3, s23, s24)
  let c3 : Col4 := (s13, s23, 3, s34)
  let c4 : Col4 := (s14, s24, s34, 3)
  let b11 := 9 - s01 * s01
  let b12 := 3 * s12 - s01 * s02
  let b13 := 3 * s13 - s01 * s03
  let b14 := 3 * s14 - s01 * s04
  let b22 := 9 - s02 * s02
  let b23 := 3 * s23 - s02 * s03
  let b24 := 3 * s24 - s02 * s04
  let b33 := 9 - s03 * s03
  let b34 := 3 * s34 - s03 * s04
  let b44 := 9 - s04 * s04
  let B1 : Col4 := (b11, b12, b13, b14)
  let B2 : Col4 := (b12, b22, b23, b24)
  let B3 : Col4 := (b13, b23, b33, b34)
  let B4 : Col4 := (b14, b24, b34, b44)
  have hB1 : sub4 (smul4 3 c1) (smul4 s01 c0) = B1 := rfl
  have hB2 : sub4 (smul4 3 c2) (smul4 s02 c0) = B2 := by
    show (3 * s12 - s02 * s01, 3 * 3 - s02 * s02, 3 * s23 - s02 * s03, 3 * s24 - s02 * s04) = _
    rw [Int.mul_comm s02 s01]
    rfl
  have hB3 : sub4 (smul4 3 c3) (smul4 s03 c0) = B3 := by
    show (3 * s13 - s03 * s01, 3 * s23 - s03 * s02, 3 * 3 - s03 * s03, 3 * s34 - s03 * s04) = _
    rw [Int.mul_comm s03 s01, Int.mul_comm s03 s02]
    rfl
  have hB4 : sub4 (smul4 3 c4) (smul4 s04 c0) = B4 := by
    show (3 * s14 - s04 * s01, 3 * s24 - s04 * s02, 3 * s34 - s04 * s03, 3 * 3 - s04 * s04) = _
    rw [Int.mul_comm s04 s01, Int.mul_comm s04 s02, Int.mul_comm s04 s03]
    rfl
  have hstep4 := bareiss_4 3 s01 s02 s03 s04 c0 c1 c2 c3 c4
  rw [hB1, hB2, hB3, hB4] at hstep4
  have hstep3 := bareiss_3 b11 b12 b13 b14 (tail4 B1) (tail4 B2) (tail4 B3) (tail4 B4)
  have hSchurEq :
      detSym5SchurScaled s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 =
        det3C (sub3 (smul3 b11 (tail4 B2)) (smul3 b12 (tail4 B1)))
              (sub3 (smul3 b11 (tail4 B3)) (smul3 b13 (tail4 B1)))
              (sub3 (smul3 b11 (tail4 B4)) (smul3 b14 (tail4 B1))) := by
    unfold detSym5SchurScaled
    show det3C (b11 * b22 - b12 * b12, b11 * b23 - b12 * b13, b11 * b24 - b12 * b14)
               (b11 * b23 - b12 * b13, b11 * b33 - b13 * b13, b11 * b34 - b13 * b14)
               (b11 * b24 - b12 * b14, b11 * b34 - b13 * b14, b11 * b44 - b14 * b14) =
         det3C (b11 * b22 - b12 * b12, b11 * b23 - b12 * b13, b11 * b24 - b12 * b14)
               (b11 * b23 - b13 * b12, b11 * b33 - b13 * b13, b11 * b34 - b13 * b14)
               (b11 * b24 - b14 * b12, b11 * b34 - b14 * b13, b11 * b44 - b14 * b14)
    rw [Int.mul_comm b13 b12, Int.mul_comm b14 b12, Int.mul_comm b14 b13]
  have hb11 : b11 = 8 := by show 9 - s01 * s01 = 8; omega
  have hD4 : b11 * det3C (tail4 B2) (tail4 B3) (tail4 B4) -
      b12 * det3C (tail4 B1) (tail4 B3) (tail4 B4) +
      b13 * det3C (tail4 B1) (tail4 B2) (tail4 B4) -
      b14 * det3C (tail4 B1) (tail4 B2) (tail4 B3) = det4C B1 B2 B3 B4 := rfl
  have hD5 : 3 * det4C c1 c2 c3 c4 - s01 * det4C c0 c2 c3 c4 +
      s02 * det4C c0 c1 c3 c4 - s03 * det4C c0 c1 c2 c4 +
      s04 * det4C c0 c1 c2 c3 = detSym5Diag3 s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 := rfl
  rw [hSchurEq, hstep3, hD4, hstep4, hD5, hb11]
  omega

/-- Zero-axiom constructive tightness checker directly over frozen `petersenGramEntry`. -/
def checkPetersenTightC : Bool :=
  (List.range 10).all fun i =>
    (List.range 10).all fun j =>
      let dot := (List.range 10).foldl (fun acc k => acc + petersenGramEntry i k * petersenGramEntry k j) 0
      decide (dot = 6 * petersenGramEntry i j)

theorem petersen_etf_is_tight : checkPetersenTightC = true ∧ petersenTrace = 30 :=
  ⟨rfl, rfl⟩

/-- Zero-axiom constructive 252-minor tally directly over frozen `petersenSubDet5Fast`. -/
private def tallyLoop4C (i0 i1 i2 i3 : Nat) : Nat → Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, _, acc => acc
  | rem + 1, i4, (tot, z, nz) =>
    let v := petersenSubDet5Fast i0 i1 i2 i3 i4
    let z' := if decide (v = 0) then z + 1 else z
    let nz' := if decide (v = 82944) then nz + 1 else nz
    tallyLoop4C i0 i1 i2 i3 rem (i4 + 1) (tot + 1, z', nz')

private def tallyLoop3C (i0 i1 i2 : Nat) : Nat → Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, _, acc => acc
  | rem + 1, i3, acc =>
    tallyLoop3C i0 i1 i2 rem (i3 + 1) (tallyLoop4C i0 i1 i2 i3 rem (i3 + 1) acc)

private def tallyLoop2C (i0 i1 : Nat) : Nat → Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, _, acc => acc
  | rem + 1, i2, acc =>
    tallyLoop2C i0 i1 rem (i2 + 1) (tallyLoop3C i0 i1 i2 rem (i2 + 1) acc)

private def tallyLoop1C (i0 : Nat) : Nat → Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, _, acc => acc
  | rem + 1, i1, acc =>
    tallyLoop1C i0 rem (i1 + 1) (tallyLoop2C i0 i1 rem (i1 + 1) acc)

private def tallyForI0I1C (i0 i1 : Nat) : Nat × Nat × Nat :=
  tallyLoop2C i0 i1 (9 - i1) (i1 + 1) (0, 0, 0)

private def tallyForI0C (i0 : Nat) : Nat × Nat × Nat :=
  tallyLoop1C i0 (9 - i0) (i0 + 1) (0, 0, 0)

private def addTripleC (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private theorem tallyC_0_1 : tallyForI0I1C 0 1 = (56, 20, 36) := rfl
private theorem tallyC_0_2 : tallyForI0I1C 0 2 = (35, 14, 21) := rfl
private theorem tallyC_0_3 : tallyForI0I1C 0 3 = (20, 8, 12) := rfl
private theorem tallyC_0_4 : tallyForI0I1C 0 4 = (10, 2, 8) := rfl
private theorem tallyC_0_5 : tallyForI0I1C 0 5 = (4, 1, 3) := rfl
private theorem tallyC_0_6 : tallyForI0I1C 0 6 = (1, 0, 1) := rfl
private theorem tallyC_i0_1 : tallyForI0C 1 = (70, 25, 45) := rfl
private theorem tallyC_i0_2 : tallyForI0C 2 = (35, 11, 24) := rfl
private theorem tallyC_i0_3 : tallyForI0C 3 = (15, 3, 12) := rfl
private theorem tallyC_i0_4 : tallyForI0C 4 = (5, 5, 0) := rfl
private theorem tallyC_i0_5 : tallyForI0C 5 = (1, 1, 0) := rfl

def tallyPetersen5C : Nat × Nat × Nat :=
  addTripleC (tallyForI0I1C 0 1) <|
  addTripleC (tallyForI0I1C 0 2) <|
  addTripleC (tallyForI0I1C 0 3) <|
  addTripleC (tallyForI0I1C 0 4) <|
  addTripleC (tallyForI0I1C 0 5) <|
  addTripleC (tallyForI0I1C 0 6) <|
  addTripleC (tallyForI0C 1) <|
  addTripleC (tallyForI0C 2) <|
  addTripleC (tallyForI0C 3) <|
  addTripleC (tallyForI0C 4) (tallyForI0C 5)

theorem petersen_etf_catastrophe : tallyPetersen5C = (252, 90, 162) := by
  unfold tallyPetersen5C
  rw [tallyC_0_1, tallyC_0_2, tallyC_0_3, tallyC_0_4, tallyC_0_5, tallyC_0_6,
      tallyC_i0_1, tallyC_i0_2, tallyC_i0_3, tallyC_i0_4, tallyC_i0_5]
  rfl

end ErasureFrames.Constructive

/-! ## Part 3: Constructive Proofs & Zero-Axiom Checkers for `ErasureCertificates` (10 of 16; 6 already zero-axiom) -/

namespace ErasureCertificates.Constructive

open ErasureCertificates
open ErasureFramesUmbrella.IntPoly

private abbrev E := Expr

private theorem choose_one_c : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    have h : choose (n + 1) 1 = choose n 0 + choose n 1 := rfl
    rw [h, choose_one_c n]
    simp [choose]
    omega

private theorem choose_succ_mul_c (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choose]
      rw [choose_one_c n]
      omega
    | succ k' =>
      have hA := ih k'
      have hB := ih (k' + 1)
      have hP1 : choose (n + 2) (k' + 2) = choose (n + 1) (k' + 1) + choose (n + 1) (k' + 2) := rfl
      have hP2 : choose (n + 1) (k' + 1) = choose n k' + choose n (k' + 1) := rfl
      rw [hP1, Nat.mul_add]
      have hL : (k' + 2) * choose (n + 1) (k' + 1) =
          (k' + 1) * choose (n + 1) (k' + 1) + choose (n + 1) (k' + 1) := by
        show ((k' + 1) + 1) * choose (n + 1) (k' + 1) = _
        rw [Nat.add_mul, Nat.one_mul]
      have hR : (n + 2) * choose (n + 1) (k' + 1) =
          (n + 1) * choose (n + 1) (k' + 1) + choose (n + 1) (k' + 1) := by
        show ((n + 1) + 1) * choose (n + 1) (k' + 1) = _
        rw [Nat.add_mul, Nat.one_mul]
      rw [hL, hA, hB, hR, hP2, Nat.mul_add]
      omega

theorem tower_deletion_choose_id (n d : Nat) (hd : d ≤ n) :
    (n - d) * choose n d = n * choose (n - 1) d := by
  cases n with
  | zero =>
    have : d = 0 := by omega
    subst this
    rfl
  | succ m =>
    cases d with
    | zero => simp [choose]
    | succ k =>
      have hsub : m + 1 - (k + 1) = m - k := by omega
      have hpred : m + 1 - 1 = m := by omega
      rw [hsub, hpred]
      have h1 := choose_succ_mul_c m k
      have h2 : choose (m + 1) (k + 1) = choose m k + choose m (k + 1) := rfl
      have h3 : (k + 1) * choose m (k + 1) = (m - k) * choose m k := by
        have hmul : (k + 1) * choose m k + (k + 1) * choose m (k + 1) = (m + 1) * choose m k := by
          rw [← Nat.mul_add, ← h2, h1]
        have hmk : (m + 1) * choose m k = (k + 1) * choose m k + (m - k) * choose m k := by
          have : m + 1 = (k + 1) + (m - k) := by omega
          rw [this, Nat.add_mul]
        omega
      have hpos : 0 < k + 1 := by omega
      have hgoal : (k + 1) * ((m - k) * choose (m + 1) (k + 1)) =
          (k + 1) * ((m + 1) * choose m (k + 1)) := by
        calc (k + 1) * ((m - k) * choose (m + 1) (k + 1))
            = (m - k) * ((k + 1) * choose (m + 1) (k + 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) (m - k), Nat.mul_assoc]
          _ = (m - k) * ((m + 1) * choose m k) := by rw [h1]
          _ = (m + 1) * ((m - k) * choose m k) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (m - k) (m + 1), Nat.mul_assoc]
          _ = (m + 1) * ((k + 1) * choose m (k + 1)) := by rw [← h3]
          _ = (k + 1) * ((m + 1) * choose m (k + 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) (k + 1), Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hpos hgoal

theorem tower_projection_choose_id (n r d' : Nat) (h : r + d' ≤ n) :
    choose n r * choose (n - r) d' = choose (r + d') r * choose n (r + d') := by
  induction r generalizing n with
  | zero => simp [choose]
  | succ r ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hpos : 0 < r + 1 := by omega
      have hsub : m + 1 - (r + 1) = m - r := by omega
      rw [hsub]
      have h1 := choose_succ_mul_c m r
      have h2 := choose_succ_mul_c (r + d') r
      have h3 := choose_succ_mul_c m (r + d')
      have hih := ih m (by omega)
      have hr1 : r + 1 + d' = r + d' + 1 := by omega
      rw [hr1]
      have hstep : (r + 1) * (choose (m + 1) (r + 1) * choose (m - r) d') =
          (r + 1) * (choose (r + d' + 1) (r + 1) * choose (m + 1) (r + d' + 1)) := by
        calc (r + 1) * (choose (m + 1) (r + 1) * choose (m - r) d')
            = ((r + 1) * choose (m + 1) (r + 1)) * choose (m - r) d' := (Nat.mul_assoc _ _ _).symm
          _ = ((m + 1) * choose m r) * choose (m - r) d' := by rw [h1]
          _ = (m + 1) * (choose m r * choose (m - r) d') := Nat.mul_assoc _ _ _
          _ = (m + 1) * (choose (r + d') r * choose m (r + d')) := by rw [hih]
          _ = choose (r + d') r * ((m + 1) * choose m (r + d')) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (m + 1), Nat.mul_assoc]
          _ = choose (r + d') r * ((r + d' + 1) * choose (m + 1) (r + d' + 1)) := by rw [← h3]
          _ = ((r + d' + 1) * choose (r + d') r) * choose (m + 1) (r + d' + 1) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (choose (r + d') r)]
          _ = ((r + 1) * choose (r + d' + 1) (r + 1)) * choose (m + 1) (r + d' + 1) := by rw [← h2]
          _ = (r + 1) * (choose (r + d' + 1) (r + 1) * choose (m + 1) (r + d' + 1)) := Nat.mul_assoc _ _ _
      exact Nat.eq_of_mul_eq_mul_left hpos hstep

theorem cauchy_binet_2x3 (a0 a1 a2 b0 b1 b2 : Int) :
    (a0 * a0 + a1 * a1 + a2 * a2) * (b0 * b0 + b1 * b1 + b2 * b2) -
    (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 =
    (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 := by
  let env : Nat → Int := fun | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | _ => b2
  let a0e : E := .var 0; let a1e : E := .var 1; let a2e : E := .var 2
  let b0e : E := .var 3; let b1e : E := .var 4; let b2e : E := .var 5
  exact eq_of_norm env
    (.sub (.mul (.add (.add (.mul a0e a0e) (.mul a1e a1e)) (.mul a2e a2e))
                (.add (.add (.mul b0e b0e) (.mul b1e b1e)) (.mul b2e b2e)))
          (.pow (.add (.add (.mul a0e b0e) (.mul a1e b1e)) (.mul a2e b2e)) 2))
    (.add (.add (.pow (.sub (.mul a0e b1e) (.mul a1e b0e)) 2)
                (.pow (.sub (.mul a0e b2e) (.mul a2e b0e)) 2))
          (.pow (.sub (.mul a1e b2e) (.mul a2e b1e)) 2)) rfl

private def eCauchy24L : E :=
  let a0e : E := .var 0; let a1e : E := .var 1; let a2e : E := .var 2; let a3e : E := .var 3
  let b0e : E := .var 4; let b1e : E := .var 5; let b2e : E := .var 6; let b3e : E := .var 7
  .sub (.mul (.add (.add (.add (.mul a0e a0e) (.mul a1e a1e)) (.mul a2e a2e)) (.mul a3e a3e))
             (.add (.add (.add (.mul b0e b0e) (.mul b1e b1e)) (.mul b2e b2e)) (.mul b3e b3e)))
       (.pow (.add (.add (.add (.mul a0e b0e) (.mul a1e b1e)) (.mul a2e b2e)) (.mul a3e b3e)) 2)

private def eCauchy24R : E :=
  let a0e : E := .var 0; let a1e : E := .var 1; let a2e : E := .var 2; let a3e : E := .var 3
  let b0e : E := .var 4; let b1e : E := .var 5; let b2e : E := .var 6; let b3e : E := .var 7
  .add (.add (.add (.add (.add
    (.pow (.sub (.mul a0e b1e) (.mul a1e b0e)) 2)
    (.pow (.sub (.mul a0e b2e) (.mul a2e b0e)) 2))
    (.pow (.sub (.mul a0e b3e) (.mul a3e b0e)) 2))
    (.pow (.sub (.mul a1e b2e) (.mul a2e b1e)) 2))
    (.pow (.sub (.mul a1e b3e) (.mul a3e b1e)) 2))
    (.pow (.sub (.mul a2e b3e) (.mul a3e b2e)) 2)

private theorem normCauchy24 : normExpr eCauchy24L = normExpr eCauchy24R := rfl

theorem cauchy_binet_2x4 (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) -
    (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
    (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
    (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 :=
  eq_of_norm
    (fun | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => b0 | 5 => b1 | 6 => b2 | _ => b3)
    eCauchy24L eCauchy24R normCauchy24

/-- Zero-axiom constructive 15-minor tally over frozen `gram46` and `subsets4of6`. -/
private def det2Z3C (a00 a01 a10 a11 : ZSqrt3) : ZSqrt3 :=
  ZSqrt3.sub (ZSqrt3.mul a00 a11) (ZSqrt3.mul a01 a10)

private def det3Z3C (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZSqrt3) : ZSqrt3 :=
  ZSqrt3.add
    (ZSqrt3.sub
      (ZSqrt3.mul a00 (det2Z3C a11 a12 a21 a22))
      (ZSqrt3.mul a01 (det2Z3C a10 a12 a20 a22)))
    (ZSqrt3.mul a02 (det2Z3C a10 a11 a20 a21))

private def det4Z3C (i0 i1 i2 i3 : Nat) : ZSqrt3 :=
  let g := gram46
  let t0 := ZSqrt3.mul (g i0 i0) (det3Z3C (g i1 i1) (g i1 i2) (g i1 i3) (g i2 i1) (g i2 i2) (g i2 i3) (g i3 i1) (g i3 i2) (g i3 i3))
  let t1 := ZSqrt3.mul (g i0 i1) (det3Z3C (g i1 i0) (g i1 i2) (g i1 i3) (g i2 i0) (g i2 i2) (g i2 i3) (g i3 i0) (g i3 i2) (g i3 i3))
  let t2 := ZSqrt3.mul (g i0 i2) (det3Z3C (g i1 i0) (g i1 i1) (g i1 i3) (g i2 i0) (g i2 i1) (g i2 i3) (g i3 i0) (g i3 i1) (g i3 i3))
  let t3 := ZSqrt3.mul (g i0 i3) (det3Z3C (g i1 i0) (g i1 i1) (g i1 i2) (g i2 i0) (g i2 i1) (g i2 i2) (g i3 i0) (g i3 i1) (g i3 i2))
  ZSqrt3.sub (ZSqrt3.add (ZSqrt3.sub t0 t1) t2) t3

def tally46C : Nat × Nat :=
  subsets4of6.foldl (fun (ge36, eq36) (a, b, c, d) =>
    let v := det4Z3C a b c d
    let ok := decide (v.b = 0) && decide (v.a ≥ 36)
    let eq := decide (v.b = 0) && decide (v.a = 36)
    (if ok then ge36 + 1 else ge36, if eq then eq36 + 1 else eq36)) (0, 0)

theorem exact_4_6_witness : check46Tight = true ∧ tally46C = (15, 6) :=
  ⟨rfl, rfl⟩

/-- Zero-axiom constructive positivity & 120-minor tally over frozen `dodecVec` and `checkDodecNormAndTight`. -/
def zPhiNonnegC (x : ZPhi) : Bool :=
  let u := 2 * x.a + x.b
  let v := x.b
  if decide (u ≥ 0) && decide (v ≥ 0) then true
  else if decide (u ≤ 0) && decide (v ≤ 0) then decide (u = 0) && decide (v = 0)
  else if decide (u ≥ 0) then decide (u * u ≥ 5 * v * v)
  else decide (5 * v * v ≥ u * u)

private def det3PhiC (u v w : ZPhi × ZPhi × ZPhi) : ZPhi :=
  let m0 := ZPhi.sub (ZPhi.mul v.2.1 w.2.2) (ZPhi.mul v.2.2 w.2.1)
  let m1 := ZPhi.sub (ZPhi.mul v.1 w.2.2) (ZPhi.mul v.2.2 w.1)
  let m2 := ZPhi.sub (ZPhi.mul v.1 w.2.1) (ZPhi.mul v.2.1 w.1)
  ZPhi.add (ZPhi.sub (ZPhi.mul u.1 m0) (ZPhi.mul u.2.1 m1)) (ZPhi.mul u.2.2 m2)

private def tallyDodecForI0C (i0 : Nat) : Nat × Nat :=
  let minTarget : ZPhi := ⟨8, -4⟩
  (List.range 10).foldl (fun acc j =>
    if j ≤ i0 then acc else
    (List.range 10).foldl (fun (geMin, eqMin) k =>
      if k ≤ j then (geMin, eqMin) else
      let d := det3PhiC (dodecVec i0) (dodecVec j) (dodecVec k)
      let d2 := ZPhi.mul d d
      let ok := zPhiNonnegC (ZPhi.sub d2 minTarget)
      let eq := decide (d2 = minTarget)
      (if ok then geMin + 1 else geMin, if eq then eqMin + 1 else eqMin)) acc) (0, 0)

private def addP2C (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

private theorem dodecC_0 : tallyDodecForI0C 0 = (36, 9) := rfl
private theorem dodecC_1 : tallyDodecForI0C 1 = (28, 7) := rfl
private theorem dodecC_2 : tallyDodecForI0C 2 = (21, 5) := rfl
private theorem dodecC_3 : tallyDodecForI0C 3 = (15, 3) := rfl
private theorem dodecC_4 : tallyDodecForI0C 4 = (10, 3) := rfl
private theorem dodecC_5 : tallyDodecForI0C 5 = (6, 1) := rfl
private theorem dodecC_6 : tallyDodecForI0C 6 = (3, 2) := rfl
private theorem dodecC_7 : tallyDodecForI0C 7 = (1, 0) := rfl

def tallyDodec120C : Nat × Nat :=
  addP2C (tallyDodecForI0C 0) <| addP2C (tallyDodecForI0C 1) <| addP2C (tallyDodecForI0C 2) <|
  addP2C (tallyDodecForI0C 3) <| addP2C (tallyDodecForI0C 4) <| addP2C (tallyDodecForI0C 5) <|
  addP2C (tallyDodecForI0C 6) (tallyDodecForI0C 7)

theorem exact_3_10_dodecahedron_witness :
    checkDodecNormAndTight = true ∧ tallyDodec120C = (120, 30) := by
  unfold tallyDodec120C
  rw [dodecC_0, dodecC_1, dodecC_2, dodecC_3, dodecC_4, dodecC_5, dodecC_6, dodecC_7]
  exact ⟨rfl, rfl⟩

/-- Zero-axiom constructive Clifford relations checker directly over frozen `matA48`/`matB48`/`matC48`. -/
private def matMul8C (M N : Nat → Nat → Int) (i j : Nat) : Int :=
  (List.range 8).foldl (fun acc k => acc + M i k * N k j) 0

def checkClifford48C : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      let id := if i == j then (1 : Int) else 0
      decide (matA48 i j = matA48 j i) &&
      decide (matB48 i j = matB48 j i) &&
      decide (matC48 i j = matC48 j i) &&
      (i != j || (decide (matA48 i i = 0) && decide (matB48 i i = 0) && decide (matC48 i i = 0))) &&
      decide (matMul8C matA48 matA48 i j = id) &&
      decide (matMul8C matB48 matB48 i j = 2 * id) &&
      decide (matMul8C matC48 matC48 i j = 2 * id) &&
      decide (matMul8C matA48 matB48 i j + matMul8C matB48 matA48 i j = 0) &&
      decide (matMul8C matA48 matC48 i j + matMul8C matC48 matA48 i j = 0) &&
      decide (matMul8C matB48 matC48 i j + matMul8C matC48 matB48 i j = 0)

theorem clifford_4_8_algebra : checkClifford48C = true :=
  rfl

private def eClifford48L : E :=
  let v : E := .var 0
  .sub
    (.pow (.sub (.add (.sub (.sub (.const 1) (.mul (.const 2) v)) (.mul (.const 4) (.pow v 2))) (.mul (.const 2) (.pow v 3))) (.pow v 4)) 2)
    (.mul (.mul (.const 4) (.pow v 2)) (.add (.sub (.pow v 4) (.mul (.const 6) (.pow v 2))) (.const 1)))

private def eClifford48R : E :=
  let v : E := .var 0
  .add (.sub (.sub (.add (.add (.sub (.add (.sub (.pow v 8) (.mul (.const 4) (.pow v 7))) (.mul (.const 8) (.pow v 6)))
    (.mul (.const 12) (.pow v 5))) (.mul (.const 30) (.pow v 4))) (.mul (.const 20) (.pow v 3)))
    (.mul (.const 8) (.pow v 2))) (.mul (.const 4) v)) (.const 1)

private theorem normClifford48 : normExpr eClifford48L = normExpr eClifford48R := rfl

theorem clifford_4_8_minpoly_bridge (a : Int) :
    (1 - 2 * a - 4 * a ^ 2 + 2 * a ^ 3 - a ^ 4) ^ 2 - 4 * a ^ 2 * (a ^ 4 - 6 * a ^ 2 + 1) = poly48 a :=
  eq_of_norm (fun _ => a) eClifford48L eClifford48R normClifford48

/-- Zero-axiom constructive 70-minor symbolic `Z[a][B2,D2]` checker directly over frozen `matA48`/`matB48`/`matC48` and `R48`. -/
private def pTrimC (p : List Int) : List Int :=
  (p.reverse.dropWhile (fun c => decide (c = 0))).reverse

private def pAddC : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | x :: xs, y :: ys => (x + y) :: pAddC xs ys

private def pSubC (p q : List Int) : List Int :=
  pAddC p (q.map (- ·))

private def pScaleC (c : Int) (p : List Int) : List Int :=
  if decide (c = 0) then [] else p.map (c * ·)

private def pMulC : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, q => pAddC (pScaleC x q) (0 :: pMulC xs q)

private def pEvalHomogC (p : List Int) (num den : Int) : Int :=
  let deg := p.length
  let rec go (idx : Nat) (rem : List Int) (acc : Int) : Int :=
    match rem with
    | [] => acc
    | c :: cs => go (idx + 1) cs (acc + c * (num ^ idx) * (den ^ (deg - idx)))
  go 0 p 0

private def r48AddC (x y : R48) : R48 :=
  ⟨pTrimC (pAddC x.r0 y.r0), pTrimC (pAddC x.rB y.rB), pTrimC (pAddC x.rD y.rD), pTrimC (pAddC x.rBD y.rBD)⟩

private def r48SubC (x y : R48) : R48 :=
  ⟨pTrimC (pSubC x.r0 y.r0), pTrimC (pSubC x.rB y.rB), pTrimC (pSubC x.rD y.rD), pTrimC (pSubC x.rBD y.rBD)⟩

private def r48MulC (x y : R48) : R48 :=
  let c0 := pAddC (pAddC (pMulC x.r0 y.r0) (pMulC (pMulC x.rB y.rB) R48.pB2))
                  (pAddC (pMulC (pMulC x.rD y.rD) R48.pD2) (pMulC (pMulC x.rBD y.rBD) R48.pBD2))
  let cB := pAddC (pAddC (pMulC x.r0 y.rB) (pMulC x.rB y.r0))
                  (pAddC (pMulC (pMulC x.rD y.rBD) R48.pD2) (pMulC (pMulC x.rBD y.rD) R48.pD2))
  let cD := pAddC (pAddC (pMulC x.r0 y.rD) (pMulC x.rD y.r0))
                  (pAddC (pMulC (pMulC x.rB y.rBD) R48.pB2) (pMulC (pMulC x.rBD y.rB) R48.pB2))
  let cBD := pAddC (pAddC (pMulC x.r0 y.rBD) (pMulC x.rBD y.r0))
                   (pAddC (pMulC x.rB y.rD) (pMulC x.rD y.rB))
  ⟨pTrimC c0, pTrimC cB, pTrimC cD, pTrimC cBD⟩

private def g2Entry48C (i j : Nat) : R48 :=
  if i == j then ⟨[2], [], [], []⟩
  else
    let aC := 2 * matA48 i j
    let bC := matB48 i j
    let dC := matC48 i j
    ⟨if decide (aC = 0) then [] else [0, aC],
     if decide (bC = 0) then [] else [bC],
     if decide (dC = 0) then [] else [dC],
     []⟩

private def det2R48C (a00 a01 a10 a11 : R48) : R48 :=
  r48SubC (r48MulC a00 a11) (r48MulC a01 a10)

private def det3R48C (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R48) : R48 :=
  r48AddC
    (r48SubC
      (r48MulC a00 (det2R48C a11 a12 a21 a22))
      (r48MulC a01 (det2R48C a10 a12 a20 a22)))
    (r48MulC a02 (det2R48C a10 a11 a20 a21))

private def det4R48C (i0 i1 i2 i3 : Nat) : R48 :=
  let g := g2Entry48C
  let t0 := r48MulC (g i0 i0) (det3R48C (g i1 i1) (g i1 i2) (g i1 i3) (g i2 i1) (g i2 i2) (g i2 i3) (g i3 i1) (g i3 i2) (g i3 i3))
  let t1 := r48MulC (g i0 i1) (det3R48C (g i1 i0) (g i1 i2) (g i1 i3) (g i2 i0) (g i2 i2) (g i2 i3) (g i3 i0) (g i3 i2) (g i3 i3))
  let t2 := r48MulC (g i0 i2) (det3R48C (g i1 i0) (g i1 i1) (g i1 i3) (g i2 i0) (g i2 i1) (g i2 i3) (g i3 i0) (g i3 i1) (g i3 i3))
  let t3 := r48MulC (g i0 i3) (det3R48C (g i1 i0) (g i1 i1) (g i1 i2) (g i2 i0) (g i2 i1) (g i2 i2) (g i3 i0) (g i3 i1) (g i3 i2))
  r48SubC (r48AddC (r48SubC t0 t1) t2) t3

private def checkMinor48C (i0 i1 i2 i3 : Nat) : Nat :=
  let m := det4R48C i0 i1 i2 i3
  if !m.rB.isEmpty || !m.rD.isEmpty then 0
  else
    let twoA : List Int := [0, 2]
    let twoABD : List Int := [1, -2, -4, 2, -1]
    let poly := pTrimC (pAddC (pMulC twoA m.r0) (pMulC twoABD m.rBD))
    let target : List Int := [0, 0, 0, 32]
    let diff := pTrimC (pSubC poly target)
    if diff.isEmpty then 2
    else
      let deg := diff.length
      let vLo := pEvalHomogC diff 223 1000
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
      if decide (vLo > lipBound) then 1 else 0

private def tally48ForI0I1C (i0 i1 : Nat) : Nat × Nat × Nat :=
  (List.range 8).foldl (fun acc i2 =>
    if i2 ≤ i1 then acc else
    (List.range 8).foldl (fun (tot, eqCnt, gtCnt) i3 =>
      if i3 ≤ i2 then (tot, eqCnt, gtCnt) else
      let st := checkMinor48C i0 i1 i2 i3
      (tot + 1, if st == 2 then eqCnt + 1 else eqCnt, if st == 1 then gtCnt + 1 else gtCnt)) acc) (0, 0, 0)

private def addT3C (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private def tally48ForI0C (i0 : Nat) : Nat × Nat × Nat :=
  (List.range 8).foldl (fun acc i1 =>
    if i1 ≤ i0 then acc else addT3C acc (tally48ForI0I1C i0 i1)) (0, 0, 0)

private theorem tally48C_0_1 : tally48ForI0I1C 0 1 = (15, 4, 11) := rfl
private theorem tally48C_0_2 : tally48ForI0I1C 0 2 = (10, 3, 7) := rfl
private theorem tally48C_0_3 : tally48ForI0I1C 0 3 = (6, 2, 4) := rfl
private theorem tally48C_0_4 : tally48ForI0I1C 0 4 = (3, 1, 2) := rfl
private theorem tally48C_0_5 : tally48ForI0I1C 0 5 = (1, 0, 1) := rfl
private theorem tally48C_1_2 : tally48ForI0I1C 1 2 = (10, 3, 7) := rfl
private theorem tally48C_1_3 : tally48ForI0I1C 1 3 = (6, 2, 4) := rfl
private theorem tally48C_1_4 : tally48ForI0I1C 1 4 = (3, 1, 2) := rfl
private theorem tally48C_1_5 : tally48ForI0I1C 1 5 = (1, 0, 1) := rfl
private theorem tally48C_2 : tally48ForI0C 2 = (10, 3, 7) := rfl
private theorem tally48C_3 : tally48ForI0C 3 = (4, 1, 3) := rfl
private theorem tally48C_4 : tally48ForI0C 4 = (1, 0, 1) := rfl

def tally48All70C : Nat × Nat × Nat :=
  addT3C (tally48ForI0I1C 0 1) <| addT3C (tally48ForI0I1C 0 2) <| addT3C (tally48ForI0I1C 0 3) <|
  addT3C (tally48ForI0I1C 0 4) <| addT3C (tally48ForI0I1C 0 5) <|
  addT3C (tally48ForI0I1C 1 2) <| addT3C (tally48ForI0I1C 1 3) <| addT3C (tally48ForI0I1C 1 4) <|
  addT3C (tally48ForI0I1C 1 5) <| addT3C (tally48ForI0C 2) <| addT3C (tally48ForI0C 3) (tally48ForI0C 4)

theorem clifford_4_8_all_70_minors : tally48All70C = (70, 20, 50) := by
  unfold tally48All70C
  rw [tally48C_0_1, tally48C_0_2, tally48C_0_3, tally48C_0_4, tally48C_0_5,
      tally48C_1_2, tally48C_1_3, tally48C_1_4, tally48C_1_5,
      tally48C_2, tally48C_3, tally48C_4]
  rfl

theorem exact_5_12_orbit_collapse (t u s3 : Int)
    (ht : t ^ 2 = 3 * t + 1) (hs3 : s3 ^ 2 = 3) (hu : s3 * u = t - 2) :
    (2 * t + 2 = 2 * s3 * u * t) ∧
    (t ^ 2 * u - s3 * t - u = -s3 * u * t + s3 * (u * t - t) + (t ^ 2 - 1) * u) ∧
    (t ^ 3 - 4 * t - 3 * u ^ 2 * t = 4 * s3 * t * u) := by
  let env : Nat → Int := fun | 0 => t | 1 => u | _ => s3
  let vt : E := .var 0; let vu : E := .var 1; let vs : E := .var 2
  have h1 : 2 * t + 2 = 2 * s3 * u * t := by
    have e1 : 2 * s3 * u * t = 2 * (s3 * u) * t :=
      eq_of_norm env (.mul (.mul (.mul (.const 2) vs) vu) vt) (.mul (.mul (.const 2) (.mul vs vu)) vt) rfl
    rw [e1, hu]
    have e2 : 2 * (t - 2) * t = 2 * t ^ 2 - 4 * t :=
      eq_of_norm env (.mul (.mul (.const 2) (.sub vt (.const 2))) vt) (.sub (.mul (.const 2) (.pow vt 2)) (.mul (.const 4) vt)) rfl
    rw [e2, ht]
    omega
  have h2 : t ^ 2 * u - s3 * t - u = -s3 * u * t + s3 * (u * t - t) + (t ^ 2 - 1) * u :=
    eq_of_norm env
      (.sub (.sub (.mul (.pow vt 2) vu) (.mul vs vt)) vu)
      (.add (.add (.mul (.mul (.neg vs) vu) vt) (.mul vs (.sub (.mul vu vt) vt))) (.mul (.sub (.pow vt 2) (.const 1)) vu)) rfl
  have h3 : t ^ 3 - 4 * t - 3 * u ^ 2 * t = 4 * s3 * t * u := by
    have hsu2 : 3 * u ^ 2 * t = (s3 * u) ^ 2 * t := by
      have e : (s3 * u) ^ 2 * t = s3 ^ 2 * u ^ 2 * t :=
        eq_of_norm env (.mul (.pow (.mul vs vu) 2) vt) (.mul (.mul (.pow vs 2) (.pow vu 2)) vt) rfl
      rw [e, hs3]
    have ht3 : t ^ 3 = t * t ^ 2 := eq_of_norm env (.pow vt 3) (.mul vt (.pow vt 2)) rfl
    have eR : 4 * s3 * t * u = 4 * (s3 * u) * t :=
      eq_of_norm env (.mul (.mul (.mul (.const 4) vs) vt) vu) (.mul (.mul (.const 4) (.mul vs vu)) vt) rfl
    rw [hsu2, eR, hu, ht3, ht]
    have ea : t * (3 * t + 1) - 4 * t - (t - 2) ^ 2 * t = 7 * t ^ 2 - 7 * t - t * t ^ 2 :=
      eq_of_norm env
        (.sub (.sub (.mul vt (.add (.mul (.const 3) vt) (.const 1))) (.mul (.const 4) vt)) (.mul (.pow (.sub vt (.const 2)) 2) vt))
        (.sub (.sub (.mul (.const 7) (.pow vt 2)) (.mul (.const 7) vt)) (.mul vt (.pow vt 2))) rfl
    have eb : 4 * (t - 2) * t = 4 * t ^ 2 - 8 * t :=
      eq_of_norm env (.mul (.mul (.const 4) (.sub vt (.const 2))) vt) (.sub (.mul (.const 4) (.pow vt 2)) (.mul (.const 8) vt)) rfl
    rw [ea, eb, ht]
    have ec : 7 * (3 * t + 1) - 7 * t - t * (3 * t + 1) = 13 * t + 7 - 3 * t ^ 2 :=
      eq_of_norm env
        (.sub (.sub (.mul (.const 7) (.add (.mul (.const 3) vt) (.const 1))) (.mul (.const 7) vt)) (.mul vt (.add (.mul (.const 3) vt) (.const 1))))
        (.sub (.add (.mul (.const 13) vt) (.const 7)) (.mul (.const 3) (.pow vt 2))) rfl
    rw [ec, ht]
    omega
  exact ⟨h1, h2, h3⟩

end ErasureCertificates.Constructive
