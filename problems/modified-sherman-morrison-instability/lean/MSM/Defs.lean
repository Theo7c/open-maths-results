import Mathlib

/-!
# MSM: definitions and the final statements

Source: arXiv:2609.12266v1 (Hashemi, Nakatsukasa), Algorithm "MSM", eq. (3), eq. (23) and section 4.3.
Target: Theorem D of `paper-proof.md`, its corollary (Steps 7 and 8 fused), and "neither forward nor backward stable".
Arithmetic: `p`-bit binary floating point, round to nearest, ties to even, no overflow or underflow (unbounded exponent).
-/

namespace MSM

open Matrix

section Arithmetic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Nearest integer, ties to even. -/
def roundEven (t : K) : ℤ :=
  if Int.fract t < 1 / 2 then ⌊t⌋
  else if 1 / 2 < Int.fract t then ⌊t⌋ + 1
  else if Even ⌊t⌋ then ⌊t⌋ else ⌊t⌋ + 1

/-- Spacing of the `p`-bit floats in the binade of `x`: `2^(m+1-p)` when `2^m ≤ |x| < 2^(m+1)`. -/
def ulp (p : ℕ) (x : K) : K := (2 : K) ^ (Int.log 2 |x| + 1 - (p : ℤ))

/-- `p`-bit rounding to nearest, ties to even. -/
def fl (p : ℕ) (x : K) : K := if x = 0 then 0 else (roundEven (x / ulp p x) : K) * ulp p x

/-- `x` is a `p`-bit float: `x = a * 2^t` with `|a| < 2^p`. -/
def IsFloat (p : ℕ) (x : K) : Prop := ∃ a t : ℤ, |a| < 2 ^ p ∧ x = (a : K) * 2 ^ t

/-- `FlSum p s r`: `r` is a possible computed value of the sum of the terms `s`, added up in some order
(any order and any bracketing), each addition rounded. -/
inductive FlSum (p : ℕ) : Multiset K → K → Prop
  | single (a : K) : FlSum p {a} a
  | add {s t : Multiset K} {a b : K} : FlSum p s a → FlSum p t b → FlSum p (s + t) (fl p (a + b))

variable {n : ℕ}

/-- One elimination step of Gaussian elimination with partial pivoting at column `k`. The matrix is stored in place:
multipliers below the diagonal, `U` on and above it. The pivot row `r` has an entry of largest size in column `k`
among rows `≥ k`. -/
def GEPPStep (p : ℕ) (k : Fin n) (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (σ' : Equiv.Perm (Fin n)) (M' : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ r, k ≤ r ∧ (∀ i, k ≤ i → |M i k| ≤ |M r k|) ∧ M r k ≠ 0 ∧
    σ' = (Equiv.swap k r).trans σ ∧
    ∀ i j, M' i j =
      let N : Matrix (Fin n) (Fin n) K := fun i j => M (Equiv.swap k r i) j
      if i ≤ k ∨ j < k then N i j
      else if j = k then fl p (N i k / N k k)
      else fl p (N i j - fl p (fl p (N i k / N k k) * N k j))

/-- State of GEPP on `A` after the first `m` columns. Row `i` of the stored matrix comes from row `σ i` of `A`. -/
inductive GEPPUpTo (p : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    ℕ → Equiv.Perm (Fin n) → Matrix (Fin n) (Fin n) K → Prop
  | zero : GEPPUpTo p A 0 1 A
  | succ {k : Fin n} {σ σ' M M'} : GEPPUpTo p A k σ M → GEPPStep p k σ M σ' M' → GEPPUpTo p A (k + 1) σ' M'

/-- `(σ, M)` is a computed GEPP factorisation of `A`. -/
def IsGEPP (p : ℕ) (A : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K) : Prop :=
  GEPPUpTo p A n σ M

/-- Forward then back substitution with the stored factorisation. Every row sum may be added up in any order. -/
def IsSolve (p : ℕ) (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K) (c x : Fin n → K) : Prop :=
  ∃ t : Fin n → K,
    (∀ i, FlSum p (c (σ i) ::ₘ (Finset.univ.filter (· < i)).val.map fun j => -fl p (M i j * t j)) (t i)) ∧
    ∀ i, ∃ s, FlSum p (t i ::ₘ (Finset.univ.filter (i < ·)).val.map fun j => -fl p (M i j * x j)) s ∧
      x i = fl p (s / M i i)

/-- The rounded products `v_i y_i` of an inner product. -/
def prods (p : ℕ) (v y : Fin n → K) : Multiset K := Finset.univ.val.map fun i => fl p (v i * y i)

/-- A complete run of MSM (Algorithm "MSM" of the source) with one GEPP factorisation reused for the three solves.
`fused = false`: the vector of Step 7 is rounded and stored before Step 8.
`fused = true`: Steps 7 and 8 are one fused multiply-add. -/
structure Run (p : ℕ) (fused : Bool) (A : Matrix (Fin n) (Fin n) K) (u v b : Fin n → K) where
  (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K)
  (y z d w x : Fin n → K) (α β θ s θ₁ : K)
  factor : IsGEPP p A σ M
  step1 : IsSolve p σ M b y
  step2 : IsSolve p σ M u z
  step3α : FlSum p (prods p v y) α
  step3β : FlSum p (1 ::ₘ prods p v z) β
  step3θ : θ = fl p (α / β)
  step4 : ∀ i, d i = fl p (b i - fl p (u i * θ))
  step5 : IsSolve p σ M d w
  step6s : FlSum p (-θ ::ₘ prods p v w) s
  step6 : θ₁ = fl p (s / β)
  step78 : ∀ i, x i = if fused then fl p (w i - z i * θ₁) else fl p (w i - fl p (z i * θ₁))

end Arithmetic

section Errors

variable {n : ℕ}

/-- Euclidean norm. -/
noncomputable def vnorm (x : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

/-- Induced matrix 2-norm. -/
noncomputable def mnorm (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖

/-- 2-norm condition number. -/
noncomputable def cond (B : Matrix (Fin n) (Fin n) ℝ) : ℝ := mnorm B * mnorm B⁻¹

/-- Unit roundoff. -/
noncomputable def eps (p : ℕ) : ℝ := (2 : ℝ) ^ (-(p : ℤ))

/-- `B = A + u vᵀ`. -/
def upd (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := A + vecMulVec u v

/-- Relative backward error, eq. (23) of the source. -/
noncomputable def omega (B : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : ℝ :=
  vnorm (b - B *ᵥ x) / (mnorm B * vnorm x + vnorm b)

/-- The smaller quantity `ω_s` of the written proof. -/
noncomputable def omegaS (A : Matrix (Fin n) (Fin n) ℝ) (u v b x : Fin n → ℝ) : ℝ :=
  vnorm (b - upd A u v *ᵥ x) / ((mnorm A + vnorm u * vnorm v) * vnorm x + vnorm b)

/-- Relative forward error of `x` for the system `B x* = b`. -/
noncomputable def relErr (B : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : ℝ :=
  vnorm (x - B⁻¹ *ᵥ b) / vnorm (B⁻¹ *ᵥ b)

/-- Solver assumption, eq. (3) of the source: the computed solution `x` of `A x = c` is backward stable with constant `cs`. -/
def SolverOK (cs e : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) : Prop :=
  ∃ (dA : Matrix (Fin n) (Fin n) ℝ) (dc : Fin n → ℝ),
    (A + dA) *ᵥ x = c + dc ∧ mnorm dA ≤ cs * e * mnorm A ∧ vnorm dc ≤ cs * e * vnorm c

/-- All three solves of a run satisfy the solver assumption. -/
def SolvesOK (cs : ℝ) {p : ℕ} {fused : Bool} {A : Matrix (Fin n) (Fin n) ℝ} {u v b : Fin n → ℝ}
    (R : Run p fused A u v b) : Prop :=
  SolverOK cs (eps p) A b R.y ∧ SolverOK cs (eps p) A u R.z ∧ SolverOK cs (eps p) A R.d R.w

/-- Admissible input: `p`-bit floats, with `A` and `B` nonsingular. -/
def Admissible (p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (u v b : Fin n → ℝ) : Prop :=
  (∀ i j, IsFloat p (A i j)) ∧ (∀ i, IsFloat p (u i)) ∧ (∀ i, IsFloat p (v i)) ∧ (∀ i, IsFloat p (b i)) ∧
    IsUnit A.det ∧ IsUnit (upd A u v).det

/-- Backward stability of MSM with GEPP for `n × n` systems, `ω(x̂) = O(ε_M)`: one constant for all large precisions and
all inputs with `ε_M κ(A) ≤ η` and `ε_M κ(B) ≤ η`, and all runs with nonzero computed `β` whose three solves satisfy the
solver assumption with constant 1. Smaller `η` asks less. -/
def BackwardStable (n : ℕ) (fused : Bool) (η : ℝ) : Prop :=
  ∃ (C : ℝ) (p₀ : ℕ), ∀ p ≥ p₀, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (u v b : Fin n → ℝ), Admissible p A u v b →
    eps p * cond A ≤ η → eps p * cond (upd A u v) ≤ η → ∀ R : Run p fused A u v b, SolvesOK 1 R → R.β ≠ 0 →
      omega (upd A u v) b R.x ≤ C * eps p

/-- Forward stability, `‖x̂ - x‖ / ‖x‖ = O(ε_M κ(B))`, with the same restrictions. -/
def ForwardStable (n : ℕ) (fused : Bool) (η : ℝ) : Prop :=
  ∃ (C : ℝ) (p₀ : ℕ), ∀ p ≥ p₀, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (u v b : Fin n → ℝ), Admissible p A u v b →
    b ≠ 0 → eps p * cond A ≤ η → eps p * cond (upd A u v) ≤ η → ∀ R : Run p fused A u v b, SolvesOK 1 R → R.β ≠ 0 →
      relErr (upd A u v) b R.x ≤ C * (eps p * cond (upd A u v))

end Errors

section Family

/-- `h = 2^-k`. -/
noncomputable def h (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℤ))
/-- `δ = (5/8) 2^(k-p)`. -/
noncomputable def δ (p k : ℕ) : ℝ := 5 / 8 * (2 : ℝ) ^ ((k : ℤ) - p)
noncomputable def A₀ (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := !![h k, 1, 1; 0, 1, 1; 0, 0, h k]
noncomputable def u₀ (p k : ℕ) : Fin 3 → ℝ := ![0, δ p k, 1]
def v₀ : Fin 3 → ℝ := ![3, 0, 0]
noncomputable def b₀ (p k : ℕ) : Fin 3 → ℝ := ![h k, 3 * δ p k, 3]
noncomputable def B₀ (p k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := upd (A₀ k) (u₀ p k) v₀

/-- Theorem D of the written proof together with its corollary on fused Steps 7 and 8. -/
def TheoremD : Prop :=
  ∀ p k : ℕ, 20 ≤ p → p < 3 * k → 5 * k ≤ 2 * p →
    Admissible p (A₀ k) (u₀ p k) v₀ (b₀ p k) ∧
    B₀ p k *ᵥ ![1, 0, 0] = b₀ p k ∧
    eps p * cond (B₀ p k) < 30 * (2 : ℝ) ^ (2 * (k : ℤ) - p) ∧
    cond (A₀ k) < 6.1 / h k ∧
    ∀ fused : Bool, Nonempty (Run p fused (A₀ k) (u₀ p k) v₀ (b₀ p k)) ∧
      ∀ R : Run p fused (A₀ k) (u₀ p k) v₀ (b₀ p k),
        SolvesOK 1 R ∧ R.β ≠ 0 ∧
        26 * (2 : ℝ) ^ (5 * (k : ℤ) - 2 * p) < relErr (B₀ p k) (b₀ p k) R.x ∧
        26 / 30 * (2 : ℝ) ^ (3 * (k : ℤ) - p) < relErr (B₀ p k) (b₀ p k) R.x / (eps p * cond (B₀ p k)) ∧
        (if fused then 1 / 67 else 1 / 23) * (2 : ℝ) ^ (3 * (k : ℤ) - p) * eps p
          < omegaS (A₀ k) (u₀ p k) v₀ (b₀ p k) R.x ∧
        omegaS (A₀ k) (u₀ p k) v₀ (b₀ p k) R.x ≤ omega (B₀ p k) (b₀ p k) R.x

/-- The answer to the published question for GEPP: neither kind of stability holds, fused or not, already for `3 × 3`
systems and however small `ε_M κ(A)` and `ε_M κ(B)` are required to be. -/
def Unstable : Prop :=
  ∀ (fused : Bool) (η : ℝ), 0 < η → ¬ BackwardStable 3 fused η ∧ ¬ ForwardStable 3 fused η

end Family

/-- Everything to be proved. -/
def FullStatement : Prop := TheoremD ∧ Unstable

section Sanity
example : fl 3 (9 : ℚ) = 8 := by
  have : Int.log 2 (9 : ℚ) = 3 := by
    rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, Int.log_natCast]; decide +kernel
  have e : ulp 3 (9 : ℚ) = 2 := by rw [ulp, abs_of_pos (by norm_num), this]; norm_num
  have f : ⌊(9 / 2 : ℚ)⌋ = 4 := by rw [Int.floor_eq_iff]; norm_num
  have g : Int.fract (9 / 2 : ℚ) = 1 / 2 := by rw [Int.fract, f]; norm_num
  rw [fl, if_neg (by norm_num), e, roundEven, g, f]
  norm_num [show Even (4 : ℤ) by decide]
end Sanity

end MSM
