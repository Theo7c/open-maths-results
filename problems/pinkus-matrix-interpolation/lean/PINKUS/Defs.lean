import Mathlib

/-! Pinkus's P-matrix interpolation conjecture (ELA 11 (2004), Section 5): definitions and statements. -/

namespace PINKUS

open Matrix

/-- A real square matrix is a P-matrix if every principal minor (nonempty index set) is positive. -/
def IsPMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty →
    0 < (A.submatrix (fun i : s => (i : Fin n)) (fun i : s => (i : Fin n))).det

/-- Some P-matrix `A` satisfies `A x_j = y_j` for every `j`. -/
def HasPInterpolant {n k : ℕ} (x y : Fin k → Fin n → ℝ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ, IsPMatrix A ∧ ∀ j, A *ᵥ x j = y j

/-- Pinkus's condition: `max_i (∑ c_j y_j)_i (∑ c_j x_j)_i > 0` for every `c ≠ 0`.
The maximum over the finite set of coordinates is positive iff some coordinate product is. -/
def PinkusCondition {n k : ℕ} (x y : Fin k → Fin n → ℝ) : Prop :=
  ∀ c : Fin k → ℝ, c ≠ 0 → ∃ i, 0 < (∑ j, c j • y j) i * (∑ j, c j • x j) i

/-- The conjecture for `k` vectors in `ℝ^n`: the condition is necessary and sufficient. -/
def PinkusConjectureFor (n k : ℕ) : Prop :=
  ∀ x y : Fin k → Fin n → ℝ, LinearIndependent ℝ x →
    (HasPInterpolant x y ↔ PinkusCondition x y)

/-- The conjecture as published: all `n` and `k`. -/
def PinkusConjecture : Prop := ∀ n k : ℕ, PinkusConjectureFor n k

/-- The sufficiency half fails for `(n, k)`, with both families linearly independent. -/
def SufficiencyFails (n k : ℕ) : Prop :=
  ∃ x y : Fin k → Fin n → ℝ, LinearIndependent ℝ x ∧ LinearIndependent ℝ y ∧
    PinkusCondition x y ∧ ¬ HasPInterpolant x y

/-- The three columns of the paper's `X`. -/
def X₀ : Fin 3 → Fin 4 → ℝ := ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, -1]]

/-- The three columns of the paper's `Y`. -/
def Y₀ : Fin 3 → Fin 4 → ℝ := ![![-2, -11, 17, -1], ![18, -2, 5, -12], ![-3, -3, 1, 1]]

/-- Final statement 1: the paper's explicit pair is a counterexample. -/
def ExplicitStatement : Prop :=
  LinearIndependent ℝ X₀ ∧ LinearIndependent ℝ Y₀ ∧ PinkusCondition X₀ Y₀ ∧ ¬ HasPInterpolant X₀ Y₀

/-- Final statement 2: sufficiency fails for all `n ≥ 4`, `3 ≤ k ≤ n - 1`. -/
def RangeStatement : Prop := ∀ n k : ℕ, 3 ≤ k → k < n → SufficiencyFails n k

/-- Final statement 3: the published conjecture is false. -/
def NegationStatement : Prop := ¬ PinkusConjecture

/-! Sanity checks. -/

/-- The paper's `A₀`; `A₀ X₀ = Y₀`. -/
example : ∀ j, (!![0, 20, -1, 2; -9, 0, -1, 2; 16, 4, 0, -1; -1, -12, 1, 0] :
    Matrix (Fin 4) (Fin 4) ℝ) *ᵥ X₀ j = Y₀ j := by
  intro j
  ext i
  fin_cases j <;> fin_cases i <;> norm_num [X₀, Y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The identity is a P-matrix. -/
theorem isPMatrix_one (n : ℕ) : IsPMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro s _
  rw [Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]
  exact one_pos

/-- The zero matrix is not a P-matrix. -/
example : ¬ IsPMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro h
  have := h {0} (by simp)
  simp at this

/-- For `x = y` the condition holds when the vectors are independent, as it should (`A = 1`). -/
example {n k : ℕ} (x : Fin k → Fin n → ℝ) (hx : LinearIndependent ℝ x) :
    HasPInterpolant x x ∧ PinkusCondition x x := by
  refine ⟨⟨1, isPMatrix_one n, fun j => Matrix.one_mulVec _⟩, fun c hc => ?_⟩
  by_contra h
  push Not at h
  apply hc
  funext j
  refine Fintype.linearIndependent_iff.mp hx c ?_ j
  funext i
  exact mul_self_eq_zero.mp (le_antisymm (h i) (mul_self_nonneg _))

end PINKUS
