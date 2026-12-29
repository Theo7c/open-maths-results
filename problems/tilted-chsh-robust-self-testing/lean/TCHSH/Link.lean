import TCHSH.Defs
import TCHSH.Det
/-! The operator of the paper, written as a real 4x4 matrix, and its determinant. -/
open Matrix Real
open scoped Kronecker ComplexOrder
noncomputable section
namespace TCHSH

/-- the operator that has to be positive semidefinite -/
def T (α a b : ℝ) : M4 := K α a b - (s α : ℂ) • W α a b - (μ α : ℂ) • (1 : M4)

/-- `K` in Pauli coefficients; `L` says whether Bob dephases along `X` -/
def matK (r0 r1 r2 ga gb : ℝ) (L : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  let x := if L then 1 else gb
  let z := if L then gb else 1
  matG (r1 * r0 / 4) (r1 * r0 * ga / 4) (r1 * x / 4) (r0 * x / 4) (r0 * ga * x / 4) (r2 * r0 * z / 4) (-(r2 * r0 * ga * z / 4)) (r2 * ga * gb / 4)

set_option maxHeartbeats 4000000 in
theorem T_entry (α a b : ℝ) (ha : a ≤ π / 4) (L : Bool) (hL : L = decide (h α b ≤ π / 4)) (p r : Fin 2 × Fin 2) :
    T α a b p r = (((s α • matM α (q α) (cos a) (sin a) (cos b) (sin b)
      - matK (1 / √2) √(2 * α ^ 2 / (4 + α ^ 2)) √((4 - α ^ 2) / (4 + α ^ 2)) (g a) (g (h α b)) L)
        (finProdFinEquiv p) (finProdFinEquiv r) : ℝ) : ℂ) := by
  have hG : Γ a = X := if_pos ha
  have hG' : Γ (h α b) = if L then X else Z := by
    rw [hL]; unfold Γ; by_cases hh : h α b ≤ π / 4 <;> simp [hh]
  unfold T K ΛA ΛB Φ W μ
  rw [hG, hG']
  generalize √(2 * α ^ 2 / (4 + α ^ 2)) = r1; generalize √((4 - α ^ 2) / (4 + α ^ 2)) = r2
  generalize g a = ga; generalize g (h α b) = gb; generalize s α = s; generalize q α = q
  have e2 : (1 / (√2 : ℝ) : ℂ) = ((1 / √2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e2]
  generalize (1 / √2 : ℝ) = r0
  unfold obs0 obs1
  generalize cos a = ca; generalize sin a = sa; generalize cos b = cb; generalize sin b = sb
  clear hL hG hG' e2
  obtain ⟨i, j⟩ := p; obtain ⟨k, l⟩ := r
  have f00 : finProdFinEquiv ((0, 0) : Fin 2 × Fin 2) = (0 : Fin 4) := rfl
  have f01 : finProdFinEquiv ((0, 1) : Fin 2 × Fin 2) = (1 : Fin 4) := rfl
  have f10 : finProdFinEquiv ((1, 0) : Fin 2 × Fin 2) = (2 : Fin 4) := rfl
  have f11 : finProdFinEquiv ((1, 1) : Fin 2 × Fin 2) = (3 : Fin 4) := rfl
  cases L <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, f00, f01, f10, f11, matK, matM, matG, mat4] <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, X, Y, Z, Matrix.one_apply] <;> ring

end TCHSH
#print axioms TCHSH.T_entry
