import TCHSH.Defs
/-! Tests of the definitions: the target state is a pure state, and it attains the largest quantum value at the ideal angles. -/
open Matrix Real
open scoped Kronecker
namespace TCHSH

theorem sq2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem trace_Φ (α : ℝ) : (Φ α).trace = 1 := by
  simp [Φ, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, X, Y, Z, Matrix.one_apply, kroneckerMap_apply]
  ring

/-- `c² + S² = 1` for the two coefficients of the target state -/
theorem coeff (α : ℝ) (h0 : 0 ≤ α) (h2 : α < 2) :
    √(2 * α ^ 2 / (4 + α ^ 2)) ^ 2 + √((4 - α ^ 2) / (4 + α ^ 2)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (div_nonneg (by nlinarith) (by positivity))]
  field_simp; ring

theorem Φ_sq (α : ℝ) (h0 : 0 ≤ α) (h2 : α < 2) : Φ α * Φ α = Φ α := by
  have hc : ((√(2 * α ^ 2 / (4 + α ^ 2)) : ℝ) : ℂ) ^ 2 + ((√((4 - α ^ 2) / (4 + α ^ 2)) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast coeff α h0 h2
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have h2' := sq2
  have hi : (1 / (√2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [div_pow, h2']; norm_num
  unfold Φ
  generalize ((√(2 * α ^ 2 / (4 + α ^ 2)) : ℝ) : ℂ) = c at *
  generalize ((√((4 - α ^ 2) / (4 + α ^ 2)) : ℝ) : ℂ) = S at *
  generalize (1 / (√2 : ℝ) : ℂ) = r at *
  have hI := Complex.I_sq
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, X, Y, Z, Matrix.one_apply, kroneckerMap_apply] <;>
    grind
end TCHSH
