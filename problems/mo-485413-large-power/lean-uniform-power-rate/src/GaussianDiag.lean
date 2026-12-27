/-
Chi-square tails for the diagonal of `XᵀX`.
-/
import Mathlib
import GaussianBasic

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Metric
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### Diagonal entries -/

lemma col_tail_upper (i : Fin d) :
    colLaw d {x | 2 * (d : ℝ) < x i ⬝ᵥ x i} ≤ ENNReal.ofReal (Real.exp (-(0.15 * d))) := by
  have hm : Measurable fun x : Fin d → Fin d → ℝ => ex (1 / 4 * (x i ⬝ᵥ x i)) := by
    unfold dotProduct; fun_prop
  have hup : ∫⁻ x, ex (1 / 4 * (x i ⬝ᵥ x i)) ∂colLaw d
      ≤ ENNReal.ofReal ((√(1 - 2 * (1 / 4)))⁻¹ ^ d) * 1 := by
    have := (measurePreserving_eval (fun _ : Fin d => gv d) i).lintegral_comp
      (f := fun y => ex (1 / 4 * (y ⬝ᵥ y))) (by unfold dotProduct; fun_prop)
    simp only [Function.eval] at this
    rw [this, lint_sq_vec (by norm_num), mul_one, ENNReal.ofReal_pow (by positivity)]
  refine (markov_ball _ hm.aemeasurable one_ne_zero ENNReal.one_ne_top
    (Real.exp_pos (1 / 2 * d)) hup fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [mul_one]
    have hx' : 2 * (d : ℝ) < x i ⬝ᵥ x i := hx
    exact ex_mono (by linarith)
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have e : Real.exp (-(0.15 * d) + 1 / 2 * d) = Real.exp 0.35 ^ d := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h7 : (2 : ℝ) ≤ Real.exp 0.7 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hs : 0 < √(1 - 2 * (1 / 4) : ℝ) := Real.sqrt_pos.2 (by norm_num)
    rw [inv_le_iff_one_le_mul₀ hs]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    norm_num at h7 ⊢
    linarith

lemma col_tail_lower (i : Fin d) :
    colLaw d {x | x i ⬝ᵥ x i < 1 / 2 * (d : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(0.09 * d))) := by
  have hm : Measurable fun x : Fin d → Fin d → ℝ => ex (-(1 / 2) * (x i ⬝ᵥ x i)) := by
    unfold dotProduct; fun_prop
  have hup : ∫⁻ x, ex (-(1 / 2) * (x i ⬝ᵥ x i)) ∂colLaw d
      ≤ ENNReal.ofReal ((√(1 - 2 * (-(1 / 2))))⁻¹ ^ d) * 1 := by
    have := (measurePreserving_eval (fun _ : Fin d => gv d) i).lintegral_comp
      (f := fun y => ex (-(1 / 2) * (y ⬝ᵥ y))) (by unfold dotProduct; fun_prop)
    simp only [Function.eval] at this
    rw [this, lint_sq_vec (by norm_num), mul_one, ENNReal.ofReal_pow (by positivity)]
  refine (markov_ball _ hm.aemeasurable one_ne_zero ENNReal.one_ne_top
    (Real.exp_pos (-(1 / 4 * d))) hup fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [mul_one]
    have hx' : x i ⬝ᵥ x i < 1 / 2 * (d : ℝ) := hx
    exact ex_mono (by linarith)
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have e : Real.exp (-(0.09 * d) + -(1 / 4 * d)) = Real.exp (-0.34) ^ d := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h7 : Real.exp 0.68 ≤ 2 := by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hs : 0 < √(1 - 2 * (-(1 / 2)) : ℝ) := Real.sqrt_pos.2 (by norm_num)
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) (le_of_sq_le_sq ?_ hs.le)
    rw [Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    norm_num at h7 ⊢
    linarith

end B301
