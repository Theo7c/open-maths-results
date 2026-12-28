import GOLDBERG.Defs

/-! # A Kreiss theorem with some constant depending on `n`, in a complex Banach algebra -/

open Complex MeasureTheory Polynomial
open scoped Real Topology

namespace GOLDBERG

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The resolvent condition with constant `C`. -/
def ResCond (a : 𝔸) (C : ℝ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ a ∧ ‖resolvent a z‖ ≤ C / (‖z‖ - 1)

variable {a : 𝔸} {C : ℝ}

omit [CompleteSpace 𝔸] in
theorem res_eq (h : ResCond a C) {z : ℂ} (hz : 1 < ‖z‖) :
    z • resolvent a z = 1 + a * resolvent a z := by
  have := Ring.mul_inverse_cancel _ (h z hz).1
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_one_mul, ← Algebra.algebraMap_eq_smul_one]
    at this
  exact sub_eq_iff_eq_add.1 this

theorem res_diff (h : ResCond a C) {z : ℂ} (hz : 1 < ‖z‖) :
    DifferentiableAt ℂ (resolvent a) z :=
  (spectrum.hasDerivAt_resolvent_const_left (h z hz).1).differentiableAt

theorem res_cont (h : ResCond a C) {r : ℝ} (hr : 1 < r) :
    ContinuousOn (resolvent a) (Metric.sphere (0 : ℂ) r) := fun z hz =>
  (res_diff h (by rw [mem_sphere_zero_iff_norm.1 hz]; exact hr)).continuousAt.continuousWithinAt

theorem integral_res (h : ResCond a C) {r : ℝ} (hr : 1 < r) :
    (∮ z in C(0, r), resolvent a z) = (2 * π * I : ℂ) • (1 : 𝔸) := by
  have hC : ∀ R, 1 < R → 0 ≤ C / (R - 1) := fun R hR => by
    have := (h (R : ℂ) (by simpa [abs_of_pos (by linarith : (0:ℝ) < R)] using hR)).2
    rw [norm_real, Real.norm_of_nonneg (by linarith)] at this
    exact (norm_nonneg _).trans this
  have key : ∀ R, r ≤ R → ‖(∮ z in C(0, r), resolvent a z) - (2 * π * I : ℂ) • (1 : 𝔸)‖
      ≤ 2 * π * (‖a‖ * (C / (R - 1))) := by
    intro R hR
    have hR1 : 1 < R := hr.trans_le hR
    have e1 : (∮ z in C(0, R), resolvent a z) = ∮ z in C(0, r), resolvent a z := by
      apply circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith) hR
        Set.countable_empty
      · intro z hz
        have : r ≤ ‖z‖ := by simpa using hz.2
        exact (res_diff h (hr.trans_le this)).continuousAt.continuousWithinAt
      · intro z hz
        have : r < ‖z‖ := by simpa using hz.1.2
        exact res_diff h (hr.trans this)
    have e2 : (2 * π * I : ℂ) • (1 : 𝔸) = ∮ z in C(0, R), (z - 0)⁻¹ • (1 : 𝔸) := by
      rw [circleIntegral.integral_smul_const, circleIntegral.integral_sub_center_inv _ (by linarith)]
    have c1 : CircleIntegrable (resolvent a) 0 R := (res_cont h hR1).circleIntegrable (by linarith)
    have c2 : CircleIntegrable (fun z : ℂ => (z - 0)⁻¹ • (1 : 𝔸)) 0 R := by
      apply ContinuousOn.circleIntegrable (by linarith)
      apply ContinuousOn.smul _ continuousOn_const
      apply ContinuousOn.inv₀ (by fun_prop)
      intro z hz h0
      rw [mem_sphere_zero_iff_norm, sub_eq_zero.1 h0, norm_zero] at hz
      linarith
    rw [← e1, e2, ← circleIntegral.integral_sub c1 c2]
    have hR0 : 0 < R := by linarith
    refine (circleIntegral.norm_integral_le_of_norm_le_const hR0.le
      (C := ‖a‖ * (C / (R - 1)) / R) ?_).trans_eq (by field_simp)
    intro z hz
    have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
    have hz1 : 1 < ‖z‖ := by rw [hzn]; exact hR1
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have : resolvent a z - (z - 0)⁻¹ • (1 : 𝔸) = z⁻¹ • (a * resolvent a z) := by
      have := congrArg (fun y => z⁻¹ • y) (res_eq h hz1)
      simp only [smul_smul, inv_mul_cancel₀ hz0, one_smul, smul_add] at this
      rw [sub_zero]; exact sub_eq_iff_eq_add'.2 this
    rw [this, norm_smul, norm_inv, hzn, div_eq_inv_mul]
    gcongr
    refine (norm_mul_le _ _).trans ?_
    gcongr
    rw [← hzn]; exact (h z hz1).2
  have lim : Filter.Tendsto (fun R : ℝ => 2 * π * (‖a‖ * (C / (R - 1)))) Filter.atTop (𝓝 0) := by
    have : Filter.Tendsto (fun R : ℝ => C / (R - 1)) Filter.atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id) C
    simpa using (this.const_mul ‖a‖).const_mul (2 * π)
  have := ge_of_tendsto lim (Filter.eventually_atTop.2 ⟨r, key⟩)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem integrable_mul_res (h : ResCond a C) {r : ℝ} (hr : 1 < r) {f : ℂ → ℂ} (hf : Continuous f) :
    CircleIntegrable (fun z => f z • resolvent a z) 0 r :=
  (hf.continuousOn.smul (res_cont h hr)).circleIntegrable (by linarith)

theorem integral_pow_res (h : ResCond a C) {r : ℝ} (hr : 1 < r) (m : ℕ) :
    (∮ z in C(0, r), z ^ m • resolvent a z) = (2 * π * I : ℂ) • a ^ m := by
  induction m with
  | zero => simpa using integral_res h hr
  | succ m ih =>
    have e : (∮ z in C(0, r), z ^ (m + 1) • resolvent a z)
        = ∮ z in C(0, r), (z ^ m • (1 : 𝔸) + a * (z ^ m • resolvent a z)) := by
      apply circleIntegral.integral_congr (by linarith)
      intro z hz
      have hz1 : 1 < ‖z‖ := by rw [mem_sphere_zero_iff_norm.1 hz]; exact hr
      simp only
      rw [pow_succ, mul_smul, res_eq h hz1, smul_add, mul_smul_comm]
    have c1 : CircleIntegrable (fun z : ℂ => z ^ m • (1 : 𝔸)) 0 r := by
      apply ContinuousOn.circleIntegrable (by linarith); fun_prop
    have c2 := integrable_mul_res h hr (f := fun z => z ^ m) (by fun_prop)
    have c3 : CircleIntegrable (fun z : ℂ => a * (z ^ m • resolvent a z)) 0 r := by
      apply ContinuousOn.circleIntegrable (by linarith)
      exact continuousOn_const.mul ((continuous_pow m).continuousOn.smul (res_cont h hr))
    have z1 : (∮ z in C(0, r), z ^ m • (1 : 𝔸)) = 0 := by
      rw [circleIntegral.integral_smul_const]
      have := circleIntegral.integral_sub_zpow_of_ne (n := (m : ℤ)) (by omega) 0 0 r
      simp only [sub_zero, zpow_natCast] at this
      rw [this, zero_smul]
    have z2 : (∮ z in C(0, r), a * (z ^ m • resolvent a z))
        = a * ∮ z in C(0, r), z ^ m • resolvent a z := by
      rw [circleIntegral, circleIntegral]
      simp only [← mul_smul_comm]
      exact (ContinuousLinearMap.mul ℂ 𝔸 a).intervalIntegral_comp_comm c2.out
    rw [e, circleIntegral.integral_add c1 c3, z1, z2, ih, zero_add, mul_smul_comm, pow_succ']

theorem integral_poly_res (h : ResCond a C) {r : ℝ} (hr : 1 < r) (W : ℂ[X]) :
    (∮ z in C(0, r), W.eval z • resolvent a z) = (2 * π * I : ℂ) • aeval a W := by
  induction W using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, add_smul, map_add, smul_add]
    rw [circleIntegral.integral_add (integrable_mul_res h hr p.continuous)
      (integrable_mul_res h hr q.continuous), hp, hq]
  | monomial m c =>
    simp only [eval_monomial, mul_smul, aeval_monomial]
    rw [circleIntegral.integral_smul, integral_pow_res h hr, smul_comm,
      Algebra.algebraMap_eq_smul_one, smul_one_mul]
    simp only [mul_smul]

/-- `W(a)` is bounded by the mean of `|W|` on the circle. -/
theorem norm_aeval_le (h : ResCond a C) {r : ℝ} (hr : 1 < r) (W : ℂ[X]) :
    2 * π * ‖aeval a W‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, r * (C / (r - 1)) * ‖W.eval (circleMap 0 r θ)‖ := by
  have e : 2 * π * ‖aeval a W‖ = ‖∮ z in C(0, r), W.eval z • resolvent a z‖ := by
    rw [integral_poly_res h hr, norm_smul]
    simp [abs_of_pos Real.pi_pos]
  rw [e, circleIntegral]
  apply intervalIntegral.norm_integral_le_of_norm_le (by positivity)
  · refine Filter.Eventually.of_forall fun θ _ => ?_
    have hn : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos (by linarith : (0:ℝ) < r)]
    rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, hn, norm_I, mul_one]
    have := (h (circleMap 0 r θ) (by rw [hn]; exact hr)).2
    rw [hn] at this
    calc r * (‖W.eval (circleMap 0 r θ)‖ * ‖resolvent a (circleMap 0 r θ)‖)
        ≤ r * (‖W.eval (circleMap 0 r θ)‖ * (C / (r - 1))) := by gcongr
      _ = _ := by ring
  · apply Continuous.intervalIntegrable
    have := W.continuous.comp (continuous_circleMap 0 r)
    exact continuous_const.mul this.norm

end GOLDBERG
