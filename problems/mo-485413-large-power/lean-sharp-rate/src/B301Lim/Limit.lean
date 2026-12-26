/- F2, step 5. **Paper Lemma 8**: `E κ_d → (1/4) E[(χ²₅/(1+χ²₅))²]`. -/
import B301Lim.Exact

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace B301Lim

open B301Sharp

/-! ### The pointwise limit -/

lemma root_pow {q : ℝ} (hq : 0 < q) (m : ℕ) :
    (√q)⁻¹ ^ m = (√(q ^ (m + 2)))⁻¹ * q := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have h1 : √q ^ 2 = q := Real.sq_sqrt hq.le
  have h2 : q ^ (m + 2) = (√q ^ (m + 2)) ^ 2 := by
    rw [← pow_mul, mul_comm (m + 2) 2, pow_mul, h1]
  have h3 : √(q ^ (m + 2)) = √q ^ (m + 2) := by
    rw [h2, Real.sqrt_sq (pow_pos hs _).le]
  have h4 : (√q ^ 2)⁻¹ * √q ^ 2 = 1 := inv_mul_cancel₀ (pow_pos hs 2).ne'
  calc (√q)⁻¹ ^ m = (√q ^ m)⁻¹ * ((√q ^ 2)⁻¹ * √q ^ 2) := by rw [h4, mul_one, inv_pow]
    _ = (√q ^ (m + 2))⁻¹ * √q ^ 2 := by rw [pow_add (√q) m 2, mul_inv, mul_assoc]
    _ = (√(q ^ (m + 2)))⁻¹ * q := by rw [h3, h1]

lemma tendsto_root {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => (√(1 + t / ((m : ℝ) + 2)))⁻¹ ^ m) atTop (𝓝 (Real.exp (-(t / 2)))) := by
  have hc : ∀ m : ℕ, ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := fun m => by simp
  have h1 : Tendsto (fun m : ℕ => (1 + t / ((m + 2 : ℕ) : ℝ)) ^ (m + 2)) atTop
      (𝓝 (Real.exp t)) :=
    (Real.tendsto_one_add_div_pow_exp t).comp (tendsto_add_atTop_nat 2)
  have h2 : Tendsto (fun m : ℕ => t / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 2)
  have h3 : Tendsto (fun m : ℕ => 1 + t / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h2
  have h4 : Tendsto (fun m : ℕ => √((1 + t / ((m + 2 : ℕ) : ℝ)) ^ (m + 2))) atTop
      (𝓝 (√(Real.exp t))) := (Real.continuous_sqrt.tendsto _).comp h1
  have h5 := (h4.inv₀ (Real.sqrt_pos.2 (Real.exp_pos t)).ne').mul h3
  have h6 : (√(Real.exp t))⁻¹ * (1 + 0) = Real.exp (-(t / 2)) := by
    rw [add_zero, mul_one, ← Real.exp_half, Real.exp_neg]
  rw [h6] at h5
  refine h5.congr fun m => ?_
  have hq : 0 < 1 + t / ((m : ℝ) + 2) := by positivity
  change (√((1 + t / ((m + 2 : ℕ) : ℝ)) ^ (m + 2)))⁻¹ * (1 + t / ((m + 2 : ℕ) : ℝ)) = _
  rw [hc m]
  exact (root_pow hq m).symm

lemma root_le_one {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : (√(1 + q))⁻¹ ^ m ≤ 1 := by
  have h1 : 1 ≤ √(1 + q) := Real.one_le_sqrt.2 (by linarith)
  exact pow_le_one₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ h1)

/-! ### Dominated convergence -/

/-- The inner average. -/
noncomputable def Jn (m : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ Y, ENNReal.ofReal ((√(1 + y / (((m : ℝ) + 2) * Y)))⁻¹ ^ m) ∂chiSq5

/-- Its limit. -/
noncomputable def Jlim (y : ℝ) : ℝ≥0∞ := ∫⁻ Y, ENNReal.ofReal (Real.exp (-(y / Y / 2))) ∂chiSq5

lemma measurable_Jn (m : ℕ) : Measurable (Jn m) := by
  have h : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal ((√(1 + p.1 / (((m : ℝ) + 2) * p.2)))⁻¹ ^ m) := by fun_prop
  exact h.lintegral_prod_right'

lemma Jn_term_le {y : ℝ} (hy : 0 < y) (m : ℕ) : ∀ᵐ Y ∂chiSq5,
    ENNReal.ofReal ((√(1 + y / (((m : ℝ) + 2) * Y)))⁻¹ ^ m) ≤ 1 := by
  filter_upwards [chiSq5_nonneg] with Y hY
  have hq : 0 ≤ y / (((m : ℝ) + 2) * Y) := by positivity
  exact ENNReal.ofReal_le_one.2 (root_le_one hq m)

lemma lint_one : ∫⁻ _Y : ℝ, (1 : ℝ≥0∞) ∂chiSq5 = 1 := by
  rw [lintegral_one, measure_univ]

lemma Jn_le_one {y : ℝ} (hy : 0 < y) (m : ℕ) : Jn m y ≤ 1 :=
  (lintegral_mono_ae (Jn_term_le hy m)).trans lint_one.le

lemma tendsto_Jn {y : ℝ} (hy : 0 < y) : Tendsto (fun m => Jn m y) atTop (𝓝 (Jlim y)) := by
  unfold Jn Jlim
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞)) (fun m => ?_)
    (fun m => Jn_term_le hy m) ?_ ?_
  · fun_prop
  · rw [lint_one]
    exact ENNReal.one_ne_top
  · filter_upwards [chiSq5_nonneg] with Y hY
    have h1 := ENNReal.tendsto_ofReal (tendsto_root (div_nonneg hy.le hY))
    refine h1.congr fun m => ?_
    have h2 : y / Y / ((m : ℝ) + 2) = y / (((m : ℝ) + 2) * Y) := by
      rw [div_div, mul_comm Y]
    rw [h2]

/-- `∫₀^∞ y e^{-ry} dy = 1/r²`. -/
lemma lint_two {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(r * y))) =
      ENNReal.ofReal ((1 / r) ^ 2) := by
  have hG : Real.Gamma 2 = 1 := by
    have h : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have h1 := lintegral_gamma (a := 2) (r := r) two_pos hr
  rw [hG, mul_one, Real.rpow_two] at h1
  refine Eq.trans (lintegral_congr fun y => ?_) h1
  have h2 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h2, Real.rpow_one]

lemma lint_bound :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) ≠ ∞ := by
  have h : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) =
      ENNReal.ofReal ((1 / (1 / 2 : ℝ)) ^ 2) := by
    refine Eq.trans (lintegral_congr fun y => ?_) (lint_two (r := 1 / 2) (by norm_num))
    have h1 : y / 2 = 1 / 2 * y := by ring
    rw [h1]
  rw [h]
  exact ENNReal.ofReal_ne_top

lemma tendsto_outer :
    Tendsto (fun m => ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) * Jn m y)
      atTop (𝓝 (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) * Jlim y)) := by
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (y * Real.exp (-(y / 2))) := by fun_prop
  refine tendsto_lintegral_of_dominated_convergence
    (fun y => ENNReal.ofReal (y * Real.exp (-(y / 2)))) (fun m => hm.mul (measurable_Jn m))
    (fun m => ?_) lint_bound ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
    calc ENNReal.ofReal (y * Real.exp (-(y / 2))) * Jn m y
        ≤ ENNReal.ofReal (y * Real.exp (-(y / 2))) * 1 := mul_le_mul' le_rfl (Jn_le_one hy m)
      _ = ENNReal.ofReal (y * Real.exp (-(y / 2))) := mul_one _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
    exact ENNReal.Tendsto.const_mul (tendsto_Jn hy) (Or.inr ENNReal.ofReal_ne_top)

/-! ### The value of the limit -/

lemma chiSq5_pos : ∀ᵐ Y ∂chiSq5, 0 < Y := by
  have h : ∀ᵐ Y ∂(volume.restrict (Ioi (0 : ℝ))), 0 < Y := ae_restrict_mem measurableSet_Ioi
  unfold chiSq5
  rw [gammaMeasure_restrict]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

lemma inner_value {Y : ℝ} (hY : 0 < Y) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) *
        ENNReal.ofReal (Real.exp (-(y / Y / 2))) =
      ENNReal.ofReal (4 * (Y / (1 + Y)) ^ 2) := by
  have hY1 : (0 : ℝ) < 1 + Y := by linarith
  have hr : 0 < (1 + Y) / (2 * Y) := by positivity
  have h1 : (1 / ((1 + Y) / (2 * Y))) ^ 2 = 4 * (Y / (1 + Y)) ^ 2 := by
    rw [one_div_div]
    ring
  rw [← h1, ← lint_two hr]
  refine lintegral_congr fun y => ?_
  have h2 : y / 2 + y / Y / 2 = (1 + Y) / (2 * Y) * y := by
    have h3 : Y * Y⁻¹ = 1 := mul_inv_cancel₀ hY.ne'
    rw [div_eq_mul_inv y Y, div_eq_mul_inv (1 + Y), mul_inv]
    linear_combination (-(y / 2)) * h3
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, ← neg_add, h2]

lemma integrable_ratio : Integrable (fun Y : ℝ => (Y / (1 + Y)) ^ 2) chiSq5 := by
  refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (chiSq5_nonneg.mono fun y hy => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))

lemma outer_value :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) * Jlim y =
      ENNReal.ofReal (4 * ∫ Y, (Y / (1 + Y)) ^ 2 ∂chiSq5) := by
  let H : ℝ → ℝ → ℝ≥0∞ := fun y Y =>
    ENNReal.ofReal (y * Real.exp (-(y / 2))) * ENNReal.ofReal (Real.exp (-(y / Y / 2)))
  have hH : Measurable (Function.uncurry H) := by
    change Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Real.exp (-(p.1 / 2))) *
      ENNReal.ofReal (Real.exp (-(p.1 / p.2 / 2)))
    fun_prop
  have h1 : ∀ y : ℝ, ENNReal.ofReal (y * Real.exp (-(y / 2))) * Jlim y =
      ∫⁻ Y, H y Y ∂chiSq5 := fun y =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have h2 : ∫⁻ y in Ioi (0 : ℝ), ∫⁻ Y, H y Y ∂chiSq5 =
      ∫⁻ Y, (∫⁻ y in Ioi (0 : ℝ), H y Y) ∂chiSq5 :=
    lintegral_lintegral_swap hH.aemeasurable
  have h3 : ∫⁻ Y, (∫⁻ y in Ioi (0 : ℝ), H y Y) ∂chiSq5 =
      ∫⁻ Y, ENNReal.ofReal (4 * (Y / (1 + Y)) ^ 2) ∂chiSq5 :=
    lintegral_congr_ae (chiSq5_pos.mono fun Y hY => inner_value hY)
  have h4 : ENNReal.ofReal (∫ Y, 4 * (Y / (1 + Y)) ^ 2 ∂chiSq5) =
      ∫⁻ Y, ENNReal.ofReal (4 * (Y / (1 + Y)) ^ 2) ∂chiSq5 :=
    ofReal_integral_eq_lintegral_ofReal (integrable_ratio.const_mul 4)
      (ae_of_all _ fun Y => mul_nonneg (by norm_num) (sq_nonneg _))
  rw [lintegral_congr h1, h2, h3, ← h4, integral_const_mul]

lemma tendsto_front :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (16 * ((m : ℝ) + 2))) atTop (𝓝 (1 / 16)) := by
  have h2 : Tendsto (fun m : ℕ => (1 / 16 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 16 : ℝ)).comp (tendsto_add_atTop_nat 2)
  have h3 : Tendsto (fun m : ℕ => (1 / 16 : ℝ) - 1 / 16 / ((m + 2 : ℕ) : ℝ)) atTop
      (𝓝 (1 / 16 - 0)) := tendsto_const_nhds.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun m => ?_
  have hd : ((m : ℝ) + 2) * ((m : ℝ) + 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hc : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by simp
  rw [hc, div_eq_mul_inv (1 / 16 : ℝ) ((m : ℝ) + 2), div_eq_mul_inv ((m : ℝ) + 1), mul_inv]
  linear_combination (-(1 / 16 : ℝ)) * hd

/-- **Paper Lemma 8.** -/
theorem tendsto_kapM : Tendsto kapM atTop
    (𝓝 (ENNReal.ofReal (1 / 4 * ∫ Y, (Y / (1 + Y)) ^ 2 ∂chiSq5))) := by
  have hb : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) * Jlim y ≠ ∞ := by
    rw [outer_value]
    exact ENNReal.ofReal_ne_top
  have h1 := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal tendsto_front) (Or.inr hb) tendsto_outer (Or.inr ENNReal.ofReal_ne_top)
  have h2 : ENNReal.ofReal (1 / 16) *
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y * Real.exp (-(y / 2))) * Jlim y =
      ENNReal.ofReal (1 / 4 * ∫ Y, (Y / (1 + Y)) ^ 2 ∂chiSq5) := by
    rw [outer_value, ← ENNReal.ofReal_mul (by norm_num)]
    refine congrArg ENNReal.ofReal ?_
    ring
  rw [h2] at h1
  exact h1.congr fun m => (kapM_eq m).symm

/-- The same in `ℝ`, indexed by the dimension `d`. -/
theorem tendsto_kapM_toReal : Tendsto (fun d : ℕ => (kapM (d - 2)).toReal) atTop
    (𝓝 (1 / 4 * ∫ Y, (Y / (1 + Y)) ^ 2 ∂chiSq5)) := by
  have h0 : 0 ≤ 1 / 4 * ∫ Y, (Y / (1 + Y)) ^ 2 ∂chiSq5 :=
    mul_nonneg (by norm_num) (integral_nonneg fun Y => sq_nonneg _)
  have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (tendsto_kapM.comp (tendsto_sub_atTop_nat 2))
  rw [ENNReal.toReal_ofReal h0] at h1
  exact h1

end B301Lim

#print axioms B301Lim.tendsto_kapM
#print axioms B301Lim.tendsto_kapM_toReal
