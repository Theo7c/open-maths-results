/- Part 3: the chi-squared law with 5 degrees of freedom and the constant
`(1/3) E[(Y/(1+Y))²] = 1/2 - (4/9) √(πe/2) erfc(1/√2)`. -/
import B301Sharp.Laplace

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace B301Sharp

noncomputable section

/-- The chi-squared law with 5 degrees of freedom: the Gamma law of shape `5/2` and rate `1/2`. -/
def chiSq5 : Measure ℝ := gammaMeasure (5 / 2) (1 / 2)

instance : IsProbabilityMeasure chiSq5 :=
  isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

/-! ### The chi-squared law with 5 degrees of freedom -/

/-- Integrals against `chiSq5` are integrals against the usual density. -/
theorem integral_chiSq5 (f : ℝ → ℝ) :
    ∫ y, f y ∂chiSq5 = ∫ y in Ioi (0 : ℝ),
      (1 / 2) ^ (5 / 2 : ℝ) / Real.Gamma (5 / 2) * y ^ (3 / 2 : ℝ) * Real.exp (-(y / 2)) * f y := by
  unfold chiSq5 gammaMeasure
  have hpdf : gammaPDF (5 / 2) (1 / 2) = fun x => ENNReal.ofReal (gammaPDFReal (5 / 2) (1 / 2) x) := rfl
  rw [hpdf, integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal _ _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [gammaPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num) (by norm_num) y)]
  by_cases hy : 0 ≤ y
  · rw [indicator_of_mem (mem_Ici.mpr hy), gammaPDFReal, if_pos hy]
    norm_num
    left
    left
    ring_nf
  · rw [indicator_of_notMem (fun h => hy (mem_Ici.mp h)), gammaPDFReal, if_neg hy, zero_mul]

theorem laplace_chiSq5 {s : ℝ} (hs : 0 ≤ s) :
    ∫ y, Real.exp (-(s * y)) ∂chiSq5 = (√(1 + 2 * s))⁻¹ ^ 5 := by
  have hp : (0 : ℝ) < 1 / 2 + s := by linarith
  have h1 : (0 : ℝ) < 1 + 2 * s := by linarith
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 5 / 2) (by norm_num) hp
  have hG : Real.Gamma (5 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [integral_chiSq5]
  have e : ∀ y : ℝ, (1 / 2) ^ (5 / 2 : ℝ) / Real.Gamma (5 / 2) * y ^ (3 / 2 : ℝ)
      * Real.exp (-(y / 2)) * Real.exp (-(s * y))
      = (1 / 2) ^ (5 / 2 : ℝ) / Real.Gamma (5 / 2)
        * (y ^ ((5 / 2 : ℝ) - 1) * Real.exp (-((1 / 2 + s) * y))) := by
    intro y
    rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, mul_assoc, ← Real.exp_add,
      show -(y / 2) + -(s * y) = -((1 / 2 + s) * y) by ring, mul_assoc]
  simp_rw [e]
  rw [integral_const_mul, h]
  have e2 : (√(1 + 2 * s))⁻¹ ^ 5 = (1 / (1 + 2 * s)) ^ (5 / 2 : ℝ) := by
    rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div]
    norm_num
  rw [e2, div_mul_eq_mul_div, div_eq_iff hG, ← mul_assoc,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  congr 2
  field_simp

theorem chiSq5_nonneg : ∀ᵐ y ∂chiSq5, 0 ≤ y := by
  unfold chiSq5 gammaMeasure
  have hpdf : gammaPDF (5 / 2) (1 / 2) = fun x => ENNReal.ofReal (gammaPDFReal (5 / 2) (1 / 2) x) := rfl
  rw [hpdf, ae_withDensity_iff (measurable_gammaPDFReal _ _).ennreal_ofReal]
  refine ae_of_all _ fun y hy => ?_
  by_contra h
  exact hy (gammaPDF_of_neg (not_le.mp h))

/-- `E (Y/(1+Y))² = 3/2 - (4/3) √(πe/2) erfc(1/√2)`. -/
theorem integral_ratio_chiSq5 :
    ∫ y, (y / (1 + y)) ^ 2 ∂chiSq5
      = 3 / 2 - 4 / 3 * (√(Real.pi * Real.exp 1 / 2) * erfc (1 / √2)) :=
  integral_ratio_of_laplace chiSq5 measurable_id chiSq5_nonneg fun _ hs => laplace_chiSq5 hs

/-- **The constant.** `(1/3) E (Y/(1+Y))² = 1/2 - (4/9) √(πe/2) erfc(1/√2)`. -/
theorem sharp_constant :
    1 / 3 * ∫ y, (y / (1 + y)) ^ 2 ∂chiSq5
      = 1 / 2 - 4 / 9 * √(Real.pi * Real.exp 1 / 2) * erfc (1 / √2) := by
  rw [integral_ratio_chiSq5]; ring

/-- The same identity with the density written out. -/
theorem sharp_constant_explicit :
    1 / 3 * ∫ y in Ioi (0 : ℝ), (1 / 2) ^ (5 / 2 : ℝ) / Real.Gamma (5 / 2) * y ^ (3 / 2 : ℝ)
        * Real.exp (-(y / 2)) * (y / (1 + y)) ^ 2
      = 1 / 2 - 4 / 9 * √(Real.pi * Real.exp 1 / 2)
        * (2 / √Real.pi * ∫ t in Ioi (1 / √2), Real.exp (-t ^ 2)) := by
  rw [← integral_chiSq5]; exact sharp_constant

/-- The constant is positive. -/
theorem sharp_constant_pos :
    0 < 1 / 4 - 2 / 9 * √(Real.pi * Real.exp 1 / 2) * erfc (1 / √2) := by
  have h := sharp_constant
  have hi : Integrable (fun y : ℝ => (y / (1 + y)) ^ 2) chiSq5 := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (chiSq5_nonneg.mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have hpos : 0 < ∫ y, (y / (1 + y)) ^ 2 ∂chiSq5 := by
    refine lt_of_le_of_ne (integral_nonneg fun y => sq_nonneg _) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hi).mp h0.symm
    have h2 : ∀ᵐ y ∂chiSq5, y = 0 := by
      filter_upwards [h1, chiSq5_nonneg] with y hy h3
      have h4 : y / (1 + y) = 0 := pow_eq_zero_iff two_ne_zero |>.mp hy
      rcases div_eq_zero_iff.mp h4 with h5 | h5
      · exact h5
      · linarith
    have h3 := laplace_chiSq5 (s := 3 / 2) (by norm_num)
    have h4 : ∫ y, Real.exp (-(3 / 2 * y)) ∂chiSq5 = 1 := by
      rw [integral_congr_ae (h2.mono fun y hy => by simp only [hy, mul_zero, neg_zero,
        Real.exp_zero] : _ =ᵐ[chiSq5] fun _ => (1 : ℝ))]
      simp
    have h5 : √(1 + 2 * (3 / 2 : ℝ)) = 2 := by
      rw [show (1 + 2 * (3 / 2 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    rw [h4, h5] at h3
    norm_num at h3
  linarith

end

end B301Sharp

#check @B301Sharp.sharp_constant_explicit
#print axioms B301Sharp.sharp_constant
#print axioms B301Sharp.sharp_constant_explicit
#print axioms B301Sharp.sharp_constant_pos
#print axioms B301Sharp.integral_ratio_of_laplace
