import S56.Fourier
import S56.XSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Dilation operators on `L²(0,1)`

For a finite measure `μ` on `[0,∞)` let `D_μ f(t) = ∫ f(t e^{-y}) e^{-y/2} dμ(y)`.  With
`t = e^{-x}` this is the operator of `Fourier.lean`, and it is "forward": its value at `t` only
uses `f` on `(0,t]`.  So the equation `D_μ g = D_ν f` can be solved on `(0,1)`.
-/

open MeasureTheory Set

namespace AIM397.S56

/-- `L²(0,1)`. -/
abbrev H1 : Type := Lp ℝ 2 I01

/-! ## Null sets and the change of variables `t = e^{-x}` -/

lemma image_exp : (fun x : ℝ => Real.exp (-x)) '' Ioi 0 = Ioo 0 1 := by
  ext t; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Real.exp_pos _, by simpa using hx⟩
  · rintro ⟨h0, h1⟩
    exact ⟨-Real.log t, by simpa using Real.log_neg h0 h1, by simp [Real.exp_log h0]⟩

lemma lintegral_exp (F : ℝ → ENNReal) :
    ∫⁻ t, F t ∂I01 = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * F (Real.exp (-x)) := by
  change ∫⁻ t in Ioo (0 : ℝ) 1, F t = _
  rw [← image_exp, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun x => -Real.exp (-x)) (fun x _ => ?_) (fun x _ y _ h => ?_)]
  · simp only [abs_neg, abs_of_pos (Real.exp_pos _)]
  · have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x :=
      (hasDerivAt_neg x).exp.congr_deriv (by ring)
    exact h2.hasDerivWithinAt
  · simpa using h

/-- a.e. on `ℝ` passes to a.e. `t` through `x = -log t`. -/
lemma ae_log {P : ℝ → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ t ∂I01, P (-Real.log t) := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := fun x : ℝ => Real.exp (-x)) (s := {x | ¬P x}) (by fun_prop) (ae_iff.1 h))
  intro t ht
  simp only [mem_ofPred_eq, Classical.not_imp] at ht
  exact ⟨-Real.log t, ht.2, by simp [Real.exp_log ht.1.1]⟩

/-- a.e. on `(0,1)` passes to a.e. `x > 0` through `t = e^{-x}`. -/
lemma ae_exp {P : ℝ → Prop} (h : ∀ᵐ t ∂I01, P t) : ∀ᵐ x : ℝ, 0 < x → P (Real.exp (-x)) := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h
  rw [ae_iff]
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := fun t : ℝ => -Real.log t) (s := {t | ¬(t ∈ Ioo (0 : ℝ) 1 → P t)}) ?_ h)
  · intro x hx
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    refine ⟨Real.exp (-x), ?_, by simp⟩
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨⟨Real.exp_pos _, by simpa using hx.1⟩, hx.2⟩
  · intro t ht
    simp only [mem_ofPred_eq, Classical.not_imp] at ht
    exact ((Real.differentiableAt_log ht.1.1.ne').neg).differentiableWithinAt

/-- a.e. on `(0,1)` passes to a.e. dilate. -/
lemma ae_dil (μ : Measure ℝ) [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂I01, P t) : ∀ᵐ t ∂I01, ∀ᵐ y ∂μ, P (t * Real.exp (-y)) := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hy : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [ae_iff]; simpa [Iio] using h0
  have h1 : ∀ᵐ y ∂μ, ∀ᵐ t ∂I01, t * Real.exp (-y) ∉ N := by
    filter_upwards [hy] with y hy
    have hN1 : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → t ∉ N := by
      rw [← ae_restrict_iff' measurableSet_Ioo, ae_iff]; simpa using hN0
    have hq : Measure.QuasiMeasurePreserving (fun t : ℝ => t * Real.exp (-y)) := by
      refine ⟨by fun_prop, ?_⟩
      rw [Real.map_volume_mul_right (Real.exp_pos _).ne']
      exact Measure.smul_absolutelyContinuous
    refine (ae_restrict_iff' measurableSet_Ioo).2 ((hq.ae hN1).mono fun t ht h2 => ht ⟨?_, ?_⟩)
    · exact mul_pos h2.1 (Real.exp_pos _)
    · have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact (mul_le_of_le_one_right h2.1.le this).trans_lt h2.2
  have hm : MeasurableSet {q : ℝ × ℝ | q.2 * Real.exp (-q.1) ∉ N} :=
    (hN.preimage (by fun_prop : Measurable fun q : ℝ × ℝ => q.2 * Real.exp (-q.1))).compl
  have h2 := (Measure.ae_ae_comm (p := fun y t => t * Real.exp (-y) ∉ N) hm).1 h1
  exact h2.mono fun t ht => ht.mono fun y hy => by_contra fun h => hy (hsub h)

/-- a.e. on `ℝ` passes to a.e. translate. -/
lemma ae_tr (μ : Measure ℝ) [IsFiniteMeasure μ] {P : ℝ → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ x : ℝ, ∀ᵐ y ∂μ, P (x + y) := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hm : MeasurableSet {q : ℝ × ℝ | q.2 + q.1 ∉ N} :=
    (hN.preimage (by fun_prop : Measurable fun q : ℝ × ℝ => q.2 + q.1)).compl
  have h1 : ∀ᵐ y ∂μ, ∀ᵐ x : ℝ, x + y ∉ N := .of_forall fun y =>
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 hN0)
  have h2 := (Measure.ae_ae_comm (p := fun y x => x + y ∉ N) hm).1 h1
  exact h2.mono fun t ht => ht.mono fun y hy => by_contra fun h => hy (hsub h)

/-! ## The two transfer operators -/

lemma eLpNorm_two_le {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {m : Measure α} {n : Measure β} {f : α → E}
    {g : β → F} (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂m ≤ ∫⁻ x, ‖g x‖ₑ ^ 2 ∂n) :
    eLpNorm f 2 m ≤ (1 : NNReal) * eLpNorm g 2 n := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_one, one_mul]
  gcongr

lemma exists_U : ∃ U : H1 →L[ℝ] H, ∀ f : H1, U f =ᵐ[volume] fun x =>
    (Ioi (0 : ℝ)).indicator (fun x => ((Real.exp (-x / 2) * f (Real.exp (-x)) : ℝ) : ℂ)) x := by
  have hb : ∀ f : H1, ∫⁻ x, ‖(Ioi (0 : ℝ)).indicator
      (fun x => ((Real.exp (-x / 2) * f (Real.exp (-x)) : ℝ) : ℂ)) x‖ₑ ^ 2 ≤
        ∫⁻ t, ‖f t‖ₑ ^ 2 ∂I01 := by
    intro f
    rw [lintegral_exp, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hx]
      refine le_of_eq ?_
      have e : ENNReal.ofReal (Real.exp (-x)) = ENNReal.ofReal (Real.exp (-x / 2)) ^ 2 := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [e, ← mul_pow, Complex.ofReal_mul, enorm_mul]
      congr 2
      · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      · rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
    · simp [indicator_of_notMem hx]
  refine exists_clm (𝕜 := ℝ) (E := ℝ) (F := ℂ) (m := I01) (n := volume) (fun f x => (Ioi (0 : ℝ)).indicator
    (fun x => ((Real.exp (-x / 2) * f (Real.exp (-x)) : ℝ) : ℂ)) x) 1 (fun f g h => ?_)
    (fun f g => .of_forall fun x => ?_) (fun a f => .of_forall fun x => ?_) (fun f => ⟨?_, ?_⟩)
    fun f => eLpNorm_two_le (hb f)
  · filter_upwards [ae_exp h] with x hx
    by_cases h0 : x ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem h0, hx h0]
    · simp only [indicator_of_notMem h0]
  · by_cases h0 : x ∈ Ioi (0 : ℝ) <;> simp [h0, mul_add]
  · by_cases h0 : x ∈ Ioi (0 : ℝ)
    · simp only [Pi.smul_apply, indicator_of_mem h0, smul_eq_mul, Complex.real_smul]
      push_cast; ring
    · simp [h0]
  · refine (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
    refine Measurable.indicator ?_ measurableSet_Ioi
    have := (Lp.stronglyMeasurable f).measurable
    fun_prop
  · exact (eLpNorm_two_le (hb f)).trans_lt (ENNReal.mul_lt_top (by simp) (Lp.memLp f).2)

lemma exists_V : ∃ V : H →L[ℝ] H1, ∀ w : H, V w =ᵐ[I01] fun t =>
    t ^ (-(1 / 2) : ℝ) * (w (-Real.log t)).re := by
  have hb : ∀ w : H, ∫⁻ t, ‖t ^ (-(1 / 2) : ℝ) * (w (-Real.log t)).re‖ₑ ^ 2 ∂I01 ≤
      ∫⁻ x, ‖w x‖ₑ ^ 2 := by
    intro w
    rw [lintegral_exp]
    refine le_trans ?_ (setLIntegral_le_lintegral (Ioi (0 : ℝ)) _)
    refine lintegral_mono fun x => ?_
    dsimp only
    have e : ENNReal.ofReal (Real.exp (-x)) * ‖Real.exp (-x) ^ (-(1 / 2) : ℝ)‖ₑ ^ 2 = 1 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ← Real.exp_mul,
        ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp; ring
    rw [enorm_mul, mul_pow, ← mul_assoc, e, one_mul, Real.log_exp, neg_neg]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
  refine exists_clm (𝕜 := ℝ) (E := ℂ) (F := ℝ) (m := volume) (n := I01) (fun w t => t ^ (-(1 / 2) : ℝ) * (w (-Real.log t)).re) 1 (fun f g h => ?_)
    (fun f g => .of_forall fun x => ?_) (fun a f => .of_forall fun x => ?_) (fun f => ⟨?_, ?_⟩)
    fun f => eLpNorm_two_le (hb f)
  · filter_upwards [ae_log h] with x hx
    rw [hx]
  · simp [mul_add]
  · simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.re_ofReal_mul]; ring
  · refine (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
    have := (Lp.stronglyMeasurable f).measurable
    fun_prop
  · exact (eLpNorm_two_le (hb f)).trans_lt (ENNReal.mul_lt_top (by simp) (Lp.memLp f).2)

/-! ## Dilation operators -/

/-- `D_μ f(t) = ∫ f(t e^{-y}) e^{-y/2} dμ(y)`. -/
noncomputable def Dil (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y, f (t * Real.exp (-y)) * Real.exp (-y / 2) ∂μ

lemma rpow_half {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Real.exp (-(-Real.log t + y) / 2) = t ^ (1 / 2 : ℝ) * Real.exp (-y / 2) := by
  rw [Real.rpow_def_of_pos ht, ← Real.exp_add]; congr 1; ring

lemma exp_log_add {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Real.exp (-(-Real.log t + y)) = t * Real.exp (-y) := by
  rw [neg_add, neg_neg, Real.exp_add, Real.exp_log ht]

/-- The transform of `f` along a.e. translate, in terms of `D`. -/
lemma U_shift (ν : Measure ℝ) [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {U : H1 →L[ℝ] H}
    (hU : ∀ f : H1, U f =ᵐ[volume] fun x =>
      (Ioi (0 : ℝ)).indicator (fun x => ((Real.exp (-x / 2) * f (Real.exp (-x)) : ℝ) : ℂ)) x)
    (f : H1) : ∀ᵐ t ∂I01, ∀ᵐ y ∂ν, U f (-Real.log t + y) =
      ((t ^ (1 / 2 : ℝ) * (f (t * Real.exp (-y)) * Real.exp (-y / 2)) : ℝ) : ℂ) := by
  have hy : ∀ᵐ y ∂ν, 0 ≤ y := by rw [ae_iff]; simpa [Iio] using h0
  filter_upwards [ae_log (ae_tr ν (hU f)), ae_restrict_mem measurableSet_Ioo] with t h1 ht
  filter_upwards [h1, hy] with y h2 hy
  have hpos : -Real.log t + y ∈ Ioi (0 : ℝ) := by
    have := Real.log_neg ht.1 ht.2
    exact mem_Ioi.2 (by linarith)
  rw [h2, indicator_of_mem hpos, rpow_half ht.1, exp_log_add ht.1]
  congr 1; ring

/-- For `f ∈ L²(0,1)` the integral `D_μ f(t)` converges absolutely for a.e. `t`. -/
lemma ae_integrable_dil (ν : Measure ℝ) [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) (f : H1) :
    ∀ᵐ t ∂I01, Integrable (fun y => f (t * Real.exp (-y)) * Real.exp (-y / 2)) ν := by
  obtain ⟨U, hU⟩ := exists_U
  filter_upwards [ae_log (ae_integrable_shift ν (U f)), U_shift ν h0 hU f,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  have h3 := ((h1.congr h2).re).const_mul (t ^ (1 / 2 : ℝ))⁻¹
  refine h3.congr (.of_forall fun y => ?_)
  have : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
  simp only [RCLike.ofReal_re, RCLike.re_to_complex, Complex.ofReal_re]
  field_simp

/-- **Solving `D_μ g = D_ν f` on `(0,1)`.** -/
theorem exists_solve01 (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) (C : NNReal)
    (hC : ∀ ξ, ‖sym ν ξ‖ ≤ C * ‖sym μ ξ‖) (h0 : ∀ ξ, sym μ ξ ≠ 0) :
    ∃ R : H1 →L[ℝ] H1, ∀ f : H1, Dil μ (R f) =ᵐ[I01] Dil ν f := by
  obtain ⟨R, hR⟩ := exists_solve μ ν C hC h0
  obtain ⟨U, hU⟩ := exists_U
  obtain ⟨V, hV⟩ := exists_V
  refine ⟨V.comp ((R.restrictScalars ℝ).comp U), fun f => ?_⟩
  set w : H := R (U f)
  have hy : ∀ᵐ y ∂μ, 0 ≤ y := by rw [ae_iff]; simpa [Iio] using hμ
  filter_upwards [ae_log (hR (U f)), ae_log (ae_integrable_shift μ w), U_shift ν hν hU f,
    ae_dil μ hμ (hV w), ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4 ht
  have hp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht.1 _
  have hq : t ^ (-(1 / 2) : ℝ) = (t ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg ht.1.le _
  have e1 : Dil μ (V w) t = (t ^ (1 / 2 : ℝ))⁻¹ * (∫ y, w (-Real.log t + y) ∂μ).re := by
    have : (∫ y, w (-Real.log t + y) ∂μ).re = ∫ y, (w (-Real.log t + y)).re ∂μ :=
      (Complex.reCLM.integral_comp_comm h2).symm
    rw [this, Dil, ← integral_const_mul]
    refine integral_congr_ae (h4.mono fun y hy => ?_)
    dsimp only
    rw [hy]
    have e2 : -Real.log (t * Real.exp (-y)) = -Real.log t + y := by
      rw [Real.log_mul ht.1.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have e3 : (t * Real.exp (-y)) ^ (-(1 / 2) : ℝ) * Real.exp (-y / 2) = (t ^ (1 / 2 : ℝ))⁻¹ := by
      rw [Real.mul_rpow ht.1.le (Real.exp_pos _).le, hq, mul_assoc, ← Real.exp_mul,
        ← Real.exp_add, show -y * -(1 / 2) + -y / 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [e2, ← e3]; ring
  have e4 : (∫ y, (U f) (-Real.log t + y) ∂ν).re = t ^ (1 / 2 : ℝ) * Dil ν f t := by
    rw [integral_congr_ae h3, integral_complex_ofReal, Complex.ofReal_re, integral_const_mul, Dil]
  change Dil μ (V w) t = _
  rw [e1, h1, e4, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

end AIM397.S56
