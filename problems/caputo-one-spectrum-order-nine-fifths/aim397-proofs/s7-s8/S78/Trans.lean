import S78.Eval

/-!
# The family `lam ℓ s ∈ L²(0,1)`, `lam ℓ s (t) = t^{-1/2} Re ℓ(log t - log s)`

For `ℓ ∈ L²(ℝ)` it is bounded and continuous in `s > 0`.  Parseval's formula expresses the
corresponding element `(0, lam ℓ s)` of `X` through the Fourier transform of `ℓ`.
-/

open MeasureTheory Set Filter Topology FourierTransform

namespace AIM397.S78

open AIM397.Assembly

local notation "μ₀" => (volume.restrict (Ioo (0 : ℝ) 1) : Measure ℝ)

/-- The `L²` Fourier transform is given by the integral on `L¹ ∩ L²`. -/
lemma fourier_toLp {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕 (h2.toLp f) : Lp (α := ℝ) ℂ 2) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgs => ?_
  let φ : SchwartzMap ℝ ℂ := (hgs.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hφe : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have e := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e
  have e2 : ∫ x, (𝓕 φ) x • (h2.toLp f : ℝ → ℂ) x = ∫ x, (𝓕 (φ : ℝ → ℂ)) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]; rfl
  have e3 : ∫ x, (𝓕 (φ : ℝ → ℂ)) x • f x = ∫ x, φ x • (𝓕 f) x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)) Real.continuous_fourierChar
      (by exact continuous_inner) φ.integrable h1
    rw [flip_innerₗ] at this
    exact this
  have e4 := e.symm.trans (e2.trans e3)
  simpa only [hφe, Complex.real_smul, smul_eq_mul] using e4

/-! ## Pulling back by the logarithm -/

lemma exp_image : Real.exp '' Iio 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Real.exp_pos z, Real.exp_lt_one_iff.2 hz⟩
  · rintro ⟨h0, h1⟩
    exact ⟨Real.log t, Real.log_neg h0 h1, Real.exp_log h0⟩

lemma log_qmp : Measure.QuasiMeasurePreserving Real.log μ₀ volume := by
  refine ⟨Real.measurable_log, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply Real.measurable_log hN, Measure.restrict_apply (Real.measurable_log hN)]
  have h1 : volume (Real.exp '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      Real.differentiable_exp.differentiableOn h0
  refine measure_mono_null (fun t ht => ?_) h1
  exact ⟨Real.log t, ht.1, Real.exp_log ht.2.1⟩

/-- `t ↦ t^{-1/2} Re f(log t)`. -/
noncomputable def pull (f : ℝ → ℂ) (t : ℝ) : ℝ := t ^ (-(1 / 2) : ℝ) * (f (Real.log t)).re

lemma pull_meas {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (pull f) μ₀ :=
  (by fun_prop : Measurable fun t : ℝ => t ^ (-(1 / 2) : ℝ)).aestronglyMeasurable.mul
    (Complex.continuous_re.comp_aestronglyMeasurable (hf.comp_quasiMeasurePreserving log_qmp))

lemma pull_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) : pull f =ᵐ[μ₀] pull g := by
  filter_upwards [log_qmp.ae_eq_comp h] with t ht
  simp only [Function.comp] at ht
  simp only [pull, ht]

lemma eLpNorm_pull (f : ℝ → ℂ) : eLpNorm (pull f) 2 μ₀ ≤ eLpNorm f 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← exp_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iio
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt) Real.exp_injective.injOn]
  refine (lintegral_mono fun z => ?_).trans (setLIntegral_le_lintegral _ _)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  have hz := Real.exp_pos z
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (Real.exp z ^ (-(1 / 2) : ℝ)) ^ 2 = (Real.exp z)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le, ← Real.rpow_neg_one]; norm_num
  rw [abs_of_pos hz, pull, Real.log_exp, norm_mul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, e, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

lemma memLp_pull {f : ℝ → ℂ} (hf : MemLp f 2 volume) : MemLp (pull f) 2 μ₀ :=
  ⟨pull_meas hf.1, (eLpNorm_pull f).trans_lt hf.2⟩

/-- `f ↦ pull f` on `L²`. -/
noncomputable def pullL : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 μ₀ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_pull (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        refine (pull_congr (Lp.coeFn_add f g)).trans (.of_forall fun t => ?_)
        simp [pull, mul_add]
      map_smul' := fun r f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        refine (pull_congr (Lp.coeFn_smul r f)).trans (.of_forall fun t => ?_)
        simp [pull]; ring }
    1 fun f => by
      rw [one_mul]
      change ‖(memLp_pull (Lp.memLp f)).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_pull f)

lemma pullL_ae (f : Lp ℂ 2 (volume : Measure ℝ)) : pullL f =ᵐ[μ₀] pull f :=
  (memLp_pull (Lp.memLp f)).coeFn_toLp

lemma norm_pullL_le (f : Lp ℂ 2 (volume : Measure ℝ)) : ‖pullL f‖ ≤ ‖f‖ := by
  simpa using (LinearMap.mkContinuous_norm_le _ zero_le_one _ : ‖pullL‖ ≤ 1) |> fun h =>
    pullL.le_of_opNorm_le h f

/-- `lam ℓ s (t) = t^{-1/2} Re ℓ(log t - log s)`. -/
noncomputable def lam (l : Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) : Lp ℝ 2 μ₀ :=
  pullL (DomAddAct.mk (-Real.log s) +ᵥ l)

lemma norm_lam_le (l : Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) : ‖lam l s‖ ≤ ‖l‖ :=
  (norm_pullL_le _).trans (DomAddAct.norm_vadd_Lp _ _).le

lemma continuousOn_lam (l : Lp ℂ 2 (volume : Measure ℝ)) : ContinuousOn (lam l) (Ioi 0) := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have h : Continuous fun c : ℝ => (DomAddAct.mk c +ᵥ l : Lp ℂ 2 (volume : Measure ℝ)) :=
    DomAddAct.continuous_mk.vadd continuous_const
  exact pullL.continuous.comp_continuousOn (h.comp_continuousOn
    (Real.continuousOn_log.mono fun s (hs : 0 < s) => hs.ne').neg)

lemma lam_ae (l : Lp ℂ 2 (volume : Measure ℝ)) (s : ℝ) :
    ∀ᵐ t ∂μ₀, lam l s t = t ^ (-(1 / 2) : ℝ) * (l (Real.log t - Real.log s)).re := by
  filter_upwards [pullL_ae (DomAddAct.mk (-Real.log s) +ᵥ l),
    pull_congr (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-Real.log s)) l)] with t h1 h2
  rw [lam, h1, h2, pull]
  congr 3
  change -Real.log s + Real.log t = _
  rw [neg_add_eq_sub]

/-! ## The function in `X` with coordinates `(0, lam ℓ s)` -/

lemma exp_shift_image (σ τ : ℝ) :
    (fun z => Real.exp (z + σ)) '' Iio (τ - σ) = Ioo 0 (Real.exp τ) := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz : z < τ - σ := hz
    exact ⟨Real.exp_pos _, Real.exp_lt_exp.2 (by linarith)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Real.log t - σ, ?_, by simp [Real.exp_log h0]⟩
    have := (Real.log_lt_iff_lt_exp h0).2 h1
    change Real.log t - σ < τ - σ; linarith

/-- The half-line exponential `1_{z<τ} e^{κz}`. -/
noncomputable def gexp (κ τ : ℝ) : ℝ → ℂ :=
  (Iic τ).indicator fun z => Complex.exp ((κ : ℂ) * z)

lemma gexp_integrable {κ : ℝ} (hκ : 0 < κ) (τ : ℝ) : Integrable (gexp κ τ) := by
  rw [gexp, integrable_indicator_iff measurableSet_Iic]
  exact integrableOn_exp_mul_complex_Iic (by simpa using hκ) τ

lemma gexp_memLp {κ : ℝ} (hκ : 0 < κ) (τ : ℝ) : MemLp (gexp κ τ) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (gexp_integrable hκ τ).1]
  refine (gexp_integrable (κ := 2 * κ) (by positivity) τ).norm.congr (.of_forall fun z => ?_)
  simp only [gexp]
  by_cases hz : z ∈ Iic τ
  · rw [indicator_of_mem hz, indicator_of_mem hz, Complex.norm_exp, Complex.norm_exp, sq,
      ← Real.exp_add]
    congr 1; simp; ring
  · simp [indicator_of_notMem hz]

lemma fourier_gexp {κ : ℝ} (hκ : 0 < κ) (τ ξ : ℝ) :
    𝓕 (gexp κ τ) ξ = Complex.exp (((κ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) * τ) /
      ((κ : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_exp_mul_complex_Iic (by simpa using hκ),
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [gexp]
  by_cases hz : z ∈ Iic τ
  · rw [indicator_of_mem hz, indicator_of_mem hz, smul_eq_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [indicator_of_notMem hz]

/-- Parseval: `∫_{z<τ} e^{κz} ℓ(z) dz = ∫ σ(ξ) e^{(κ+2πiξ)τ}/(κ+2πiξ) dξ` if `𝓕 ℓ = σ`. -/
lemma parseval {κ : ℝ} (hκ : 0 < κ) (τ : ℝ) {σ : ℝ → ℂ} (hσ : MemLp σ 2) :
    ∫ z in Iic τ, Complex.exp ((κ : ℂ) * z) * (𝓕⁻ (hσ.toLp σ) : Lp (α := ℝ) ℂ 2) z =
      ∫ ξ : ℝ, σ ξ * (Complex.exp (((κ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * τ) /
        ((κ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I)) := by
  set l : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hσ.toLp σ) with hl
  have h := Lp.inner_fourier_eq ((gexp_memLp hκ τ).toLp _) l
  rw [hl, FourierInvPair.fourier_fourierInv_eq, ← hl, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def] at h
  have e1 : ∫ z, inner ℂ ((gexp_memLp hκ τ).toLp _ z) (l z) =
      ∫ z in Iic τ, Complex.exp ((κ : ℂ) * z) * l z := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae ?_
    filter_upwards [(gexp_memLp hκ τ).coeFn_toLp] with z hz
    rw [hz, gexp, RCLike.inner_apply]
    by_cases hz : z ∈ Iic τ
    · rw [indicator_of_mem hz, indicator_of_mem hz, ← Complex.exp_conj, mul_comm]
      simp
    · simp [indicator_of_notMem hz]
  rw [← e1, ← h]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toLp (gexp_integrable hκ τ) (gexp_memLp hκ τ), hσ.coeFn_toLp] with ξ a1 a2
  rw [a1, a2, fourier_gexp hκ, RCLike.inner_apply, map_div₀, ← Complex.exp_conj]
  have h2 : (starRingEnd ℂ) 2 = 2 := RCLike.conj_ofNat 2
  simp [sub_eq_add_neg, h2]

lemma exp_mul_integrable {κ : ℝ} (hκ : 0 < κ) (τ : ℝ) (l : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (fun z : ℝ => Complex.exp ((κ : ℂ) * z) * l z) (Iic τ) := by
  rw [← integrable_indicator_iff measurableSet_Iic]
  refine ((gexp_memLp hκ τ).integrable_mul (Lp.memLp l)).congr (.of_forall fun z => ?_)
  simp only [gexp, Pi.mul_apply]
  by_cases hz : z ∈ Iic τ
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

/-- The function on `[0,1]` with coordinates `(0, lam ℓ s)`. -/
lemma toFun_lam {δ : ℝ} (h : δ < 1 / 2) (l : Lp ℂ 2 (volume : Measure ℝ)) {s t : ℝ} (hs : 0 < s)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    toFun δ (0, lam l s) t = s ^ (1 / 2 - δ) *
      (∫ z in Iic (Real.log t - Real.log s), Complex.exp (((1 / 2 - δ : ℝ) : ℂ) * z) * l z).re := by
  have hκ : 0 < 1 / 2 - δ := by linarith
  have e1 : toFun δ (0, lam l s) t =
      ∫ u in Ioo (0 : ℝ) t, u ^ (-δ - 1 / 2) * (l (Real.log u - Real.log s)).re := by
    simp only [toFun, zero_add]
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) (lam_ae l s)
    filter_upwards [this, ae_restrict_mem measurableSet_Ioo] with u hu hu0
    rw [hu, ← mul_assoc, ← Real.rpow_add hu0.1]; rfl
  have e2 := exp_mul_integrable hκ (Real.log t - Real.log s) l
  have e3 : (∫ z in Iic (Real.log t - Real.log s),
      Complex.exp (((1 / 2 - δ : ℝ) : ℂ) * z) * l z).re =
      ∫ z in Iio (Real.log t - Real.log s), Real.exp ((1 / 2 - δ) * z) * (l z).re := by
    rw [← integral_Iic_eq_integral_Iio]
    have := Complex.reCLM.integral_comp_comm e2
    simp only [Complex.reCLM_apply] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  rw [e1, e3, ← integral_const_mul]
  conv_lhs => rw [← Real.exp_log ht.1, ← exp_shift_image (Real.log s)]
  rw [integral_image_eq_integral_abs_deriv_smul (f' := fun z => Real.exp (z + Real.log s))
    measurableSet_Iio
    (fun z _ => by simpa using (((hasDerivAt_id z).add_const (Real.log s)).exp).hasDerivWithinAt)
    (fun x _ y _ hxy => by simpa using hxy)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [Real.log_exp, add_sub_cancel_right, abs_of_pos (Real.exp_pos _), smul_eq_mul, ← mul_assoc,
    ← mul_assoc]
  congr 1
  rw [← Real.exp_mul, ← Real.exp_add, Real.rpow_def_of_pos hs, ← Real.exp_add]
  congr 1; ring

end AIM397.S78
