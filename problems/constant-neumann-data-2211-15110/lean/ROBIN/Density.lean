import ROBIN.Sobolev
import ROBIN.Affine
open MeasureTheory Set Metric Filter
open scoped Real ENNReal ContDiff Topology Convolution

/-! Smooth functions on the plane are dense in `H¹(Ω)` for bounded open convex `Ω`: dilate about an
interior point, then mollify. -/
namespace RobinDisc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma qmp_aff (t : ℝ) (ht : t ≠ 0) (b : ℂ) :
    Measure.QuasiMeasurePreserving (aff t ht b) volume volume :=
  ⟨(aff t ht b).continuous.measurable, by
    rw [map_aff]; exact Measure.smul_absolutelyContinuous⟩

lemma eLpNorm_aff_le {f : ℂ → E} (hm : AEStronglyMeasurable f volume) (t : ℝ) (ht : 1/2 ≤ t) (b : ℂ) :
    eLpNorm (fun z => f (t • z + b)) 2 volume ≤ 2 * eLpNorm f 2 volume := by
  have h0 : t ≠ 0 := by linarith
  have h1 := (aff t h0 b).measurableEmbedding.eLpNorm_map_measure (g := f) (p := 2) (μ := volume)
  change eLpNorm (f ∘ aff t h0 b) 2 volume ≤ _
  rw [← h1, map_aff, eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hm]
  have e12 : ((1:ℝ≥0∞) / 2).toReal = 1 / 2 := by simp
  rw [smul_eq_mul, e12]
  gcongr
  have h2 : (t ^ 2)⁻¹ ≤ 2 ^ 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]; nlinarith
  calc ENNReal.ofReal ((t ^ 2)⁻¹) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (2 ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = 2 := by
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by norm_num)]; simp

/-- Affine maps close to the identity move an `L²` function little. -/
lemma aff_cont {f : ℂ → E} (hf : MemLp f 2 volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ > 0, ∀ t : ℝ, ∀ b : ℂ, |t - 1| < δ → ‖b‖ < δ →
      eLpNorm (fun z => f (t • z + b) - f z) 2 volume ≤ ε := by
  have h4 : ε / 4 ≠ 0 := by simp [hε]
  obtain ⟨ψ, ψs, ψe, ψc, ψm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) h4
  obtain ⟨R, R0, hR⟩ := ψs.isCompact.isBounded.subset_closedBall_lt 0 0
  set B := closedBall (0:ℂ) (2 * R + 2) with hB
  -- choose a uniform bound `η`
  obtain ⟨η, η0, hη⟩ : ∃ η : ℝ, 0 < η ∧
      volume B ^ (1 / (2:ℝ≥0∞).toReal) * ENNReal.ofReal η ≤ ε / 4 := by
    have hfin : volume B ^ (1 / (2:ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
    have ht : Tendsto (fun η : ℝ => volume B ^ (1 / (2:ℝ≥0∞).toReal) * ENNReal.ofReal η)
        (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul this (Or.inr hfin)
    obtain ⟨η, h1, h2⟩ := ((ht.eventually (ge_mem_nhds (pos_iff_ne_zero.2 h4))).and
      self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuous_iff.1 (ψs.uniformContinuous_of_continuous ψc) η η0
  refine ⟨min (1/2) (d / (2 * R + 3)), by positivity, fun t b ht hb => ?_⟩
  have t1 := ht.trans_le (min_le_left _ _)
  have t2 := ht.trans_le (min_le_right _ _)
  have b1 := hb.trans_le (min_le_left _ _)
  have b2 := hb.trans_le (min_le_right _ _)
  rw [abs_lt] at t1
  have t3 : 1/2 ≤ t := by linarith
  have t0 : t ≠ 0 := by linarith
  have key : ∀ z, ‖ψ (t • z + b) - ψ z‖ ≤ B.indicator (fun _ => η) z := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, ← dist_eq_norm]
      refine (hd ?_).le
      rw [dist_eq_norm, show t • z + b - z = (t - 1) • z + b by module]
      have hz' : ‖z‖ ≤ 2 * R + 2 := by simpa [hB] using hz
      calc ‖(t - 1) • z + b‖ ≤ |t - 1| * ‖z‖ + ‖b‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |t - 1| * (2 * R + 2) + ‖b‖ := by gcongr
        _ < d / (2 * R + 3) * (2 * R + 2) + d / (2 * R + 3) := by gcongr
        _ = d := by field_simp; ring
    · have hz' : 2 * R + 2 < ‖z‖ := by simpa [hB] using hz
      have z1 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        have := hR h; rw [mem_closedBall_zero_iff] at this; linarith
      have z2 : ψ (t • z + b) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        have := hR h; rw [mem_closedBall_zero_iff] at this
        have h1 : ‖t • z‖ ≤ ‖t • z + b‖ + ‖b‖ := by
          simpa using norm_sub_le (t • z + b) b
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
        nlinarith
      rw [z1, z2, indicator_of_notMem hz]; simp
  have m1 : AEStronglyMeasurable (fun z => (f - ψ) (t • z + b)) volume :=
    (hf.aestronglyMeasurable.sub ψm.aestronglyMeasurable).comp_quasiMeasurePreserving (qmp_aff t t0 b)
  have m2 : AEStronglyMeasurable (fun z => ψ (t • z + b) - ψ z) volume :=
    ((ψc.comp (by fun_prop)).sub ψc).aestronglyMeasurable
  have e : (fun z => f (t • z + b) - f z) =
      ((fun z => (f - ψ) (t • z + b)) + fun z => ψ (t • z + b) - ψ z) + (ψ - f) := by
    ext z; simp only [Pi.add_apply, Pi.sub_apply]; abel
  have n1 : eLpNorm (fun z => (f - ψ) (t • z + b)) 2 volume ≤ 2 * (ε / 4) :=
    (eLpNorm_aff_le (hf.aestronglyMeasurable.sub ψm.aestronglyMeasurable) t t3 b).trans (by gcongr)
  have n2 : eLpNorm (fun z => ψ (t • z + b) - ψ z) 2 volume ≤ ε / 4 := by
    refine (eLpNorm_mono_real m2 key).trans ((le_of_eq ?_).trans hη)
    rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet (by norm_num) (by norm_num),
      Real.enorm_eq_ofReal η0.le, mul_comm]
  have n3 : eLpNorm (ψ - f) 2 volume ≤ ε / 4 := by rwa [eLpNorm_sub_comm]
  rw [e]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  refine (add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add n1 n2)) n3).trans ?_
  have : 2 * (ε / 4) + ε / 4 + ε / 4 = 4 * (ε / 4) := by ring
  rw [this, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- An average of functions with small `L²` norm has small `L²` norm. -/
lemma avg_le {k : ℂ → ℝ} (kc : Continuous k) (k0 : ∀ w, 0 ≤ k w) (ki : Integrable k)
    (k1 : ∫ w, k w = 1) {K : ℂ → ℂ → E}
    (hK : StronglyMeasurable (Function.uncurry K)) {ε : ℝ≥0∞}
    (h : ∀ w, k w ≠ 0 → eLpNorm (fun z => K z w) 2 volume ≤ ε) :
    eLpNorm (fun z => ∫ w, k w • K z w) 2 volume ≤ ε := by
  have two : (2:ℝ≥0∞) ≠ 0 := by norm_num
  have twt : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  set ν : Measure ℂ := volume.withDensity fun w => ENNReal.ofReal (k w) with hν
  have km : Measurable fun w => ENNReal.ofReal (k w) := by fun_prop
  have hp : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ki (.of_forall k0), k1, ENNReal.ofReal_one]⟩
  have Km : Measurable fun p : ℂ × ℂ => ‖K p.1 p.2‖ₑ := hK.enorm
  have step : ∀ z, ‖∫ w, k w • K z w‖ₑ ^ (2:ℝ) ≤ ∫⁻ w, ‖K z w‖ₑ ^ (2:ℝ) ∂ν := by
    intro z
    have mz : AEStronglyMeasurable (K z) ν :=
      (hK.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    have a1 : ‖∫ w, k w • K z w‖ₑ ≤ eLpNorm (K z) 1 ν := by
      rw [eLpNorm_one_eq_lintegral_enorm mz, hν, lintegral_withDensity_eq_lintegral_mul _ km
        (g := fun w => ‖K z w‖ₑ) (hK.comp_measurable measurable_prodMk_left).enorm]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun w => ?_))
      rw [enorm_smul, Real.enorm_eq_ofReal (k0 w)]; rfl
    have a2 := a1.trans (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two twt mz] at a2
    have a3 := ENNReal.rpow_le_rpow a2 (z := 2) (by norm_num)
    rwa [← ENNReal.rpow_mul, ENNReal.toReal_ofNat, one_div, inv_mul_cancel₀ (by norm_num),
      ENNReal.rpow_one] at a3
  have hsq : ∀ F : ℂ → E, AEStronglyMeasurable F volume → (eLpNorm F 2 volume ≤ ε ↔ ∫⁻ z, ‖F z‖ₑ ^ (2:ℝ) ≤ ε ^ (2:ℝ)) := by
    intro F mF
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two twt mF, ENNReal.toReal_ofNat, one_div,
      ENNReal.rpow_inv_le_iff (by norm_num)]
  have mI : AEStronglyMeasurable (fun z => ∫ w, k w • K z w) volume :=
    (StronglyMeasurable.integral_prod_right (f := fun z w => k w • K z w)
      ((kc.stronglyMeasurable.comp_measurable measurable_snd).smul hK)).aestronglyMeasurable
  rw [hsq _ mI]
  refine (lintegral_mono step).trans ?_
  rw [lintegral_lintegral_swap (by exact (Km.pow_const _).aemeasurable)]
  have hae : ∀ᵐ w ∂ν, ∫⁻ z, ‖K z w‖ₑ ^ (2:ℝ) ≤ ε ^ (2:ℝ) := by
    rw [hν, ae_withDensity_iff km]
    refine .of_forall fun w hw => (hsq _ (hK.comp_measurable measurable_prodMk_right).aestronglyMeasurable).1 (h w fun h0 => hw (by simp [h0]))
  refine (lintegral_mono_ae hae).trans ?_
  simp

/-- The dilated and mollified function. -/
noncomputable def moll (ρ : ContDiffBump (0:ℂ)) (t : ℝ) (b : ℂ) (f : ℂ → E) (z : ℂ) : E :=
  ∫ w, ρ.normed volume w • f (t • (z - w) + b)

lemma locInt_aff {f : ℂ → E} (hf : MemLp f 2 volume) {t : ℝ} (ht : t ≠ 0) (b : ℂ) :
    LocallyIntegrable (fun y => f (t • y + b)) volume := by
  have : MemLp (fun y => f (t • y + b)) 2 volume := by
    have h1 : MemLp f 2 (volume.map (aff t ht b)) := by
      rw [map_aff]; exact hf.smul_measure ENNReal.ofReal_ne_top
    exact (memLp_map_measure_iff h1.aestronglyMeasurable (aff t ht b).continuous.aemeasurable).1 h1
  exact this.locallyIntegrable (by norm_num)

lemma moll_integrable {f : ℂ → E} (hf : MemLp f 2 volume) (ρ : ContDiffBump (0:ℂ)) {t : ℝ}
    (ht : t ≠ 0) (b z : ℂ) :
    Integrable fun w => ρ.normed volume w • f (t • (z - w) + b) :=
  ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ρ.continuous_normed (locInt_aff hf ht b) z

lemma moll_close [CompleteSpace E] {f : ℂ → E} (hf : MemLp f 2 volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ > 0, ∀ (ρ : ContDiffBump (0:ℂ)) (t : ℝ) (b : ℂ), |t - 1| < δ → t ≤ 1 → ‖b‖ < δ → ρ.rOut < δ →
      eLpNorm (moll ρ t b f - f) 2 volume ≤ ε := by
  obtain ⟨f', f's, ff'⟩ := hf.aestronglyMeasurable
  have hf' : MemLp f' 2 volume := hf.ae_eq ff'
  obtain ⟨δ, δ0, hδ⟩ := aff_cont hf' hε
  refine ⟨min (1/2) (δ/2), by positivity, fun ρ t b ht t1 hb hρ => ?_⟩
  have h1 := ht.trans_le (min_le_left _ _)
  have h2 := ht.trans_le (min_le_right _ _)
  have h3 := hb.trans_le (min_le_right _ _)
  have h4 := hρ.trans_le (min_le_right _ _)
  rw [abs_lt] at h1
  have t0 : t ≠ 0 := by linarith
  have e1 : ∀ z, moll ρ t b f z = moll ρ t b f' z := by
    intro z
    have hq : ∀ᵐ w, f (t • (z - w) + b) = f' (t • (z - w) + b) := by
      have := (qmp_aff (-t) (neg_ne_zero.2 t0) (t • z + b)).ae ff'
      filter_upwards [this] with w hw
      rw [aff_apply] at hw
      rwa [show t • (z - w) + b = -t • w + (t • z + b) by module]
    refine integral_congr_ae ?_
    filter_upwards [hq] with w hw
    rw [hw]
  have e2 : (moll ρ t b f - f) =ᵐ[volume]
      fun z => ∫ w, ρ.normed volume w • (f' (t • (z - w) + b) - f' z) := by
    filter_upwards [ff'] with z hz
    rw [Pi.sub_apply, e1, hz, moll]
    have hs : ∀ w, ρ.normed volume w • (f' (t • (z - w) + b) - f' z) =
        ρ.normed volume w • f' (t • (z - w) + b) - ρ.normed volume w • f' z :=
      fun w => smul_sub _ _ _
    rw [integral_congr_ae (.of_forall hs), integral_sub (moll_integrable hf' ρ t0 b z) (ρ.integrable_normed.smul_const _),
      ρ.integral_normed_smul]
  rw [eLpNorm_congr_ae e2]
  refine avg_le ρ.continuous_normed ρ.nonneg_normed ρ.integrable_normed ρ.integral_normed
    (K := fun z w => f' (t • (z - w) + b) - f' z) ?_ fun w hw => ?_
  · exact (f's.comp_measurable (by fun_prop)).sub (f's.comp_measurable measurable_fst)
  · have hw' : w ∈ ball (0:ℂ) ρ.rOut := by rw [← ρ.support_normed_eq (μ := volume)]; exact hw
    rw [mem_ball_zero_iff] at hw'
    have : (fun z => f' (t • (z - w) + b) - f' z) = fun z => f' (t • z + (b - t • w)) - f' z := by
      ext z; congr 2; module
    rw [this]
    refine hδ t _ (h2.trans (by linarith)) ((norm_sub_le _ _).trans_lt ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [norm_nonneg w]

lemma moll_smooth {f : ℂ → ℝ} (hf : MemLp f 2 volume) (ρ : ContDiffBump (0:ℂ)) {t : ℝ}
    (ht : t ≠ 0) (b : ℂ) : ContDiff ℝ ∞ (moll ρ t b f) := by
  have h1 : HasCompactSupport (ρ.normed (volume : Measure ℂ)) := ρ.hasCompactSupport_normed
  have h2 : ContDiff ℝ ∞ (ρ.normed (volume : Measure ℂ)) := ρ.contDiff_normed
  exact h1.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) h2 (locInt_aff hf ht b)

lemma moll_fderiv_apply {f : ℂ → ℝ} (hf : MemLp f 2 volume) (ρ : ContDiffBump (0:ℂ)) {t : ℝ}
    (ht : t ≠ 0) (b z v : ℂ) :
    fderiv ℝ (moll ρ t b f) z v =
      ∫ y, f (t • y + b) * fderiv ℝ (ρ.normed volume) (z - y) v := by
  have hl := locInt_aff hf ht b
  have n1 : HasCompactSupport (ρ.normed (volume : Measure ℂ)) := ρ.hasCompactSupport_normed
  have n2 : ContDiff ℝ 1 (ρ.normed (volume : Measure ℂ)) := ρ.contDiff_normed (n := 1)
  have h := n1.hasFDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) n2 hl z
  have h' : fderiv ℝ (moll ρ t b f) z = _ := h.fderiv
  have hi : Integrable fun w => ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL ℂ
      (fderiv ℝ (ρ.normed volume) w)) (f (t • (z - w) + b)) :=
    (n1.fderiv ℝ).convolutionExists_left _ (n2.continuous_fderiv one_ne_zero) hl z
  rw [h', convolution_def, ContinuousLinearMap.integral_apply hi,
    ← integral_sub_left_eq_self _ volume z]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [ContinuousLinearMap.precompL_apply, mul_comm]

/-- On `Ω` the derivative of the mollified dilate is the mollified dilate of the weak derivative. -/
lemma moll_fderiv {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ} {g : ℂ → ℂ →L[ℝ] ℝ}
    (hu : MemLp (Ω.indicator u) 2 volume) (hg : MemLp (Ω.indicator g) 2 volume)
    (hw : IsWeakDeriv Ω u g) (ρ : ContDiffBump (0:ℂ)) {t : ℝ} (ht : 0 < t) (b z : ℂ)
    (hz : ∀ w ∈ closedBall (0:ℂ) ρ.rOut, t • (z - w) + b ∈ Ω) :
    fderiv ℝ (moll ρ t b (Ω.indicator u)) z = t • moll ρ t b (Ω.indicator g) z := by
  have t0 := ht.ne'
  ext v
  set r := ρ.normed volume with hr
  have rs : ContDiff ℝ ∞ r := ρ.contDiff_normed
  -- the test function
  set χ : ℂ → ℝ := fun x => r (z - t⁻¹ • (x - b)) with hχ
  have χs : ContDiff ℝ ∞ χ := rs.comp (by fun_prop)
  have χt : tsupport χ ⊆ (fun w => t • (z - w) + b) '' closedBall (0:ℂ) ρ.rOut := by
    refine closure_minimal (fun x hx => ?_)
      ((isCompact_closedBall _ _).image (by fun_prop)).isClosed
    refine ⟨z - t⁻¹ • (x - b), ?_, ?_⟩
    · have : z - t⁻¹ • (x - b) ∈ Function.support r := hx
      rw [hr, ρ.support_normed_eq] at this
      exact ball_subset_closedBall this
    · simp [smul_smul, t0]
  have χc : HasCompactSupport χ :=
    ((isCompact_closedBall _ _).image (by fun_prop)).of_isClosed_subset (isClosed_tsupport _) χt
  have χΩ : tsupport χ ⊆ Ω := χt.trans (by rintro _ ⟨w, hw, rfl⟩; exact hz w hw)
  have χd : ∀ x, fderiv ℝ χ x v = -t⁻¹ * fderiv ℝ r (z - t⁻¹ • (x - b)) v := by
    intro x
    have h1 : HasFDerivAt (fun x : ℂ => z - t⁻¹ • (x - b)) (-(t⁻¹ • ContinuousLinearMap.id ℝ ℂ)) x :=
      (((hasFDerivAt_id x).sub_const b).const_smul t⁻¹).const_sub z
    have h2 := (((rs.differentiable (by simp)) (z - t⁻¹ • (x - b))).hasFDerivAt.comp x h1).fderiv
    have h3 : fderiv ℝ χ x = _ := h2
    rw [h3]; simp
  have key := hw χ χs χc χΩ v
  have cv : ∀ k : ℂ → ℝ, ∫ y, k (t • y + b) = (t ^ 2)⁻¹ * ∫ x, k x := by
    intro k
    have := Measure.integral_comp_smul volume (fun x => k (x + b)) t
    rw [this, integral_add_right_eq_self, Complex.finrank_real_complex,
      abs_of_pos (by positivity), smul_eq_mul]
  have ind : ∀ (a k : ℂ → ℝ), ∫ x in Ω, a x * k x = ∫ x, Ω.indicator a x * k x := by
    intro a k
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω <;> simp [hx]
  have L : fderiv ℝ (moll ρ t b (Ω.indicator u)) z v =
      (t ^ 2)⁻¹ * (-t * ∫ x in Ω, u x * fderiv ℝ χ x v) := by
    rw [moll_fderiv_apply hu ρ t0, ind, ← integral_const_mul, ← cv]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [χd, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ t0, one_smul]
    field_simp
    rfl
  have R : moll ρ t b (Ω.indicator g) z v = (t ^ 2)⁻¹ * ∫ x in Ω, g x v * χ x := by
    rw [ind, ← cv, moll, ContinuousLinearMap.integral_apply (moll_integrable hg ρ t0 b z),
      ← integral_sub_left_eq_self _ volume z]
    have ig : ∀ x, Ω.indicator (fun x => g x v) x = Ω.indicator g x v := fun x => by
      by_cases hx : x ∈ Ω <;> simp [hx]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [χ, ig, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ t0, one_smul,
      sub_sub_cancel, _root_.smul_apply, smul_eq_mul]
    ring
  rw [_root_.smul_apply, L, R, key, smul_eq_mul]
  ring

/-- Convergence in `L²` of the whole plane along a sequence of dilations and mollifications. -/
lemma moll_tendsto [CompleteSpace E] {f : ℂ → E} (hf : MemLp f 2 volume) (c : ℂ) (r : ℝ)
    {s : ℕ → ℝ} (s0 : ∀ n, 0 < s n) (slim : Tendsto s atTop (𝓝 0)) {ρ : ℕ → ContDiffBump (0:ℂ)}
    (hρ : ∀ n, (ρ n).rOut = s n * r / 2) :
    Tendsto (fun n => eLpNorm (moll (ρ n) (1 - s n) (s n • c) f - f) 2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, δ0, H⟩ := moll_close hf hε.ne'
  have a1 : ∀ᶠ n in atTop, s n < δ := slim.eventually (gt_mem_nhds δ0)
  have a2 : ∀ᶠ n in atTop, s n * ‖c‖ < δ := by
    have := slim.mul_const ‖c‖; rw [zero_mul] at this; exact this.eventually (gt_mem_nhds δ0)
  have a3 : ∀ᶠ n in atTop, s n * r / 2 < δ := by
    have := (slim.mul_const r).div_const 2
    rw [zero_mul, zero_div] at this; exact this.eventually (gt_mem_nhds δ0)
  filter_upwards [a1, a2, a3] with n h1 h2 h3
  refine H (ρ n) _ _ ?_ (by linarith [s0 n]) ?_ (by rw [hρ]; exact h3)
  · rwa [sub_sub_cancel_left, abs_neg, abs_of_pos (s0 n)]
  · rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (s0 n)]

/-- The dilate about an interior point, moved by a little, stays inside a convex set. -/
lemma dilate_inside {Ω : Set ℂ} (hΩ : Convex ℝ Ω) {c : ℂ} {r : ℝ} (r0 : 0 < r)
    (hr : ball c r ⊆ Ω) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) {z w : ℂ} (hz : z ∈ Ω)
    (hw : ‖w‖ ≤ p * r / 2) : (1 - p) • (z - w) + p • c ∈ Ω := by
  have hc' : c - ((1 - p) / p) • w ∈ Ω := by
    refine hr ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith) p0), div_mul_eq_mul_div, div_lt_iff₀ p0]
    nlinarith [norm_nonneg w, mul_pos p0 r0]
  have := hΩ hz hc' (by linarith : 0 ≤ 1 - p) p0.le (by ring)
  convert this using 1
  rw [smul_sub, smul_sub, smul_smul, mul_div_cancel₀ _ p0.ne']; abel

lemma restrict_ind_le {Ω : Set ℂ} (mΩ : MeasurableSet Ω) (a f : ℂ → E) :
    eLpNorm (a - f) 2 (volume.restrict Ω) ≤ eLpNorm (a - Ω.indicator f) 2 volume := by
  have : eLpNorm (a - f) 2 (volume.restrict Ω) =
      eLpNorm (a - Ω.indicator f) 2 (volume.restrict Ω) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem mΩ] with z hz
    simp [hz]
  rw [this]; exact eLpNorm_restrict_le _ _ _ _

lemma exists_params {r : ℝ} (r0 : 0 < r) : ∃ (s : ℕ → ℝ) (ρ : ℕ → ContDiffBump (0:ℂ)),
    (∀ n, 0 < s n) ∧ (∀ n, s n < 1) ∧ Tendsto s atTop (𝓝 0) ∧ ∀ n, (ρ n).rOut = s n * r / 2 := by
  have s0 : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 2) := fun n => by positivity
  have p : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 2) * r / 4 := fun n => by positivity
  refine ⟨fun n => 1 / ((n:ℝ) + 2), fun n => ⟨1 / ((n:ℝ) + 2) * r / 4, 1 / ((n:ℝ) + 2) * r / 2, p n,
    by linarith [p n]⟩, s0, fun n => ?_, ?_, fun n => rfl⟩
  · rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · refine ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 2)).congr
      fun n => ?_
    simp

/-- The derivatives: `(1 - s) • (mollified G) → G`. -/
lemma smul_close (a G : ℂ → E) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    eLpNorm ((1 - p) • a - G) 2 volume ≤
      eLpNorm (a - G) 2 volume + ENNReal.ofReal p * eLpNorm G 2 volume := by
  have e2 : (1 - p) • a - G = (1 - p) • (a - G) + (-p) • G := by
    ext1 z; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; module
  rw [e2]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, enorm_neg, Real.enorm_eq_ofReal p0.le,
    Real.enorm_eq_ofReal (by linarith)]
  gcongr
  refine mul_le_of_le_one_left bot_le ?_
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma fderiv_bound {Ω : Set ℂ} (hΩ : Dom Ω) {u : ℂ → ℝ} {g : ℂ → ℂ →L[ℝ] ℝ} {c : ℂ} {r : ℝ}
    (r0 : 0 < r) (hr : ball c r ⊆ Ω) (hu : MemLp (Ω.indicator u) 2 volume)
    (hg : MemLp (Ω.indicator g) 2 volume) (hw : IsWeakDeriv Ω u g) {p : ℝ} (p0 : 0 < p) (p1 : p < 1)
    {ρ : ContDiffBump (0:ℂ)} (hρ : ρ.rOut = p * r / 2) :
    eLpNorm (fderiv ℝ (moll ρ (1 - p) (p • c) (Ω.indicator u)) - g) 2 (volume.restrict Ω) ≤
      eLpNorm (moll ρ (1 - p) (p • c) (Ω.indicator g) - Ω.indicator g) 2 volume +
        ENNReal.ofReal p * eLpNorm (Ω.indicator g) 2 volume := by
  have mΩ := hΩ.isOpen.measurableSet
  have e : eLpNorm (fderiv ℝ (moll ρ (1 - p) (p • c) (Ω.indicator u)) - g) 2 (volume.restrict Ω) =
      eLpNorm ((1 - p) • moll ρ (1 - p) (p • c) (Ω.indicator g) - g) 2 (volume.restrict Ω) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem mΩ] with z hz
    have h := moll_fderiv hΩ.isOpen hu hg hw ρ (by linarith : 0 < 1 - p) (p • c) z
      fun w hw => dilate_inside hΩ.convex r0 hr p0 p1 hz
        (by rw [← hρ]; exact mem_closedBall_zero_iff.1 hw)
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, h]
  rw [e]
  exact (restrict_ind_le mΩ _ _).trans (smul_close _ _ p0 p1)

lemma ofReal_mul_tendsto {s : ℕ → ℝ} (h : Tendsto s atTop (𝓝 0)) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    Tendsto (fun n => ENNReal.ofReal (s n) * a) atTop (𝓝 0) := by
  have := ENNReal.Tendsto.mul_const (b := a) (ENNReal.tendsto_ofReal h) (Or.inr ha)
  simpa using this

lemma exists_approx {Ω : Set ℂ} (hΩ : Dom Ω) {u : ℂ → ℝ} {g : ℂ → ℂ →L[ℝ] ℝ} {c : ℂ} {r : ℝ}
    (r0 : 0 < r) (hr : ball c r ⊆ Ω) (hu : MemLp (Ω.indicator u) 2 volume)
    (hg : MemLp (Ω.indicator g) 2 volume) (hw : IsWeakDeriv Ω u g) {p : ℝ} (p0 : 0 < p) (p1 : p < 1)
    {ρ : ContDiffBump (0:ℂ)} (hρ : ρ.rOut = p * r / 2) :
    ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧
      eLpNorm (φ - u) 2 (volume.restrict Ω) ≤
        eLpNorm (moll ρ (1 - p) (p • c) (Ω.indicator u) - Ω.indicator u) 2 volume ∧
      eLpNorm (fderiv ℝ φ - g) 2 (volume.restrict Ω) ≤
        eLpNorm (moll ρ (1 - p) (p • c) (Ω.indicator g) - Ω.indicator g) 2 volume +
          ENNReal.ofReal p * eLpNorm (Ω.indicator g) 2 volume := by
  have h0 : 1 - p ≠ 0 := by linarith
  refine ⟨moll ρ (1 - p) (p • c) (Ω.indicator u), ?_, ?_, ?_⟩
  · exact moll_smooth hu ρ h0 (p • c)
  · exact restrict_ind_le hΩ.isOpen.measurableSet _ u
  · exact fderiv_bound hΩ r0 hr hu hg hw p0 p1 hρ

end RobinDisc
