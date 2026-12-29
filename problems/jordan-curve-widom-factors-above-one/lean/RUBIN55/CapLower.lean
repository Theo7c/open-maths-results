import RUBIN55.Cap

/-! Fourth step, lower half: the push-forward of the uniform measure on the circle has nonnegative
truncated energies, so the capacity is at least one. Not Problem 5.5. See PROBE.md. -/

open Set Filter Topology Metric MeasureTheory

namespace RUBIN55

section
variable {K : ℝ} {ψ : ℂ → ℂ}

/-- Jensen without zeros: the mean of `log |ψ(1/z) - ψ(v)|` over `|z| = r < 1` is `-log r`. -/
lemma mean_log (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖)
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) (hi : InjOn ψ {w | 1 ≤ ‖w‖})
    {v : ℂ} (hv : ‖v‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z => Real.log ‖ψ z⁻¹ - ψ v‖) 0 r = Real.log r⁻¹ := by
  classical
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  let H : ℂ → ℂ := fun z => if z = 0 then (r : ℂ)⁻¹ else (r : ℂ)⁻¹ * (z * (ψ z⁻¹ - ψ v))
  have hinv : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → 1 < ‖z⁻¹‖ := fun z hz h => by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hz)).2 h
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hdiff : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → DifferentiableAt ℂ H z := fun z hz h => by
    have h1 : DifferentiableAt ℂ (fun z => (r : ℂ)⁻¹ * (z * (ψ z⁻¹ - ψ v))) z := by
      have h2 : DifferentiableAt ℂ (fun z => ψ z⁻¹) z :=
        DifferentiableAt.comp z (hd.differentiableAt (hopen.mem_nhds (hinv z hz h)))
          (differentiableAt_inv hz)
      exact (differentiableAt_id.mul (h2.sub_const _)).const_mul _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    simp only [H, ite_eq_right (show y ≠ 0 from hy)]
  have hcont : ContinuousAt H 0 := by
    have hlim : Tendsto (fun z : ℂ => ‖(r : ℂ)⁻¹‖ * (‖z‖ * (|K| * ‖z‖) + ‖z‖ * ‖ψ v‖))
        (𝓝 0) (𝓝 0) := by
      have : Continuous (fun z : ℂ => ‖(r : ℂ)⁻¹‖ * (‖z‖ * (|K| * ‖z‖) + ‖z‖ * ‖ψ v‖)) := by
        fun_prop
      simpa using this.tendsto 0
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    by_cases h0 : z = 0
    · simp [H, h0]
    · have e : H z - H 0 = (r : ℂ)⁻¹ * (z * (ψ z⁻¹ - z⁻¹) - z * ψ v) := by
        simp only [H, ite_eq_right h0, ite_true]; field_simp; ring
      rw [e, norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, norm_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left ((hb _ (hinv z h0 hz1).le).trans ?_)
        (norm_nonneg _)) le_rfl
      rw [norm_inv, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hsub : ∀ z ∈ closedBall (0 : ℂ) |r|, ‖z‖ < 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, abs_of_pos hr0] at hz; exact hz.trans_lt hr1
  have han : AnalyticOnNhd ℂ H (closedBall 0 |r|) := fun z hz => by
    have hz1 := hsub z hz
    have hball : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds (by simpa using hz1)
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · by_cases h0 : z = 0
      · subst h0
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with y hy hy1
        exact hdiff y hy (by simpa using hy1)
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hball,
          mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with y hy1 hy
        exact hdiff y hy (by simpa using hy1)
    · by_cases h0 : z = 0
      · subst h0; exact hcont
      · exact (hdiff z h0 hz1).continuousAt
  have hne : ∀ z ∈ closedBall (0 : ℂ) |r|, H z ≠ 0 := fun z hz => by
    have hz1 := hsub z hz
    by_cases h0 : z = 0
    · simp [H, h0, hrC]
    · simp only [H, ite_eq_right h0]
      refine mul_ne_zero (inv_ne_zero hrC) (mul_ne_zero h0 (sub_ne_zero.2 fun h => ?_))
      have h1 := hinv z h0 hz1
      have h2 := hi (show (1:ℝ) ≤ ‖z⁻¹‖ from h1.le) (show (1:ℝ) ≤ ‖v‖ from hv.ge) h
      rw [h2, hv] at h1
      exact lt_irrefl _ h1
  have key := han.circleAverage_log_norm_of_ne_zero hne
  have h0 : ‖H 0‖ = r⁻¹ := by simp [H, abs_of_pos hr0]
  rw [h0] at key
  rw [← key]
  refine Real.circleAverage_congr_sphere fun z hz => ?_
  have hz' : ‖z‖ = r := by simpa [abs_of_pos hr0] using hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz'; exact hr0.ne hz'
  simp only [H, ite_eq_right hz0, norm_mul, norm_inv, hz', Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr0]
  congr 1
  field_simp

/-- The truncated potential of the push-forward measure is nonnegative on the curve. -/
lemma potential_nonneg (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖)
    (hc : ContinuousOn ψ {w | 1 ≤ ‖w‖})
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) (hi : InjOn ψ {w | 1 ≤ ‖w‖})
    {v : ℂ} (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.log (max ‖ψ v - ψ (circleMap 0 1 θ)⁻¹‖ ε) := by
  let s : ℝ → ℝ := fun r => max (1 / 2) (min r 1)
  have hs0 : ∀ r, 0 < s r := fun r => lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs1 : ∀ r, s r ≤ 1 := fun r => max_le (by norm_num) (min_le_right _ _)
  have hsc : Continuous s := by fun_prop
  have hcirc : Continuous fun p : ℝ × ℝ => circleMap 0 (s p.1) p.2 := by
    unfold circleMap; fun_prop
  have hnorm : ∀ r θ, ‖circleMap 0 (s r) θ‖ = s r := fun r θ => by
    rw [norm_circleMap_zero, abs_of_pos (hs0 r)]
  have hG : Continuous fun p : ℝ × ℝ => ψ (circleMap 0 (s p.1) p.2)⁻¹ := by
    refine hc.comp_continuous (hcirc.inv₀ fun p h => ?_) fun p => ?_
    · have := hnorm p.1 p.2; rw [h, norm_zero] at this; exact (hs0 p.1).ne this
    · show (1 : ℝ) ≤ ‖(circleMap 0 (s p.1) p.2)⁻¹‖
      rw [norm_inv, hnorm]; exact (one_le_inv₀ (hs0 _)).2 (hs1 _)
  let F : ℝ → ℝ → ℝ := fun r θ => Real.log (max ‖ψ v - ψ (circleMap 0 (s r) θ)⁻¹‖ ε)
  have hF : Continuous F.uncurry :=
    ((continuous_const.sub hG).norm.max continuous_const).log
      fun p => (lt_of_lt_of_le hε (le_max_right _ _)).ne'
  have hJ : Continuous fun r => ∫ θ in (0 : ℝ)..2 * Real.pi, F r θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  have hpos : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, F r θ := by
    intro r hr
    have hsr : s r = r := by simp only [s]; rw [min_eq_left hr.2.le, max_eq_right hr.1.le]
    have hr0 : 0 < r := by linarith [hr.1]
    have hm := mean_log hb hd hi hv hr0 hr.2
    have h0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖ψ (circleMap 0 r θ)⁻¹ - ψ v‖ := by
      rw [Real.circleAverage_def, smul_eq_mul] at hm
      have h1 : 0 ≤ Real.log r⁻¹ := Real.log_nonneg ((one_le_inv₀ hr0).2 hr.2.le)
      rw [← hm] at h1
      exact nonneg_of_mul_nonneg_right h1 (by positivity)
    have hgr : Continuous fun θ => ψ (circleMap 0 r θ)⁻¹ := by
      have := hG.comp (Continuous.prodMk (continuous_const (y := r)) continuous_id)
      simpa [Function.comp_def, hsr] using this
    have hn0 : ∀ θ, ψ (circleMap 0 r θ)⁻¹ - ψ v ≠ 0 := fun θ => sub_ne_zero.2 fun h => by
      have h1 : 1 < ‖(circleMap 0 r θ)⁻¹‖ := by
        rw [norm_inv, norm_circleMap_zero, abs_of_pos hr0]; exact (one_lt_inv₀ hr0).2 hr.2
      have h2 := hi (show (1:ℝ) ≤ _ from h1.le) (show (1:ℝ) ≤ ‖v‖ from hv.ge) h
      rw [h2, hv] at h1; exact lt_irrefl _ h1
    refine h0.trans (intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun θ _ => ?_)
    · exact ((hgr.sub continuous_const).norm.log fun θ => norm_ne_zero_iff.2 (hn0 θ)).intervalIntegrable _ _
    · exact (hF.comp (Continuous.prodMk (continuous_const (y := r)) continuous_id)).intervalIntegrable _ _
    · simp only [F, hsr]
      refine Real.log_le_log (norm_pos_iff.2 (hn0 θ)) ?_
      rw [norm_sub_rev]; exact le_max_left _ _
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, F 1 θ := by
    refine ge_of_tendsto (hJ.continuousWithinAt (s := Iio 1) (x := 1)).tendsto ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr using hpos r hr
  have hs : s 1 = 1 := by simp only [s]; norm_num
  simpa only [F, hs] using h1

end

/-- The lower half of `CapOne`. -/
theorem one_le_cap (K : ℝ) (ψ : ℂ → ℂ)
    (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖)
    (hc : ContinuousOn ψ {w | 1 ≤ ‖w‖})
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) (hi : InjOn ψ {w | 1 ≤ ‖w‖}) :
    1 ≤ cap (ψ '' {w | ‖w‖ = 1}) := by
  set E := ψ '' {w | ‖w‖ = 1} with hE
  let P : ℝ → ℂ := fun θ => ψ (circleMap 0 1 θ)⁻¹
  have hn : ∀ θ, ‖(circleMap 0 1 θ)⁻¹‖ = 1 := fun θ => by simp [norm_circleMap_zero]
  have hP : Continuous P := hc.comp_continuous
    ((continuous_circleMap 0 1).inv₀ fun θ h => by simpa [h] using hn θ) fun θ => (hn θ).ge
  have hPE : ∀ θ, P θ ∈ E := fun θ => ⟨_, hn θ, rfl⟩
  have hEc : IsClosed E := by
    have : IsCompact {w : ℂ | ‖w‖ = 1} := by
      convert isCompact_sphere (0 : ℂ) 1 using 1; ext; simp
    exact (this.image_of_continuousOn (hc.mono fun w hw => (show ‖w‖ = 1 from hw).ge)).isClosed
  let ν : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
      sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩
  have hprob : IsProbabilityMeasure (ν.map P) := ⟨by
    rw [Measure.map_apply hP.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hnull : (ν.map P) Eᶜ = 0 := by
    rw [Measure.map_apply hP.measurable hEc.isOpen_compl.measurableSet]
    convert measure_empty (μ := ν)
    ext θ; simp [hPE θ]
  refine le_iSup_of_le (ν.map P) (le_iSup_of_le hprob (le_iSup_of_le hnull (le_iInf fun M => ?_)))
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_exp (integral_nonneg_of_ae ?_))
  have hae : ∀ᵐ z ∂(ν.map P), z ∈ E := by rw [ae_iff]; exact hnull
  filter_upwards [hae] with z hz
  obtain ⟨v, hv, rfl⟩ := hz
  have hcont : Continuous fun w => Real.log (max ‖ψ v - w‖ (Real.exp (-(M : ℝ)))) :=
    ((continuous_const.sub continuous_id).norm.max continuous_const).log
      fun p => (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
  show 0 ≤ ∫ w, Real.log (max ‖ψ v - w‖ (Real.exp (-(M : ℝ)))) ∂(ν.map P)
  rw [integral_map hP.aemeasurable hcont.aestronglyMeasurable, integral_smul_measure,
    ← intervalIntegral.integral_of_le (by positivity)]
  exact smul_nonneg ENNReal.toReal_nonneg (potential_nonneg hb hc hd hi hv (Real.exp_pos _))

end RUBIN55

#print axioms RUBIN55.one_le_cap
