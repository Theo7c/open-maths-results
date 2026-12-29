import RUBIN55.Probe
import RUBIN55.Ext

/-! The area inequality for one polynomial. Feasibility probe; not Problem 5.5. -/

open Set Filter Topology Bornology MeasureTheory

namespace RUBIN55

lemma det_comp_poly (F : Polynomial ℂ) {φ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℝ φ w) :
    (fderiv ℝ (fun w => F.eval (φ w)) w).det
      = (fderiv ℝ φ w).det * ‖F.derivative.eval (φ w)‖ ^ 2 := by
  have h1 := (F.hasDerivAt (φ w)).comp_hasFDerivAt w h.hasFDerivAt
  have e : fderiv ℝ (fun w => F.eval (φ w)) w = F.derivative.eval (φ w) • fderiv ℝ φ w := h1.fderiv
  rw [e, det_eq_om, det_eq_om, Complex.sq_norm, Complex.normSq_apply]
  simp [om]; ring

lemma det_holo {φ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ φ w) :
    0 ≤ (fderiv ℝ φ w).det := by
  rw [h.fderiv_restrictScalars ℝ, det_eq_om]
  have : ∀ v, (fderiv ℂ φ w).restrictScalars ℝ v = v * deriv φ w := fun v => by simp
  rw [this, this]
  simp [om]; nlinarith [sq_nonneg (deriv φ w).re, sq_nonneg (deriv φ w).im]

/-- Area of the image, weighted by `|F'|²`. -/
lemma area_image (F : Polynomial ℂ) {φ : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S)
    (hφ : ∀ w ∈ S, DifferentiableAt ℝ φ w) (hi : InjOn φ S)
    (hdet : ∀ w ∈ S, 0 ≤ (fderiv ℝ φ w).det) :
    ∫ w in S, (fderiv ℝ (fun w => F.eval (φ w)) w).det
      = ∫ z in φ '' S, ‖F.derivative.eval z‖ ^ 2 := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun w hw => (hφ w hw).hasFDerivAt.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun hS fun w hw => ?_
  simp only [det_comp_poly F (hφ w hw), abs_of_nonneg (hdet w hw), smul_eq_mul]

lemma Q_zero (G : ℂ → ℂ) : Q G 0 = 0 := by
  simp [Q, om]

theorem areaIneq : AreaIneq := by
  intro ψ F r hr hd hinj ht
  obtain ⟨R, Ψ, hrR, hcirc, hsm, hΨi, hΨd, hcov⟩ := exists_extension ψ hr hd ht
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hda : ∀ w : ℂ, 1 < ‖w‖ → DifferentiableAt ℂ ψ w :=
    fun w hw => hd.differentiableAt (hopen.mem_nhds hw)
  have hF : ContDiff ℝ 2 (fun z => F.eval z) := (F.differentiable.contDiff (n := 2)).restrict_scalars ℝ
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  -- the statement's integral is `Q`
  have hstat : (∫ θ in (0 : ℝ)..2 * Real.pi,
      ((starRingEnd ℂ) (F.eval (ψ (circleMap 0 r θ))) *
        (circleMap 0 r θ * deriv (fun w => F.eval (ψ w)) (circleMap 0 r θ))).re)
      = Q (fun w => F.eval (ψ w)) r := by
    have hp : Function.Periodic (fun θ => ((starRingEnd ℂ) (F.eval (ψ (circleMap 0 r θ))) *
        (circleMap 0 r θ * deriv (fun w => F.eval (ψ w)) (circleMap 0 r θ))).re)
        (2 * Real.pi) := fun θ => by simp only [periodic_circleMap 0 r θ]
    have := hp.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
    rw [this]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hw : 1 < ‖circleMap 0 r θ‖ := by rwa [norm_circleMap_zero, abs_of_pos hr0]
    have h1 : DifferentiableAt ℂ (fun w => F.eval (ψ w)) (circleMap 0 r θ) :=
      F.differentiable.differentiableAt.comp _ (hda _ hw)
    have h2 := (h1.hasDerivAt.comp_of_eq θ (hasDerivAt_circleMap 0 r θ) rfl).deriv
    change deriv (fun t => F.eval (ψ (circleMap 0 r t))) θ = _ at h2
    simp only [h2, om]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hstat]
  -- Green on the annulus and on the disc
  have g1 := green (fun w => F.eval (ψ w)) hr0.le hrR.le (fun w h _ =>
    hF.contDiffAt.comp w (((hd.analyticAt (hopen.mem_nhds (hr.trans_le h))).contDiffAt
      (n := 2)).restrict_scalars ℝ))
  have g2 := green (fun w => F.eval (Ψ w)) le_rfl hR0.le (fun w _ h => hF.contDiffAt.comp w (hsm w h))
  have hQ : Q (fun w => F.eval (Ψ w)) R = Q (fun w => F.eval (ψ w)) R := by
    have : ∀ t, Ψ (circleMap 0 R t) = ψ (circleMap 0 R t) := fun t =>
      hcirc _ (by rw [norm_circleMap_zero, abs_of_pos hR0])
    simp only [Q, this]
  have hms : ∀ a b : ℝ, MeasurableSet {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := fun a b =>
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have a1 := area_image F (hms r R)
    (fun w hw => (hda w (hr.trans hw.1)).restrictScalars ℝ)
    (hinj.mono fun w hw => hr.trans hw.1) (fun w hw => det_holo (hda w (hr.trans hw.1)))
  have a2 := area_image F (hms 0 R)
    (fun w hw => (hsm w hw.2.le).differentiableAt (by norm_num))
    (hΨi.mono fun w hw => hw.2.le) (fun w hw => hΨd w hw.2.le)
  rw [a1] at g1
  rw [a2, Q_zero, hQ, sub_zero] at g2
  -- `ψ(annulus)` lies in `Ψ(disc)`, up to the one point `Ψ 0`
  have hsub : ψ '' {w | r < ‖w‖ ∧ ‖w‖ < R} ⊆ Ψ '' {w | ‖w‖ ≤ R} := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hcov (ψ w) with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
    · exact ⟨u, hu.le, e⟩
    · have : u = w := hinj (hr.trans_le (hrR.le.trans hu)) (hr.trans hw.1) e
      subst this; exact absurd hw.2 (not_lt.2 hu)
  have hae : ψ '' {w | r < ‖w‖ ∧ ‖w‖ < R} ≤ᵐ[volume] Ψ '' {w | 0 < ‖w‖ ∧ ‖w‖ < R} := by
    have hnull : ∀ᵐ z : ℂ, z ≠ Ψ 0 := by simp [ae_iff]
    filter_upwards [hnull] with z hz hzm
    obtain ⟨w, hw, rfl⟩ := hzm
    rcases hcov (ψ w) with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
    · refine ⟨u, ⟨norm_pos_iff.2 ?_, hu⟩, e⟩
      rintro rfl; exact hz e.symm
    · have : u = w := hinj (hr.trans_le (hrR.le.trans hu)) (hr.trans hw.1) e
      subst this; exact absurd hw.2 (not_lt.2 hu)
  have hcl : IsCompact {w : ℂ | ‖w‖ ≤ R} := by
    simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) R
  have hint : IntegrableOn (fun z => ‖F.derivative.eval z‖ ^ 2) (Ψ '' {w | 0 < ‖w‖ ∧ ‖w‖ < R}) :=
    ((F.derivative.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (hcl.image_of_continuousOn fun w hw =>
        (hsm w hw).continuousAt.continuousWithinAt)).mono_set
      (image_mono fun w hw => hw.2.le)
  have := setIntegral_mono_set hint (Eventually.of_forall fun z => by positivity) hae
  linarith

end RUBIN55

#print axioms RUBIN55.areaIneq
