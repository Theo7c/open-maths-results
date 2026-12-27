import NonrealZero.Defs

/-! Residue theorem for one simple pole inside the rectangle `[0,T] × [-h,0]`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

open Complex in
lemma inv_rect {T h : ℝ} {p : ℂ} (h1 : 0 < p.re) (h2 : p.re < T) (h3 : -h < p.im) (h4 : p.im < 0) :
    (∫ x : ℝ in (0 : ℝ)..T, ((x : ℂ) + ((-h : ℝ) : ℂ) * I - p)⁻¹)
      - (∫ x : ℝ in (0 : ℝ)..T, ((x : ℂ) + ((0 : ℝ) : ℂ) * I - p)⁻¹)
      + I * (∫ y : ℝ in (-h)..0, (((T : ℝ) : ℂ) + (y : ℂ) * I - p)⁻¹)
      - I * (∫ y : ℝ in (-h)..0, (((0 : ℝ) : ℂ) + (y : ℂ) * I - p)⁻¹) = 2 * Real.pi * I := by
  have hor : ∀ k : ℝ, k - p.im ≠ 0 →
      (∫ x : ℝ in (0 : ℝ)..T, ((x : ℂ) + (k : ℂ) * I - p)⁻¹)
        = log ((T : ℂ) + k * I - p) - log (((0 : ℝ) : ℂ) + k * I - p) := by
    intro k hk
    have hs : ∀ x : ℝ, (x : ℂ) + (k : ℂ) * I - p ∈ slitPlane := fun x =>
      Or.inr (by simpa using hk)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => log ((x : ℂ) + (k : ℂ) * I - p)) (fun x _ => ?_) ?_
    · have hd : HasDerivAt (fun x : ℝ => (x : ℂ) + (k : ℂ) * I - p) 1 x :=
        ((hasDerivAt_id x).ofReal_comp.add_const _).sub_const _
      simpa using hd.clog_real (hs x)
    · refine Continuous.intervalIntegrable ?_ _ _
      exact Continuous.inv₀ (by fun_prop) fun x => slitPlane_ne_zero (hs x)
  have hR : I * (∫ y : ℝ in (-h)..0, (((T : ℝ) : ℂ) + (y : ℂ) * I - p)⁻¹)
      = log ((T : ℂ) + ((0 : ℝ) : ℂ) * I - p) - log ((T : ℂ) + ((-h : ℝ) : ℂ) * I - p) := by
    have hs : ∀ y : ℝ, (T : ℂ) + (y : ℂ) * I - p ∈ slitPlane := fun y =>
      Or.inl (by simpa using h2)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log ((T : ℂ) + (y : ℂ) * I - p)) (fun y _ => ?_) ?_
    · have hd : HasDerivAt (fun y : ℝ => (T : ℂ) + (y : ℂ) * I - p) (1 * I) y :=
        (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add _).sub_const _
      simpa [div_eq_mul_inv] using hd.clog_real (hs y)
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul
        (Continuous.inv₀ (by fun_prop) fun x => slitPlane_ne_zero (hs x))
  have hL : I * (∫ y : ℝ in (-h)..0, (((0 : ℝ) : ℂ) + (y : ℂ) * I - p)⁻¹)
      = log (p - ((0 : ℝ) : ℂ) * I) - log (p - ((-h : ℝ) : ℂ) * I) := by
    have hs : ∀ y : ℝ, p - (y : ℂ) * I ∈ slitPlane := fun y => Or.inl (by simpa using h1)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => log (p - (y : ℂ) * I)) (fun y _ => ?_) ?_
    · have hd : HasDerivAt (fun y : ℝ => p - (y : ℂ) * I) (-(1 * I)) y :=
        ((hasDerivAt_id y).ofReal_comp.mul_const I).const_sub _
      refine (hd.clog_real (hs y)).congr_deriv ?_
      rw [show ((0 : ℝ) : ℂ) + (y : ℂ) * I - p = -(p - (y : ℂ) * I) by push_cast; ring, inv_neg,
        one_mul, div_eq_mul_inv]
      ring
    · refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y => ?_)
      rw [show ((0 : ℝ) : ℂ) + (y : ℂ) * I - p = -(p - (y : ℂ) * I) by push_cast; ring]
      exact neg_ne_zero.2 (slitPlane_ne_zero (hs y))
  have e1 : log (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - p) = log p + Real.pi * I := by
    rw [show ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - p = -p by push_cast; ring, log, log, norm_neg,
      arg_neg_eq_arg_add_pi_of_im_neg h4]
    push_cast; ring
  have e2 : log (((0 : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * I - p)
      = log (p - ((-h : ℝ) : ℂ) * I) - Real.pi * I := by
    have him : 0 < (p - ((-h : ℝ) : ℂ) * I).im := by simp; linarith
    rw [show ((0 : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * I - p = -(p - ((-h : ℝ) : ℂ) * I) by push_cast; ring,
      log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos him]
    push_cast; ring
  rw [hor (-h) (by linarith), hor 0 (by linarith), hR, hL, e1, e2]
  simp only [ofReal_zero, zero_mul, sub_zero]
  ring

open Complex in
theorem rect_residue {f : ℂ → ℂ} {T h : ℝ} {p c L : ℂ}
    (h1 : 0 < p.re) (h2 : p.re < T) (h3 : -h < p.im) (h4 : p.im < 0)
    (hc : ∀ z : ℂ, z.re ∈ Icc 0 T → z.im ∈ Icc (-h) 0 → z ≠ p →
      ContinuousWithinAt f {z | 0 ≤ z.re ∧ -h ≤ z.im ∧ z.im ≤ 0} z)
    (hd : ∀ z : ℂ, z.re ∈ Ioo 0 T → z.im ∈ Ioo (-h) 0 → z ≠ p → DifferentiableAt ℂ f z)
    (hl : Tendsto (fun z => f z - c * (z - p)⁻¹) (𝓝[≠] p) (𝓝 L)) :
    (∫ x : ℝ in (0 : ℝ)..T, f ((x : ℂ) + ((-h : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (0 : ℝ)..T, f ((x : ℂ) + ((0 : ℝ) : ℂ) * I))
      + I * (∫ y : ℝ in (-h)..0, f (((T : ℝ) : ℂ) + (y : ℂ) * I))
      - I * (∫ y : ℝ in (-h)..0, f (((0 : ℝ) : ℂ) + (y : ℂ) * I)) = 2 * Real.pi * I * c := by
  classical
  have hT : 0 < T := h1.trans h2
  have hh : -h < 0 := h3.trans h4
  set S : Set ℂ := {z | 0 ≤ z.re ∧ -h ≤ z.im ∧ z.im ≤ 0} with hS
  set g : ℂ → ℂ := Function.update (fun z => f z - c * (z - p)⁻¹) p L with hg
  have hgne : ∀ z, z ≠ p → g z = f z - c * (z - p)⁻¹ := fun z hz => by
    rw [hg, Function.update_of_ne hz]
  have hinv : ∀ z, z ≠ p → DifferentiableAt ℂ (fun z => c * (z - p)⁻¹) z := fun z hz =>
    ((differentiableAt_id.sub_const p).inv (sub_ne_zero.2 hz)).const_mul c
  have hev : ∀ z, z ≠ p → g =ᶠ[𝓝 z] fun z => f z - c * (z - p)⁻¹ := fun z hz => by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using hgne w hw
  have H := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g
    (⟨0, -h⟩ : ℂ) (⟨T, 0⟩ : ℂ) {p} (countable_singleton p) ?_ ?_
  rotate_left
  · intro z hz
    rw [mem_reProdIm] at hz
    simp only [uIcc_of_le hT.le, uIcc_of_le hh.le] at hz
    by_cases hzp : z = p
    · subst hzp
      exact (continuousAt_update_same.2 hl).continuousWithinAt
    · have hsub : (uIcc (0 : ℝ) T ×ℂ uIcc (-h) 0) ⊆ S := by
        intro w hw
        rw [mem_reProdIm, uIcc_of_le hT.le, uIcc_of_le hh.le] at hw
        exact ⟨hw.1.1, hw.2.1, hw.2.2⟩
      refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun z => f z - c * (z - p)⁻¹) ?_
        ((hev z hzp).filter_mono nhdsWithin_le_nhds) (hgne z hzp)
      exact ((hc z hz.1 hz.2 hzp).mono hsub).sub (hinv z hzp).continuousAt.continuousWithinAt
  · intro z hz
    obtain ⟨hz, hzp⟩ := hz
    rw [mem_reProdIm] at hz
    simp only [min_eq_left hT.le, max_eq_right hT.le, min_eq_left hh.le, max_eq_right hh.le] at hz
    have hzp : z ≠ p := hzp
    exact ((hd z hz.1 hz.2 hzp).sub (hinv z hzp)).congr_of_eventuallyEq (hev z hzp)
  simp only [smul_eq_mul] at H
  -- split each side
  have side : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → Continuous γ →
      (∀ t ∈ Icc a b, (γ t).re ∈ Icc 0 T ∧ (γ t).im ∈ Icc (-h) 0) → (∀ t, γ t ≠ p) →
      (∫ t in a..b, g (γ t)) = (∫ t in a..b, f (γ t)) - c * ∫ t in a..b, (γ t - p)⁻¹ := by
    intro γ a b hab hγ hmem hne
    have i1 : IntervalIntegrable (fun t => f (γ t)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      intro t ht
      have hm := hmem t ht
      refine ContinuousWithinAt.comp (t := S) (hc (γ t) hm.1 hm.2 (hne t))
        hγ.continuousWithinAt ?_
      intro s hs
      have hm := hmem s hs
      exact ⟨hm.1.1, hm.2.1, hm.2.2⟩
    have i2 : IntervalIntegrable (fun t => c * (γ t - p)⁻¹) volume a b :=
      (continuous_const.mul (Continuous.inv₀ (hγ.sub continuous_const)
        fun t => sub_ne_zero.2 (hne t))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
    exact intervalIntegral.integral_congr fun t _ => hgne _ (hne t)
  have neIm : ∀ {z : ℂ}, z.im ≠ p.im → z ≠ p := fun h e => h (by rw [e])
  have neRe : ∀ {z : ℂ}, z.re ≠ p.re → z ≠ p := fun h e => h (by rw [e])
  have s1 := side (fun x : ℝ => (x : ℂ) + ((-h : ℝ) : ℂ) * I) 0 T hT.le (by fun_prop)
    (fun t ht => by simpa using ⟨ht, neg_nonpos.1 hh.le⟩) (fun t => neIm (by simpa using h3.ne))
  have s2 := side (fun x : ℝ => (x : ℂ) + ((0 : ℝ) : ℂ) * I) 0 T hT.le (by fun_prop)
    (fun t ht => by simpa using ⟨ht, neg_nonpos.1 hh.le⟩) (fun t => neIm (by simpa using h4.ne'))
  have s3 := side (fun y : ℝ => ((T : ℝ) : ℂ) + (y : ℂ) * I) (-h) 0 hh.le (by fun_prop)
    (fun t ht => by simpa [hT.le] using ht) (fun t => neRe (by simpa using h2.ne'))
  have s4 := side (fun y : ℝ => ((0 : ℝ) : ℂ) + (y : ℂ) * I) (-h) 0 hh.le (by fun_prop)
    (fun t ht => by simpa [hT.le] using ht) (fun t => neRe (by simpa using h1.ne))
  rw [s1, s2, s3, s4] at H
  have hi := inv_rect (T := T) (h := h) (p := p) h1 h2 h3 h4
  linear_combination H + c * hi

end AIM397.NonrealZero
