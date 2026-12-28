import ROBIN.Defs
open MeasureTheory Set Metric
open scoped Real ENNReal

/-! The disc: divergence identity for functions that are `C¹` near the closed disc, and the
elementary lower bound `α - α²/(4π)` for every real `α`. -/
namespace RobinDisc

/-- `∫_∂ f = ∫ div (f X)` on the unit disc, `X` the position vector. -/
lemma disc_div' (f : ℂ → ℝ) (hf : ∀ z ∈ closedBall (0:ℂ) 1, DifferentiableAt ℝ f z)
    (hc : ContinuousOn (fun z => 2 * f z + fderiv ℝ f z z) (closedBall 0 1)) :
    ∫ t in (-π)..π, f (circleMap 0 1 t) =
      ∫ z in ball (0:ℂ) 1, (2 * f z + fderiv ℝ f z z) := by
  set G : ℂ → ℝ := fun z => 2 * f z + fderiv ℝ f z z
  have hcs : Continuous fun p : ℝ × ℝ => (p.1:ℂ) * Complex.exp (p.2 * Complex.I) := by fun_prop
  have hmem : ∀ r ∈ Icc (0:ℝ) 1, ∀ t : ℝ, (r:ℂ) * Complex.exp (t * Complex.I) ∈ closedBall (0:ℂ) 1 := by
    intro r hr t
    simp [abs_of_nonneg hr.1, hr.2]
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have e1 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p.1 • (ball (0:ℂ) 1).indicator G (Complex.polarCoord.symm p) =
      ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π, p.1 * G ((p.1:ℂ) * Complex.exp (p.2 * Complex.I)) := by
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨r, t⟩
    have hs : Complex.polarCoord.symm (r, t) = (r:ℂ) * Complex.exp (t * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]; push_cast; ring
    by_cases h0 : 0 < r
    · by_cases ht : t ∈ Ioo (-π) π
      · by_cases h1 : r < 1
        · simp [indicator, h0, h1, ht.1, ht.2, hs, abs_of_pos h0]
        · simp [indicator, h0, h1, ht.1, ht.2, hs, abs_of_pos h0]
      · simp only [indicator, mem_prod, ht, and_false, ite_false]
    · simp [indicator, h0]
  rw [e1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm]
  · rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    have hd : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r : ℝ => r^2 * f (r * Complex.exp (t*Complex.I)))
        (r * G ((r:ℂ) * Complex.exp (t*Complex.I))) r := by
      intro r hr
      rw [uIcc_of_le zero_le_one] at hr
      have h1 : HasDerivAt (fun r : ℝ => (r:ℂ) * Complex.exp (t*Complex.I))
          (Complex.exp (t*Complex.I)) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (t*Complex.I))
      have h2 := (hf _ (hmem r hr t)).hasFDerivAt.comp_hasDerivAt r h1
      have h3 : fderiv ℝ f ((r:ℂ) * Complex.exp (t*Complex.I)) ((r:ℂ) * Complex.exp (t*Complex.I))
          = r * fderiv ℝ f ((r:ℂ) * Complex.exp (t*Complex.I)) (Complex.exp (t*Complex.I)) := by
        rw [← Complex.real_smul, map_smul, smul_eq_mul]
      refine ((hasDerivAt_pow 2 r).mul h2).congr_deriv ?_
      simp only [G, h3, Function.comp_apply]; push_cast; ring
    have hci : ContinuousOn (fun r : ℝ => r * G ((r:ℂ) * Complex.exp (t*Complex.I))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_id.mul (hc.comp (Continuous.continuousOn (by fun_prop)) fun r hr => hmem r hr t)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at this
    simp only [this]; simp [circleMap]
  · have : ContinuousOn (fun p : ℝ × ℝ => p.1 * G ((p.1:ℂ) * Complex.exp (p.2 * Complex.I)))
        (Icc 0 1 ×ˢ Icc (-π) π) :=
      continuous_fst.continuousOn.mul (hc.comp hcs.continuousOn fun p hp => hmem p.1 hp.1 p.2)
    rw [Measure.prod_restrict]
    exact (this.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

lemma perim_ball_pos : 0 < perimeter (ball 0 1) := by
  rw [perimeter, frontier_ball 0 one_ne_zero]; exact ENNReal.toReal_pos circ_pos.ne' circ_lt_top.ne

lemma area_ball : area (ball 0 1) = π := by simp [area, Complex.volume_ball]

/-- The boundary term on the disc: `(2πb/L) ∫_∂ f = b ∫ div (f X)`. -/
lemma disc_bdry (b : ℝ) (g f : ℂ → ℝ) (hg : Continuous g)
    (hf : ∀ z ∈ closedBall (0:ℂ) 1, DifferentiableAt ℝ f z)
    (hc : ContinuousOn (fun z => 2 * f z + fderiv ℝ f z z) (closedBall 0 1))
    (hgf : ∀ z : ℂ, ‖z‖ = 1 → f z = b * g z) :
    2*π*b / perimeter (ball 0 1) * ∫ z in frontier (ball (0:ℂ) 1), g z ∂μH[1] =
      ∫ z in ball (0:ℂ) 1, (2 * f z + fderiv ℝ f z z) := by
  have hL := perim_ball_pos
  have h1 := circ_integral g hg
  have hf' : frontier (ball (0:ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have : (μH[1] (sphere (0:ℂ) 1)).toReal = perimeter (ball 0 1) := by rw [perimeter, hf']
  rw [this] at h1
  rw [← disc_div' f hf hc, hf']
  have e : ∀ t : ℝ, f (circleMap 0 1 t) = b * g (circleMap 0 1 t) := fun t => hgf _ (by simp)
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, div_mul_eq_mul_div, div_eq_iff hL.ne']
  linear_combination b * h1

/-- Lower bound for the disc, `α = 2πb`, any real `b`. -/
lemma disc_energy' (b : ℝ) (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    (2*b - b^2) * (∫ z in ball (0:ℂ) 1, u z ^ 2) ≤
      energy (ball 0 1) (2*π*b / perimeter (ball 0 1)) u := by
  have c0 := hu.continuous
  have c1 := hu.continuous_fderiv one_ne_zero
  have c2 := c1.clm_apply continuous_id
  simp only [id] at c2
  have hD : ∀ z, HasFDerivAt (fun z => b * u z ^ 2) (b • ((2 * u z) • fderiv ℝ u z)) z := by
    intro z
    have := ((hu.differentiable one_ne_zero z).hasFDerivAt.pow 2).const_mul b
    simpa using this
  have hF : ∀ z, fderiv ℝ (fun z => b * u z ^ 2) z z = b * (2 * u z * fderiv ℝ u z z) := by
    intro z; rw [(hD z).fderiv]; simp
  have h2 := disc_bdry b (fun z => u z ^ 2) (fun z => b * u z ^ 2) (by fun_prop)
    (fun z _ => (hD z).differentiableAt) (by simp_rw [hF]; fun_prop) (fun z _ => rfl)
  simp_rw [hF] at h2
  rw [energy, h2, ← integral_const_mul,
    ← integral_add (intOn_ball (by fun_prop)) (intOn_ball (by fun_prop))]
  refine setIntegral_mono_on (intOn_ball (by fun_prop)) (intOn_ball (by fun_prop))
    measurableSet_ball fun z hz => ?_
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
  have k1 : |fderiv ℝ u z z| ≤ ‖fderiv ℝ u z‖ := by
    have := (fderiv ℝ u z).le_opNorm z
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (fderiv ℝ u z)]
  have k2 : (fderiv ℝ u z z)^2 ≤ ‖fderiv ℝ u z‖^2 := sq_le_sq' (abs_le.1 k1).1 (abs_le.1 k1).2
  nlinarith [sq_nonneg (fderiv ℝ u z z + b * u z)]

/-- `F(disc;α) ≥ α - α²/(4π)` for every real `α`. -/
lemma disc_lowerE (α : ℝ) : ((α - α^2/(4*π) : ℝ) : EReal) ≤ FE (ball 0 1) α := by
  refine le_iInf fun u => EReal.coe_le_coe_iff.2 ?_
  obtain ⟨u, hu, hpos⟩ := u
  have hp := Real.pi_pos
  have h := disc_energy' (α/(2*π)) u hu
  rw [show 2*π*(α/(2*π)) = α by field_simp] at h
  have := (le_div_iff₀ hpos).2 h
  rw [quot, area_ball]
  calc α - α^2/(4*π) = π * (2*(α/(2*π)) - (α/(2*π))^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hp.le

end RobinDisc
