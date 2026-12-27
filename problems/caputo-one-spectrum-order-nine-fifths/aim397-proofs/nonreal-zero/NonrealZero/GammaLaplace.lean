import NonrealZero.Defs

/-! The rotated gamma integral: `∫_0^∞ t^{a-1} e^{-zt} dt = Γ(a) z^{-a}` for `Re z > 0`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

lemma rpow_exp_integrable {s k : ℝ} (hs : -1 < s) (hk : 0 < k) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(k * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (b := k) hs one_pos hk
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

lemma laplace_norm {a : ℝ} {z : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-(z * t))‖ = t ^ (a - 1) * Real.exp (-(z.re * t)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

lemma laplace_meas (a : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-(z * t)))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ (by fun_prop))
  exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht)))

lemma laplace_integrable {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-(z * t))) (Ioi 0) := by
  refine Integrable.mono' (rpow_exp_integrable (s := a - 1) (by linarith) hz) (laplace_meas a z) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (laplace_norm ht).le

lemma laplace_differentiableAt {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun z : ℂ =>
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-(z * t))) z := by
  have hs : Metric.ball z (z.re / 2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (z : ℂ) (t : ℝ) =>
      (-(t : ℂ)) * ((t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-(z * t))))
    (bound := fun t => t ^ a * Real.exp (-(z.re / 2 * t))) hs
    (Eventually.of_forall fun w => laplace_meas a w) (laplace_integrable ha hz)
    ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).aestronglyMeasurable.mul (laplace_meas a z))
    ?_ (rpow_exp_integrable (by linarith) (by linarith)) ?_).2.differentiableAt
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw => ?_
    have ht : 0 < t := ht
    have hre : z.re / 2 ≤ w.re := by
      have h1 := (Complex.abs_re_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw)
      rw [Complex.sub_re] at h1
      linarith [(abs_lt.1 h1).1]
    rw [norm_mul, laplace_norm ht, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
      ← mul_assoc, mul_comm t, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    gcongr
  · refine Eventually.of_forall fun t w _ => ?_
    have h : HasDerivAt (fun w : ℂ => -(w * t)) (-(1 * (t : ℂ))) w :=
      ((hasDerivAt_id w).mul_const _).neg
    exact (h.cexp.const_mul ((t : ℂ) ^ ((a : ℂ) - 1))).congr_deriv (by ring)

theorem laplace_cpow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-(z * t)) =
      (Real.Gamma a : ℂ) * z ^ (-(a : ℂ)) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ =>
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-(z * t))) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (laplace_differentiableAt ha hw).differentiableWithinAt) hopen
  have h2 : AnalyticOnNhd ℂ (fun z : ℂ => (Real.Gamma a : ℂ) * z ^ (-(a : ℂ)))
      {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hopen
    exact ((differentiableAt_id.cpow_const (Or.inl hw)).const_mul _).differentiableWithinAt
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hpre (z₀ := ((1 : ℝ) : ℂ)) (by simp) ?_ hz
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] ((1 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  refine ht.frequently (Eventually.frequently ?_)
  have hpos : ∀ᶠ x : ℝ in 𝓝[≠] 1, 0 < x :=
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  filter_upwards [hpos] with x hx
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (a : ℂ)) (r := x) (by simpa) hx
  rw [h, Complex.Gamma_ofReal, mul_comm, Complex.cpow_neg, one_div, Complex.inv_cpow]
  rw [Complex.arg_ofReal_of_nonneg hx.le]
  exact Real.pi_pos.ne

end AIM397.NonrealZero
