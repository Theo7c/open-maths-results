import BridgeS4.Basics
import Kernels.Symbols
import NonrealZero.Main

/-!
# AIM 397, Lemma 4.2 (powers, density of polynomials) and `dim ker T_B ≥ 2`

NOT CERTIFIED.
-/

open MeasureTheory Set Filter Topology ENNReal

namespace AIM397.BridgeS4

open AIM397.Assembly

open NonrealZero (alpha c d b N_B)

/-! ## Powers -/

/-- If `p(0) = c0` and `p' = φ` a.e. with `t^δ φ ∈ L²`, then `p` is the function of a point of `X`. -/
lemma toFun_mk {δ : ℝ} (c0 : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp (fun s => s ^ δ * φ s) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    EqOn (toFun δ ((c0, hφ.toLp _) : X)) (fun t => c0 + ∫ s in (0 : ℝ)..t, φ s) (Icc 0 1) := by
  intro t ht
  change c0 + ∫ s in (0 : ℝ)..t, s ^ (-δ) * (hφ.toLp _ : ℝ → ℝ) s = _
  congr 1
  refine integral_congr_Ioo ?_ ht
  filter_upwards [hφ.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with s hs hs0
  rw [hs, ← mul_assoc, ← Real.rpow_add hs0.1]; simp

lemma power_memLp {δ : ℝ} {P : ℂ} (hP : 3 / 2 - δ < P.re) :
    MemLp (fun s : ℝ => ((s ^ δ : ℝ) : ℂ) * ((P - 1) * (s : ℂ) ^ (P - 2))) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h : MemLp (fun s : ℝ => s ^ (δ + (P.re - 2))) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have := memLp_weight (δ := -(δ + (P.re - 2))) (by linarith)
    rwa [neg_neg] at this
  refine (h.const_mul ‖P - 1‖).of_le ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioo
    have h1 : ContinuousAt (fun s : ℝ => s ^ δ) s := Real.continuousAt_rpow_const _ _ (Or.inl hs.1.ne')
    have h2 : ContinuousAt (fun s : ℝ => (s : ℂ) ^ (P - 2)) s :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hs.1.ne')
    exact ((Complex.continuous_ofReal.continuousAt.comp h1).mul
      (continuousAt_const.mul h2)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h0 : 0 ≤ s ^ δ := Real.rpow_nonneg hs.1.le _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0,
      Complex.norm_cpow_eq_rpow_re_of_pos hs.1, norm_norm, Real.rpow_add hs.1,
      Real.norm_of_nonneg (mul_nonneg h0 (Real.rpow_nonneg hs.1.le _))]
    simp only [Complex.sub_re, Complex.re_ofNat]
    exact le_of_eq (by ring)

lemma power_integral {P : ℂ} (hP : 1 < P.re) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (P - 1) * (s : ℂ) ^ (P - 2) = (t : ℂ) ^ (P - 1) := by
  have h1 : P - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this; linarith
  rw [intervalIntegral.integral_const_mul, integral_cpow (Or.inl (by
    simp only [Complex.sub_re, Complex.re_ofNat]; linarith)), show P - 2 + 1 = P - 1 by ring,
    Complex.ofReal_zero, Complex.zero_cpow h1, sub_zero, mul_div_cancel₀ _ h1]

lemma power_intervalIntegrable {P : ℂ} (hP : 1 < P.re) (t : ℝ) :
    IntervalIntegrable (fun s : ℝ => (P - 1) * (s : ℂ) ^ (P - 2)) volume 0 t :=
  (intervalIntegral.intervalIntegrable_cpow' (by
    simp only [Complex.sub_re, Complex.re_ofNat]; linarith)).const_mul _

/-- **Lemma 4.2, powers.** -/
theorem powers_mem {δ : ℝ} (h1 : δ < 1 / 2) {P : ℂ} (hP : 3 / 2 - δ < P.re) : ∃ x y : X,
    EqOn (toFun δ x) (fun t => ((t : ℂ) ^ (P - 1)).re) (Icc 0 1) ∧
      EqOn (toFun δ y) (fun t => ((t : ℂ) ^ (P - 1)).im) (Icc 0 1) := by
  have hP1 : 1 < P.re := by linarith
  have hm := power_memLp hP
  have hr : MemLp (fun s : ℝ => s ^ δ * ((P - 1) * (s : ℂ) ^ (P - 2)).re) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    convert hm.re using 2 with s
    exact (Complex.re_ofReal_mul _ _).symm
  have hi : MemLp (fun s : ℝ => s ^ δ * ((P - 1) * (s : ℂ) ^ (P - 2)).im) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    convert hm.im using 2 with s
    exact (Complex.im_ofReal_mul _ _).symm
  refine ⟨(0, hr.toLp _), (0, hi.toLp _), fun t ht => ?_, fun t ht => ?_⟩
  · rw [toFun_mk 0 hr ht]
    simp only [zero_add]
    rw [← power_integral hP1 t]
    exact Complex.reCLM.intervalIntegral_comp_comm (power_intervalIntegrable hP1 t)
  · rw [toFun_mk 0 hi ht]
    simp only [zero_add]
    rw [← power_integral hP1 t]
    exact Complex.imCLM.intervalIntegral_comp_comm (power_intervalIntegrable hP1 t)

/-! ## Polynomials -/

lemma exists_antideriv (c0 : ℝ) (R : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, ∀ t : ℝ, Q.eval t = c0 + ∫ s in (0 : ℝ)..t, R.eval s := by
  induction R using Polynomial.induction_on' generalizing c0 with
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp c0
    obtain ⟨B, hB⟩ := hq 0
    refine ⟨A + B, fun t => ?_⟩
    simp only [Polynomial.eval_add, hA, hB]
    rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)]
    ring
  | monomial n a =>
    refine ⟨Polynomial.C c0 + Polynomial.monomial (n + 1) (a / (n + 1)), fun t => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial,
      intervalIntegral.integral_const_mul, integral_pow]
    simp; ring

/-- **Lemma 4.2, density of polynomials.** -/
theorem poly_dense {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : Polynomial ℝ) (y : X), EqOn (toFun δ y) (fun t => Q.eval t) (Icc 0 1) ∧
      ‖x - y‖ < ε := by
  set μ := volume.restrict (Ioo (0 : ℝ) 1) with hμ
  have hprob : IsProbabilityMeasure μ := ⟨by simp [hμ]⟩
  set η : ℝ≥0∞ := ENNReal.ofReal (ε / 4) with hη
  have hη0 : η ≠ 0 := by simp [hη, hε]
  have hg := Lp.memLp x.2
  -- `g ≈ ψ` bounded, `s^{-δ} ψ ≈ χ` continuous, `χ ≈ R` polynomial
  obtain ⟨ψ, hψ, hψL⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) hη0
  have hwψ : MemLp (fun s => s ^ (-δ) * ψ s) 2 μ := by
    have := (memLp_weight h1).const_mul ‖ψ‖
    refine this.of_le (by
      exact ((by fun_prop : Measurable fun s : ℝ => s ^ (-δ)).mul
        ψ.continuous.measurable).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [norm_mul, norm_mul, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm s) (norm_nonneg _)
  obtain ⟨χ, hχ, hχL⟩ := hwψ.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) hη0
  obtain ⟨R, hR⟩ := exists_polynomial_near_of_continuousOn 0 1 χ χ.continuous.continuousOn
    (ε / 4) (by linarith)
  have hle1 : ∀ s ∈ Ioo (0 : ℝ) 1, ‖s ^ δ‖ ≤ 1 := fun s hs => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    exact Real.rpow_le_one hs.1.le hs.2.le h0.le
  have hRL : MemLp (fun s => s ^ δ * R.eval s) 2 μ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (R.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine MemLp.of_bound ((by fun_prop : Measurable fun s : ℝ => s ^ δ).mul
      R.continuous.measurable).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hle1 s hs)).trans (hM s (Ioo_subset_Icc_self hs))
  obtain ⟨Q, hQ⟩ := exists_antideriv x.1 R
  refine ⟨Q, (x.1, hRL.toLp _), fun t ht => by rw [toFun_mk x.1 hRL ht]; exact (hQ t).symm, ?_⟩
  have e1 : ‖x - (x.1, hRL.toLp _)‖ = ‖x.2 - hRL.toLp _‖ := by
    rw [Prod.norm_def]; simp
  rw [e1, Lp.norm_def]
  have e2 : eLpNorm (x.2 - hRL.toLp _ : Lp ℝ 2 μ) 2 μ =
      eLpNorm ((x.2 - ψ : ℝ → ℝ) + ((fun s => s ^ δ * (s ^ (-δ) * ψ s - χ s)) +
        fun s => s ^ δ * (χ s - R.eval s))) 2 μ := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub x.2 (hRL.toLp _), hRL.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with s h2 h3 hs
    rw [h2, Pi.sub_apply, h3]
    simp only [Pi.add_apply, Pi.sub_apply]
    have : s ^ δ * s ^ (-δ) = 1 := by rw [← Real.rpow_add hs.1]; simp
    linear_combination (-ψ s) * this
  have m1 : AEStronglyMeasurable (x.2 - ψ : ℝ → ℝ) μ := hg.1.sub hψL.1
  have m0 : AEStronglyMeasurable (fun s : ℝ => s ^ δ) μ :=
    (by fun_prop : Measurable fun s : ℝ => s ^ δ).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun s => s ^ δ * (s ^ (-δ) * ψ s - χ s)) μ :=
    m0.mul (hwψ.1.sub hχL.1)
  have m3 : AEStronglyMeasurable (fun s => s ^ δ * (χ s - R.eval s)) μ :=
    m0.mul (hχL.1.sub R.continuous.aestronglyMeasurable)
  have b2 : eLpNorm (fun s => s ^ δ * (s ^ (-δ) * ψ s - χ s)) 2 μ ≤ η := by
    refine (eLpNorm_mono_ae ?_).trans hχ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hle1 s hs)
  have b3 : eLpNorm (fun s => s ^ δ * (χ s - R.eval s)) 2 μ ≤ η := by
    refine (eLpNorm_le_of_ae_bound (C := ε / 4) ?_).trans (by simp [hη])
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hle1 s hs)).trans ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hR s (Ioo_subset_Icc_self hs)).le
  have htot : eLpNorm (x.2 - hRL.toLp _ : Lp ℝ 2 μ) 2 μ ≤ ENNReal.ofReal (3 * (ε / 4)) := by
    rw [e2]
    refine (eLpNorm_add_le m1 (m2.add m3) (by norm_num)).trans ?_
    refine (add_le_add hψ ((eLpNorm_add_le m2 m3 (by norm_num)).trans (add_le_add b2 b3))).trans ?_
    rw [hη, ← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact le_of_eq (by congr 1; ring)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_lt ?_
  rw [ENNReal.toReal_ofReal (by linarith)]
  linarith

/-! ## Two independent elements of the kernel -/

lemma TB_zero (f : ℝ → ℝ) : TB f 0 = f 0 * ∫ r in Ioi (0 : ℝ), b r / (1 + r) := by
  rw [TB, ← integral_const_mul]; simp

lemma TB_power {z : ℂ} (hz : 1 < z.re) (h0 : N_B z = 0) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    TB (fun t => ((t : ℂ) ^ (z - 1)).re) v = 0 ∧ TB (fun t => ((t : ℂ) ^ (z - 1)).im) v = 0 := by
  rcases hv.1.eq_or_lt with rfl | hv0
  · have h1 : z - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this; linarith
    rw [TB_zero, TB_zero]; simp [Complex.zero_cpow h1]
  · have hi := Kernels.T_B_cpow_integrable (s := z) (by linarith) hv0
    have he := Kernels.T_B_cpow z hv0
    rw [h0, zero_mul, Kernels.T_B] at he
    constructor
    · have := Complex.reCLM.integral_comp_comm hi
      rw [he, map_zero] at this
      refine Eq.trans ?_ this
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul]; ring
    · have := Complex.imCLM.integral_comp_comm hi
      rw [he, map_zero] at this
      refine Eq.trans ?_ this
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul]; ring

/-- **Lemma 4.3, lower bound.** -/
theorem two_le_finrank {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1 / 2) {T : X →L[ℝ] X} (hT : RepTB δ T)
    [FiniteDimensional ℝ T.ker] : 2 ≤ Module.finrank ℝ T.ker := by
  obtain ⟨z, hz0, hzr, hzi, -⟩ := NonrealZero.exists_nonreal_zero
  obtain ⟨x, y, hx, hy⟩ := powers_mem (δ := δ) h1 (P := z) (by linarith)
  have hker : ∀ w : X, (∀ v ∈ Icc (0 : ℝ) 1, TB (toFun δ w) v = 0) → w ∈ T.ker := fun w hw =>
    LinearMap.mem_ker.2 (eq_zero_of_toFun h1 fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      exact (hT w ht').trans (hw t ht'))
  have hxk : x ∈ T.ker := hker x fun v hv => by
    rw [TB_congr hx hv]; exact (TB_power (by linarith) hz0 hv).1
  have hyk : y ∈ T.ker := hker y fun v hv => by
    rw [TB_congr hy hv]; exact (TB_power (by linarith) hz0 hv).2
  have hli : LinearIndependent ℝ ![(⟨x, hxk⟩ : T.ker), ⟨y, hyk⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h2 : s • x + t • y = 0 := congrArg Subtype.val hst
    have h3 : ∀ v ∈ Icc (0 : ℝ) 1,
        s * ((v : ℂ) ^ (z - 1)).re + t * ((v : ℂ) ^ (z - 1)).im = 0 := by
      intro v hv
      have e := toFun_add h1 (s • x) (t • y) hv
      have e0 := toFun_smul δ (0 : ℝ) x hv
      rw [h2] at e
      simp only [zero_smul, zero_mul] at e0
      rw [e0] at e
      simp only [toFun_smul δ s x hv, toFun_smul δ t y hv, hx hv, hy hv] at e
      exact e.symm
    have hs : s = 0 := by simpa using h3 1 (by simp)
    refine ⟨hs, ?_⟩
    have h4 := h3 (Real.exp (-(Real.pi / 2 / z.im))) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
      have : 0 ≤ Real.pi / 2 / z.im := by positivity
      linarith)⟩
    rw [hs, zero_mul, zero_add] at h4
    refine (mul_eq_zero.1 h4).resolve_right ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.exp_im,
      Complex.im_ofReal_mul]
    have : -(Real.pi / 2 / z.im) * (z - 1).im = -(Real.pi / 2) := by
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      field_simp
    rw [this, Real.sin_neg, Real.sin_pi_div_two]
    exact mul_ne_zero (Real.exp_pos _).ne' (by norm_num)
  simpa using hli.fintype_card_le_finrank

end AIM397.BridgeS4
