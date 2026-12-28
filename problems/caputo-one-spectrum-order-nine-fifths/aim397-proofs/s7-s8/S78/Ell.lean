import S78.Trans
import S78.Dense

/-!
# The kernel identity behind (6.1)

With `P(ξ) = 3/2 - δ + 2πiξ`, `K = N_A/N_B` and `ℓ` the inverse `L²` Fourier transform of
`(P-1)K(P)`, the element `(0, lam ℓ s)` of `X` satisfies
`T_B (0, lam ℓ s) (v) = s^{1/2-δ} a(v/s - 1) 1_{v>s}` (`TB_lam`).
-/

open MeasureTheory Set Filter Topology FourierTransform

namespace AIM397.S78

open AIM397.Assembly
open AIM397.NonrealZero (alpha G c d b N_B)

/-! ## The function `a` -/

lemma d_pos (r : ℝ) (hr : 0 ≤ r) : 0 < d r := by
  have h1 : r ^ (2 * alpha) = (r ^ alpha) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, mul_comm]; norm_num
  have h2 : G < 2 := by
    have : Real.cos (Real.pi / 5) < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_zero] at this
    rw [G]; linarith
  have h3 : 0 ≤ r ^ alpha := Real.rpow_nonneg hr _
  rw [d, h1]
  rcases h3.eq_or_lt with h4 | h4
  · rw [← h4]; norm_num
  · nlinarith [sq_nonneg (r ^ alpha - 1), mul_pos (sub_pos.2 h2) h4]

/-- `a` extended by 0 to the negative axis; continuous. -/
noncomputable def ap (r : ℝ) : ℝ := a (max r 0)

lemma ap_of_pos {r : ℝ} (hr : 0 < r) : ap r = a r := by rw [ap, max_eq_left hr.le]
lemma ap_of_nonpos {r : ℝ} (hr : r ≤ 0) : ap r = 0 := by
  rw [ap, max_eq_right hr, a, Real.zero_rpow (by norm_num [alpha]), zero_div]

lemma continuous_ap : Continuous ap := by
  have h1 : Continuous fun r : ℝ => max r 0 := by fun_prop
  have h2 : ∀ p : ℝ, 0 < p → Continuous fun r : ℝ => (max r 0) ^ p := fun p hp =>
    (Real.continuous_rpow_const hp.le).comp h1
  have h3 : Continuous fun r : ℝ => d (max r 0) := by
    simp only [d]
    exact ((h2 _ (by norm_num [alpha])).sub ((h2 _ (by norm_num [alpha])).const_mul _)).add_const _
  exact (h2 _ (by norm_num [alpha])).div h3 fun r => (d_pos _ (le_max_right _ _)).ne'

/-! ## The substitution `s = v/(1+r)` -/

lemma dil_image {v : ℝ} (hv : 0 < v) : (fun r => v / (1 + r)) '' Ioi 0 = Ioo 0 v := by
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr : 0 < r := hr
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨v / s - 1, ?_, ?_⟩
    · change 0 < v / s - 1
      have := (one_lt_div h0).2 h1
      linarith
    · beta_reduce
      rw [add_sub_cancel]; field_simp

lemma dil_deriv (v : ℝ) : ∀ r ∈ Ioi (0 : ℝ),
    HasDerivWithinAt (fun r => v / (1 + r)) (-(v / (1 + r) ^ 2)) (Ioi 0) r := by
  intro r (hr : 0 < r)
  have h : HasDerivAt (fun r : ℝ => 1 + r) 1 r := by simpa using (hasDerivAt_id r).const_add 1
  have := (h.inv (by positivity)).const_mul v
  refine (this.congr_deriv ?_).hasDerivWithinAt
  ring

lemma dil_inj {v : ℝ} (hv : 0 < v) : InjOn (fun r => v / (1 + r)) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) h
  have h : v / (1 + x) = v / (1 + y) := h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have := mul_left_cancel₀ hv.ne' h
  linarith

lemma dil_abs {v r : ℝ} (hv : 0 < v) : |-(v / (1 + r) ^ 2)| = v / (1 + r) ^ 2 := by
  rw [abs_neg, abs_of_nonneg (by positivity)]

lemma integral_dil {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ} (hv : 0 < v)
    (g : ℝ → F) :
    ∫ s in Ioo 0 v, g s = ∫ r in Ioi (0 : ℝ), (v / (1 + r) ^ 2) • g (v / (1 + r)) := by
  rw [← dil_image hv, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (dil_deriv v)
    (dil_inj hv)]
  simp only [dil_abs hv]

lemma integrableOn_dil {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ} (hv : 0 < v)
    (g : ℝ → F) :
    IntegrableOn g (Ioo 0 v) ↔
      IntegrableOn (fun r => (v / (1 + r) ^ 2) • g (v / (1 + r))) (Ioi 0) := by
  rw [← dil_image hv, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (dil_deriv v) (dil_inj hv)]
  simp only [dil_abs hv]

/-! ## The line -/

/-- `P(ξ) = 3/2 - δ + 2πiξ`. -/
noncomputable def line (δ ξ : ℝ) : ℂ :=
  ((3 / 2 - δ : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I

@[simp] lemma line_re (δ ξ : ℝ) : (line δ ξ).re = 3 / 2 - δ := by simp [line]

lemma line_sub_one (δ ξ : ℝ) :
    line δ ξ - 1 = ((1 / 2 - δ : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
  rw [line]; push_cast; ring

lemma continuous_line (δ : ℝ) : Continuous (line δ) := by
  unfold line; fun_prop

/-- `K(P(ξ))`. -/
noncomputable def Kl (δ ξ : ℝ) : ℂ := N_A (line δ ξ) / N_B (line δ ξ)

variable {δ : ℝ}

lemma line_norm_sq (h : δ < 1 / 2) (ξ : ℝ) : 1 + ξ ^ 2 ≤ ‖line δ ξ‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, line_re]
  have : (line δ ξ).im = 2 * Real.pi * ξ := by simp [line]
  rw [this]
  have h1 : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ξ)]

lemma Kl_facts (h1 : Sec1Kernels) (h3 : Sec3) (hδ : Admissible δ) :
    Continuous (fun ξ => N_A (line δ ξ)) ∧ Continuous (Kl δ) ∧ Integrable (Kl δ) ∧
      MemLp (fun ξ => (line δ ξ - 1) * Kl δ ξ) 2 ∧ Integrable (fun ξ => N_A (line δ ξ)) := by
  obtain ⟨⟨ha, hb, -, -⟩, -, -, hA, hB, -⟩ := h1
  have h := hδ.2.1
  have hre : ∀ ξ, line δ ξ ∈ {s : ℂ | 0 < s.re} := fun ξ => by
    change 0 < (line δ ξ).re; rw [line_re]; linarith
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have cA : Continuous fun ξ => N_A (line δ ξ) :=
    hA.continuousOn.comp_continuous (continuous_line δ) hre
  have cB : Continuous fun ξ => N_B (line δ ξ) :=
    hB.continuousOn.comp_continuous (continuous_line δ) hre
  have hne : ∀ ξ, N_B (line δ ξ) ≠ 0 := fun ξ => hδ.2.2 _ (line_re δ ξ)
  have cK : Continuous (Kl δ) := cA.div cB hne
  obtain ⟨C, hC, hK⟩ := h3.2.2.2 δ hδ
  have hK' : ∀ ξ, ‖Kl δ ξ‖ ≤ C * (‖line δ ξ‖ ^ 2)⁻¹ := fun ξ => by
    have := (hK _ (line_re δ ξ)).2
    rwa [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] at this
  have hbd : ∀ ξ, ‖Kl δ ξ‖ ≤ C * (1 + ξ ^ 2)⁻¹ := fun ξ => (hK' ξ).trans (by
    gcongr; exact line_norm_sq h ξ)
  have iK : Integrable (Kl δ) :=
    Integrable.mono' (integrable_inv_one_add_sq.const_mul C) cK.aestronglyMeasurable
      (.of_forall hbd)
  refine ⟨cA, cK, iK, ?_, ?_⟩
  · have cs : Continuous fun ξ => (line δ ξ - 1) * Kl δ ξ :=
      ((continuous_line δ).sub continuous_const).mul cK
    rw [memLp_two_iff_integrable_sq_norm cs.aestronglyMeasurable]
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul ((2 * C) ^ 2))
      (cs.norm.pow 2).aestronglyMeasurable (.of_forall fun ξ => ?_)
    have h2 := line_norm_sq h ξ
    have h0 : 1 ≤ ‖line δ ξ‖ := by
      by_contra! hh
      nlinarith [norm_nonneg (line δ ξ), sq_nonneg ξ]
    have h4 : ‖line δ ξ - 1‖ ≤ 2 * ‖line δ ξ‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith
    have h5 : ‖(line δ ξ - 1) * Kl δ ξ‖ ≤ 2 * C * ‖line δ ξ‖⁻¹ := by
      rw [norm_mul]
      calc _ ≤ 2 * ‖line δ ξ‖ * (C * (‖line δ ξ‖ ^ 2)⁻¹) :=
            mul_le_mul h4 (hK' ξ) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (2 * C * ‖line δ ξ‖⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      _ = (2 * C) ^ 2 * (‖line δ ξ‖ ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
      _ ≤ _ := by gcongr
  · have e : (fun ξ => N_A (line δ ξ)) = fun ξ => N_B (line δ ξ) * Kl δ ξ := by
      funext ξ; rw [Kl, mul_div_cancel₀ _ (hne ξ)]
    rw [e]
    refine iK.bdd_mul (c := ∫ r in Ioi (0 : ℝ), ‖b r‖) cB.aestronglyMeasurable
      (.of_forall fun ξ => ?_)
    refine norm_integral_le_of_norm_le hb.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [norm_mul, Complex.norm_real]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [show (1 + (r : ℂ)) = ((1 + r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re, line_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

/-! ## Inversion for `N_A` -/

lemma one_add_cpow {r : ℝ} (hr : 0 < 1 + r) (w : ℂ) :
    (1 + (r : ℂ)) ^ w = Complex.exp (w * Real.log (1 + r)) := by
  rw [show (1 + (r : ℂ)) = ((1 + r : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'), ← Complex.ofReal_log hr.le,
    mul_comm]

/-- `t ↦ a(1/t - 1)`, extended by 0. -/
noncomputable def aM (t : ℝ) : ℂ := (ap (1 / t - 1) : ℂ)

lemma aM_int (z : ℂ) : (∀ r ∈ Ioi (0 : ℝ), ((1 : ℝ) / (1 + r) ^ 2) •
      ((((1 / (1 + r) : ℝ) : ℂ) ^ (z - 1)) • aM (1 / (1 + r))) =
        (a r : ℂ) * (1 + (r : ℂ)) ^ (-(z + 1))) := by
  intro r (hr : 0 < r)
  have h1 : 0 < 1 + r := by linarith
  rw [aM, one_div_one_div, add_sub_cancel_left, ap_of_pos hr, one_add_cpow h1,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)),
    ← Complex.ofReal_log (by positivity), Complex.real_smul, smul_eq_mul]
  have h2 : (((1 : ℝ) / (1 + r) ^ 2 : ℝ) : ℂ) = Complex.exp (-2 * Real.log (1 + r)) := by
    rw [show (-2 * Real.log (1 + r) : ℂ) = ((-2 * Real.log (1 + r) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    congr 1
    rw [mul_comm, Real.exp_mul, Real.exp_log h1, Real.rpow_neg h1.le, Real.rpow_ofNat, one_div]
  rw [h2, one_div, Real.log_inv, ← mul_assoc, ← Complex.exp_add, mul_comm _ (a r : ℂ)]
  congr 2
  push_cast; ring

lemma aM_support {z : ℂ} : ∀ t ∈ Ioi (0 : ℝ) \ Ioo 0 1, ((t : ℂ) ^ (z - 1)) • aM t = 0 := by
  rintro t ⟨h0, h1⟩
  have h0 : (0 : ℝ) < t := h0
  have : 1 ≤ t := by by_contra! hh; exact h1 ⟨h0, hh⟩
  rw [aM, ap_of_nonpos (by rw [sub_nonpos]; exact (div_le_one h0).2 this)]
  simp

lemma mellin_aM (z : ℂ) : mellin aM z = N_A (z + 1) := by
  rw [mellin, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx => hx.1 : Ioo (0 : ℝ) 1 ⊆ Ioi 0) (aM_support (z := z)), integral_dil one_pos, N_A]
  exact setIntegral_congr_fun measurableSet_Ioi (aM_int z)

lemma mellinConvergent_aM (h1 : Sec1Kernels) {z : ℂ} (hz : 0 ≤ (z + 1).re) :
    MellinConvergent aM z := by
  have h := (h1.2.2.1 (z + 1) hz).1
  have h2 : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ (z - 1)) • aM t) (Ioo 0 1) := by
    rw [integrableOn_dil one_pos]
    exact h.congr_fun (fun r hr => (aM_int z r hr).symm) measurableSet_Ioi
  exact h2.of_forall_sdiff_eq_zero measurableSet_Ioi (aM_support (z := z))

lemma inversion (h1 : Sec1Kernels) (h3 : Sec3) (hδ : Admissible δ) (τ : ℝ) :
    ∫ ξ : ℝ, N_A (line δ ξ) * Complex.exp ((line δ ξ - 1) * τ) = (ap (Real.exp τ - 1) : ℂ) := by
  have iA := (Kl_facts h1 h3 hδ).2.2.2.2
  have h := hδ.2.1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have eM : ∀ ξ : ℝ, mellin aM (((1 / 2 - δ : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) =
      N_A (line δ ξ) := fun ξ => by
    rw [mellin_aM, ← line_sub_one, sub_add_cancel]
  have hv : Complex.VerticalIntegrable (mellin aM) (1 / 2 - δ) := by
    have h2 : Integrable fun ξ : ℝ => mellin aM (((1 / 2 - δ : ℝ) : ℂ) +
        ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by simpa only [eM] using iA
    exact (integrable_comp_mul_left_iff
      (fun y : ℝ => mellin aM (((1 / 2 - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) hpi).1 h2
  have hx : 0 < Real.exp (-τ) := Real.exp_pos _
  have hcont : ContinuousAt aM (Real.exp (-τ)) := by
    have : ContinuousAt (fun t : ℝ => 1 / t - 1) (Real.exp (-τ)) :=
      (continuousAt_const.div continuousAt_id hx.ne').sub continuousAt_const
    exact Complex.continuous_ofReal.continuousAt.comp (continuous_ap.continuousAt.comp this)
  have hinv := mellinInv_mellin_eq (1 / 2 - δ) aM hx
    (mellinConvergent_aM h1 (by simp; linarith)) hv hcont
  have hr : aM (Real.exp (-τ)) = (ap (Real.exp τ - 1) : ℂ) := by
    rw [aM, one_div, Real.exp_neg, inv_inv]
  rw [← hr, ← hinv, mellinInv, one_div,
    ← abs_of_pos (show 0 < (2 * Real.pi)⁻¹ by positivity), ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  beta_reduce
  rw [eM, ← line_sub_one, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'),
    ← Complex.ofReal_log hx.le, Real.log_exp, smul_eq_mul, mul_comm]
  congr 2
  push_cast; ring

/-! ## `T_B` of the elements `(0, lam ℓ s)` -/

/-- `ℓ`: the inverse Fourier transform of `(P-1)K(P)`. -/
noncomputable def ell (hm : MemLp (fun ξ => (line δ ξ - 1) * Kl δ ξ) 2) :
    Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hm.toLp _)

lemma toFun_ell (h : δ < 1 / 2) (hm : MemLp (fun ξ => (line δ ξ - 1) * Kl δ ξ) 2) {s t : ℝ}
    (hs : 0 < s) (ht : t ∈ Ioc (0 : ℝ) 1) :
    toFun δ (0, lam (ell hm) s) t = s ^ (1 / 2 - δ) *
      (∫ ξ : ℝ, Kl δ ξ * Complex.exp ((line δ ξ - 1) * (Real.log t - Real.log s : ℝ))).re := by
  rw [toFun_lam h _ hs ht, ell, parseval (by linarith) _ hm]
  congr 2
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  beta_reduce
  have h0 : line δ ξ - 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    rw [Complex.sub_re, line_re] at this
    simp at this; linarith
  rw [← line_sub_one]
  field_simp

lemma TB_ell_complex (h1 : Sec1Kernels) (h3 : Sec3) (hδ : Admissible δ) (τ : ℝ) :
    IntegrableOn (fun r : ℝ => (∫ ξ : ℝ, Kl δ ξ * Complex.exp ((line δ ξ - 1) *
        (τ - Real.log (1 + r) : ℝ))) * ((b r / (1 + r) : ℝ) : ℂ)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), (∫ ξ : ℝ, Kl δ ξ * Complex.exp ((line δ ξ - 1) *
        (τ - Real.log (1 + r) : ℝ))) * ((b r / (1 + r) : ℝ) : ℂ) = (ap (Real.exp τ - 1) : ℂ) := by
  obtain ⟨-, cK, iK, -, -⟩ := Kl_facts h1 h3 hδ
  have h := hδ.2.1
  have hb : IntegrableOn b (Ioi 0) := h1.1.2.1
  let F : ℝ → ℝ → ℂ := fun r ξ => Complex.exp ((line δ ξ - 1) * τ - line δ ξ * Real.log (1 + |r|)) *
    ((b r : ℂ) * Kl δ ξ)
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (Integrable.mul_prod hb.ofReal iK).bdd_mul
      (f := fun p : ℝ × ℝ => Complex.exp ((line δ p.2 - 1) * τ - line δ p.2 * Real.log (1 + |p.1|)))
      (c := Real.exp ((1 / 2 - δ) * τ)) ?_ (.of_forall fun p => ?_)
    · have := (continuous_line δ).measurable
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have h5 : 0 ≤ Real.log (1 + |p.1|) := Real.log_nonneg (by linarith [abs_nonneg p.1])
      have e : ((line δ p.2 - 1) * τ - line δ p.2 * Real.log (1 + |p.1|)).re =
          (1 / 2 - δ) * τ - (3 / 2 - δ) * Real.log (1 + |p.1|) := by
        rw [Complex.sub_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal, Complex.sub_re, line_re,
          Complex.one_re]
        ring
      rw [e]
      nlinarith
  have hin : ∀ r ∈ Ioi (0 : ℝ), ∫ ξ : ℝ, F r ξ = (∫ ξ : ℝ, Kl δ ξ * Complex.exp ((line δ ξ - 1) *
        (τ - Real.log (1 + r) : ℝ))) * ((b r / (1 + r) : ℝ) : ℂ) := by
    intro r (hr : 0 < r)
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    have h2 : (((1 + r)⁻¹ : ℝ) : ℂ) = Complex.exp (-Real.log (1 + r)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by linarith)]
    simp only [F]
    rw [abs_of_pos hr, div_eq_mul_inv, Complex.ofReal_mul, h2,
      show (line δ ξ - 1) * τ - line δ ξ * Real.log (1 + r) =
        (line δ ξ - 1) * ((τ - Real.log (1 + r) : ℝ) : ℂ) + -Real.log (1 + r) by push_cast; ring,
      Complex.exp_add]
    ring
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.congr_fun hF.integral_prod_left hin measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hin, integral_integral_swap hF,
      ← inversion h1 h3 hδ τ]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    have hne : N_B (line δ ξ) ≠ 0 := hδ.2.2 _ (line_re δ ξ)
    have e : N_A (line δ ξ) = N_B (line δ ξ) * Kl δ ξ := by rw [Kl, mul_div_cancel₀ _ hne]
    beta_reduce
    rw [e, N_B, mul_assoc, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    simp only [F]
    rw [abs_of_pos hr, one_add_cpow (by linarith), sub_eq_add_neg, Complex.exp_add, neg_mul]
    ring

/-- The key identity: `T_B (0, lam ℓ s) (v) = s^{1/2-δ} a(v/s - 1)`, and `0` for `v ≤ s`. -/
theorem TB_lam (h1 : Sec1Kernels) (h3 : Sec3) (hδ : Admissible δ)
    (hm : MemLp (fun ξ => (line δ ξ - 1) * Kl δ ξ) 2) {s v : ℝ} (hs : 0 < s)
    (hv : v ∈ Ioc (0 : ℝ) 1) :
    TB (toFun δ (0, lam (ell hm) s)) v = s ^ (1 / 2 - δ) * ap (v / s - 1) := by
  obtain ⟨i, e⟩ := TB_ell_complex h1 h3 hδ (Real.log v - Real.log s)
  have hexp : Real.exp (Real.log v - Real.log s) = v / s := by
    rw [Real.exp_sub, Real.exp_log hv.1, Real.exp_log hs]
  rw [hexp] at e
  have e2 := congrArg Complex.re e
  rw [Complex.ofReal_re] at e2
  have e3 := Complex.reCLM.integral_comp_comm i
  simp only [Complex.reCLM_apply] at e3
  rw [← e2, ← e3, TB, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have h2 : v / (1 + r) ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hv.1 (by linarith), (quot_mem ⟨hv.1.le, hv.2⟩ hr).2⟩
  rw [toFun_ell hδ.2.1 hm hs h2, Complex.re_mul_ofReal, ← mul_assoc,
    Real.log_div hv.1.ne' (by linarith)]
  congr 6
  funext ξ
  congr 4
  ring

end AIM397.S78
