import S56.Lemma62

/-!
# Lemma 6.1: `T_A J = T_B A₀` with `A₀` bounded on `X`
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b N_B)

/-! ## The operator `Q x (t) = t^{δ-1}(p(1-t) - p(1))` -/

lemma norm_evL_sub {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖evL h1 (1 - t) - evL h1 1‖ ≤ (1 - 2 * δ)⁻¹ ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
  have hd : 0 < 1 - 2 * δ := by linarith
  set f : H1 := (memLp_wt h1 (1 - t)).toLp _ - (memLp_wt h1 1).toLp _ with hf
  have e1 : evL h1 (1 - t) - evL h1 1 =
      (innerSL ℝ f).comp (ContinuousLinearMap.snd ℝ ℝ _) := by
    rw [evL, evL, hf, map_sub, ContinuousLinearMap.sub_comp]; abel
  have e2 : ‖f‖ ^ 2 ≤ (1 - 2 * δ)⁻¹ * t := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have : ∫ s, inner ℝ (f s) (f s) ∂I01 =
        ∫ s in Ioo (0 : ℝ) 1, (Ici (1 - t)).indicator (fun s => s ^ (-δ * 2)) s := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((memLp_wt h1 (1 - t)).toLp _) ((memLp_wt h1 1).toLp _),
        (memLp_wt h1 (1 - t)).coeFn_toLp, (memLp_wt h1 1).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with s a1 a2 a3 hs
      have e : s ^ (-δ * 2) = s ^ (-δ) * s ^ (-δ) := by
        rw [← Real.rpow_add hs.1]; congr 1; ring
      rw [hf, a1, Pi.sub_apply, a2, a3, indicator_of_mem (mem_Iio.2 hs.2)]
      by_cases h : s < 1 - t
      · rw [indicator_of_mem (mem_Iio.2 h), indicator_of_notMem (show s ∉ Ici (1 - t) from not_le.2 h)]; simp
      · rw [indicator_of_notMem (by simpa using h), indicator_of_mem (mem_Ici.2 (not_lt.1 h)), e]
        simp; ring
    rw [this, setIntegral_indicator measurableSet_Ici]
    have hs : Ioo (0 : ℝ) 1 ∩ Ici (1 - t) = Ico (1 - t) 1 := by
      ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨by linarith [ht.2], h⟩, h'⟩
    rw [hs, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [ht.1]), integral_rpow (.inl (by linarith)),
      Real.one_rpow, div_eq_inv_mul]
    have h3 : -δ * 2 + 1 = 1 - 2 * δ := by ring
    rw [h3]
    gcongr
    have := Real.rpow_le_rpow_of_exponent_ge (x := 1 - t) (by linarith [ht.2])
      (by linarith [ht.1]) (by linarith : 1 - 2 * δ ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  rw [e1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm]
  have h3 : ‖f‖ ≤ (1 - 2 * δ)⁻¹ ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) ht.1.le, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le e2
  calc _ ≤ ‖f‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_snd_le ..
    _ ≤ _ := by rwa [mul_one]

lemma exists_Q {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) : ∃ Q : X →L[ℝ] H1, ∀ x, Q x =ᵐ[I01]
    fun t => t ^ (δ - 1) * (toFun δ x (1 - t) - toFun δ x 1) := by
  have hw : MemLp (fun t : ℝ => t ^ (-(1 / 2 - δ))) 2 I01 := memLp_weight (by linarith)
  have hp : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → projIcc (0 : ℝ) 1 zero_le_one (1 - t) = 1 - t := by
    intro t ht
    rw [projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hv : ∀ x, ∀ t : ℝ, ((t ^ (δ - 1)) • (evL h1 (projIcc (0 : ℝ) 1 zero_le_one (1 - t)) - evL h1 1)) x =
      t ^ (δ - 1) * (toFun δ x (projIcc (0 : ℝ) 1 zero_le_one (1 - t)) - toFun δ x 1) := by
    intro x t
    rw [smul_apply, sub_apply, smul_eq_mul,
      evL_apply h1 (projIcc 0 1 _ (1 - t)).2, evL_apply h1 (by simp)]
  obtain ⟨M, hM⟩ := exists_family
    (fun t => (t ^ (δ - 1)) • (evL h1 (projIcc (0 : ℝ) 1 zero_le_one (1 - t)) - evL h1 1))
    (hw.const_mul ((1 - 2 * δ)⁻¹ ^ (1 / 2 : ℝ))) (fun x => by
      simp only [hv]
      have h2 := measurable_toFun δ x
      have h3 : Measurable fun t : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one (1 - t) : Icc (0 : ℝ) 1) : ℝ) :=
        (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))).measurable
      have h4 := h2.comp h3
      exact (Measurable.mul (by fun_prop) (h4.sub_const _)).aestronglyMeasurable)
    (fun t ht => by
      have h3 : 0 ≤ t ^ (δ - 1) := Real.rpow_nonneg ht.1.le _
      try dsimp only
      rw [norm_smul, Real.norm_of_nonneg h3, hp t ht]
      calc _ ≤ t ^ (δ - 1) * ((1 - 2 * δ)⁻¹ ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (norm_evL_sub h0 h1 ht) h3
        _ = (1 - 2 * δ)⁻¹ ^ (1 / 2 : ℝ) * (t ^ (δ - 1) * t ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add ht.1]; congr 2; ring)
  refine ⟨M, fun x => ?_⟩
  filter_upwards [hM x, ae_restrict_mem measurableSet_Ioo] with t e ht
  rw [e, hv, hp t ht]

/-! ## Convolution of two measures -/

/-- The image of `μ × ν` under addition. -/
noncomputable def cv (μ ν : Measure ℝ) : Measure ℝ := (μ.prod ν).map fun q => q.1 + q.2

section cv

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

instance : IsFiniteMeasure (cv μ ν) := by unfold cv; infer_instance

lemma cv_Iio (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) : cv μ ν (Iio 0) = 0 := by
  rw [cv, Measure.map_apply (by fun_prop) measurableSet_Iio]
  refine measure_mono_null (t := (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0)) (fun q hq => ?_)
    (measure_union_null (by simp [Measure.prod_prod, hμ]) (by simp [Measure.prod_prod, hν]))
  have hq : q.1 + q.2 < 0 := hq
  by_contra h
  simp only [mem_union, mem_prod, mem_Iio, mem_univ, and_true, true_and, not_or, not_lt] at h
  linarith [h.1, h.2]

lemma sym_cv (ξ : ℝ) : sym (cv μ ν) ξ = sym μ ξ * sym ν ξ := by
  have hm : Measurable fun y => ch y ξ := measurable_ch.comp measurable_prodMk_right
  rw [sym, cv, integral_map (by fun_prop) hm.aestronglyMeasurable, sym, sym, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [ch]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma Dil_cv (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) (g : H1) : ∀ᵐ v ∂I01,
    Dil (cv μ ν) g v = ∫ y, Dil ν g (v * Real.exp (-y)) * Real.exp (-y / 2) ∂μ := by
  have hg := (Lp.stronglyMeasurable g).measurable
  filter_upwards [ae_integrable_dil (cv μ ν) (cv_Iio μ ν hμ hν) g] with v hv
  have hm : Measurable fun y => g (v * Real.exp (-y)) * Real.exp (-y / 2) := by fun_prop
  rw [Dil, cv, integral_map (by fun_prop) hm.aestronglyMeasurable]
  rw [cv, integrable_map_measure hm.aestronglyMeasurable (by fun_prop)] at hv
  refine (integral_prod _ hv).trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [Function.comp]
  rw [Dil, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  try dsimp only
  have e1 : Real.exp (-(y + z)) = Real.exp (-y) * Real.exp (-z) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(y + z) / 2) = Real.exp (-z / 2) * Real.exp (-y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring_nf

end cv

/-! ## The measure of integration -/

lemma finite_mE {δ : ℝ} (h1 : δ < 1 / 2) : IsFiniteMeasure (mE δ) := by
  have h := exp_neg_integrableOn_Ioi 0 (by linarith : 0 < 1 / 2 - δ)
  refine isFiniteMeasure_withDensity_ofReal (f := fun y => Real.exp (-((1 / 2 - δ) * y))) ?_
  have : (fun y => Real.exp (-((1 / 2 - δ) * y))) = fun y => Real.exp (-(1 / 2 - δ) * y) := by
    funext y; congr 1; ring
  rw [this]; exact h.2

lemma integral_mE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) (F : ℝ → E) :
    ∫ y, F y ∂mE δ = ∫ y in Ioi (0 : ℝ), Real.exp (-((1 / 2 - δ) * y)) • F y :=
  integral_dens (by fun_prop) (fun _ _ => (Real.exp_pos _).le) F

lemma sym_mE {δ : ℝ} (h1 : δ < 1 / 2) (ξ : ℝ) : sym (mE δ) ξ = (pt δ ξ - 1)⁻¹ := by
  have hre : (1 - pt δ ξ).re < 0 := by
    rw [Complex.sub_re, pt_re, Complex.one_re]; linarith
  have h := integral_exp_mul_complex_Ioi hre 0
  rw [sym, integral_mE]
  have e : ∫ y in Ioi (0 : ℝ), Real.exp (-((1 / 2 - δ) * y)) • ch y ξ =
      ∫ y in Ioi (0 : ℝ), Complex.exp ((1 - pt δ ξ) * y) := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    try dsimp only
    rw [Complex.real_smul, ch, Complex.ofReal_exp, ← Complex.exp_add, pt]
    congr 1; push_cast; ring
  rw [e, h]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [← neg_sub (pt δ ξ) 1, neg_div_neg_eq, one_div]

/-- `∫_0^t s^{-δ} g(s) ds = t^{1-δ} D g(t)`. -/
lemma toFun_mE (δ : ℝ) (g : H1) {t : ℝ} (ht : 0 < t) :
    toFun δ (0, g) t = t ^ (1 - δ) * Dil (mE δ) g t := by
  rw [toFun, zero_add, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    integral_exp_v ht, Dil, integral_mE, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  try dsimp only
  have e1 : t ^ (1 - δ) = t * t ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
  have e2 : Real.exp (-y) * Real.exp (-y * -δ) =
      Real.exp (-((1 / 2 - δ) * y)) * Real.exp (-y / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [Real.mul_rpow ht.le (Real.exp_pos _).le, ← Real.exp_mul, e1, smul_eq_mul]
  linear_combination (t * t ^ (-δ) * g (t * Real.exp (-y))) * e2

/-! ## `T_A` and `T_B` on functions of size `t^{1-δ}` -/

lemma exp_shift (δ : ℝ) {v : ℝ} (hv : 0 < v) (y G : ℝ) :
    (v * Real.exp (-y)) ^ (1 - δ) * G * Real.exp ((1 / 2 - δ) * y) =
      v ^ (1 - δ) * (G * Real.exp (-y / 2)) := by
  have e2 : Real.exp (-y * (1 - δ)) * Real.exp ((1 / 2 - δ) * y) = Real.exp (-y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.mul_rpow hv.le (Real.exp_pos _).le, ← Real.exp_mul]
  linear_combination (v ^ (1 - δ) * G) * e2

lemma Ker.TB_conv (hk : Ker) {δ : ℝ} (h1 : δ < 1 / 2) (g : H1) : ∀ᵐ v ∂I01,
    TB (toFun δ (0, g)) v = v ^ (1 - δ) * Dil (cv (mker δ b) (mE δ)) g v := by
  have f1 := finite_mk h1 (fun _ => b_nonneg) hk.hb
  have f2 := finite_mE h1
  filter_upwards [Dil_cv (mker δ b) (mE δ) mk_Iio (dens_Iio _) g, ae_restrict_mem measurableSet_Ioo]
    with v hv hv0
  rw [hv, TB, op_eq (δ := δ) measurable_b (fun _ => b_nonneg) (measurable_toFun δ _),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  try dsimp only
  rw [toFun_mE δ g (mul_pos hv0.1 (Real.exp_pos _)), exp_shift δ hv0.1]

lemma Ker.TA_conv (hk : Ker) {δ : ℝ} (h1 : δ < 1 / 2) {q : ℝ → ℝ} (hq : Measurable q) {g : H1}
    (hg : g =ᵐ[I01] fun t => t ^ (δ - 1) * q t) : ∀ᵐ v ∂I01,
    TA q v = v ^ (1 - δ) * Dil (mker δ a) g v := by
  have f1 := finite_mk h1 (fun _ => a_nonneg) hk.ha
  have h2 : ∀ᵐ t ∂I01, q t = t ^ (1 - δ) * g t := by
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with t e ht
    rw [e, ← mul_assoc, ← Real.rpow_add ht.1]; simp
  filter_upwards [ae_dil (mker δ a) mk_Iio h2, ae_restrict_mem measurableSet_Ioo] with v hv hv0
  rw [TA, op_eq (δ := δ) measurable_a (fun _ => a_nonneg) hq, Dil, ← integral_const_mul]
  refine integral_congr_ae (hv.mono fun y hy => ?_)
  try dsimp only
  rw [hy, exp_shift δ hv0.1]

/-! ## Constants and continuity -/

lemma div_mem {v r : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hr : 0 < r) : v / (1 + r) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hv.1 (by linarith), (div_le_one (by linarith)).2 (by linarith [hv.2])⟩

lemma int_op {k : ℝ → ℝ} (hk : Measurable k) (hk0 : ∀ r, 0 < r → 0 ≤ k r)
    (hi : IntegrableOn k (Ioi 0)) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun r => f (v / (1 + r)) * (k r / (1 + r))) (Ioi 0) := by
  have hm : Measurable fun r => f (v / (1 + r)) * (k r / (1 + r)) := by fun_prop
  refine (hi.const_mul M).mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
  have hr : 0 < r := hr
  have h1 := hM _ (div_mem hv hr)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (hk0 r hr) (by linarith))]
  exact mul_le_mul h1 (div_le_self (hk0 r hr) (by linarith)) (div_nonneg (hk0 r hr) (by linarith))
    ((abs_nonneg _).trans h1)

lemma op_const {k : ℝ → ℝ} (hk : Measurable k) (hk0 : ∀ r, 0 < r → 0 ≤ k r)
    (hi : IntegrableOn k (Ioi 0)) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ M) (m : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ r in Ioi (0 : ℝ), (m + f (v / (1 + r))) * (k r / (1 + r)) =
      m * (∫ r in Ioi (0 : ℝ), k r / (1 + r)) +
        ∫ r in Ioi (0 : ℝ), f (v / (1 + r)) * (k r / (1 + r)) := by
  have h1 := int_op hk hk0 hi (f := fun _ => 1) measurable_const (M := 1) (by simp) hv
  simp only [one_mul] at h1
  rw [← integral_const_mul, ← integral_add (h1.const_mul m) (int_op hk hk0 hi hf hM hv)]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only; ring

lemma Ker.TA_cont (hk : Ker) {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    ContinuousOn (TA (J (toFun δ x))) (Icc 0 1) := by
  let q : ℝ → ℝ := fun t => toFun δ x (projIcc 0 1 zero_le_one t)
  have hq : Continuous q := (toFun_continuousOn h1 x).comp_continuous (by fun_prop)
    fun t => (projIcc 0 1 _ t).2
  have hb : ∀ t, |q t| ≤ KX h1 * ‖x‖ := fun t => toFun_bound h1 x (projIcc 0 1 _ t).2
  have hB : 0 ≤ KX h1 * ‖x‖ := (abs_nonneg _).trans (hb 0)
  have hW : Continuous fun v => ∫ r in Ioi (0 : ℝ), q (1 - v / (1 + r)) * (a r / (1 + r)) := by
    refine continuous_of_dominated (bound := fun r => KX h1 * ‖x‖ * a r) (fun v => ?_) (fun v => ?_)
      (hk.ha.const_mul _) (.of_forall fun r => by fun_prop)
    · have ha := measurable_a
      have := hq.measurable
      exact (by fun_prop : Measurable fun r => q (1 - v / (1 + r)) * (a r / (1 + r))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have hr : 0 < r := hr
      have ha := a_nonneg hr
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg ha (by linarith))]
      exact mul_le_mul (hb _) (div_le_self ha (by linarith)) (div_nonneg ha (by linarith)) hB
  refine hW.continuousOn.congr fun v hv => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h2 := div_mem hv hr
  try dsimp only [J, q]
  rw [projIcc_of_mem zero_le_one ⟨by linarith [h2.2], by linarith [h2.1]⟩]

lemma mB_pos (h : Sec1Kernels) : 0 < ∫ r in Ioi (0 : ℝ), b r / (1 + r) := by
  obtain ⟨-, -, h2, h3⟩ := h.2.2.2.2.2 1 one_pos
  have e : N_B ((1 : ℝ) : ℂ) = ((∫ r in Ioi (0 : ℝ), b r / (1 + r) : ℝ) : ℂ) := by
    rw [N_B, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun r => ?_)
    try dsimp only
    rw [Complex.ofReal_one, Complex.cpow_neg_one]
    push_cast; rw [div_eq_mul_inv]
  rw [e, Complex.ofReal_re] at h3
  exact h2.trans h3

/-- **Lemma 6.1.** -/
theorem lemma61 (hs : Sec1Kernels) (h3 : Sec3) {δ : ℝ} (hδ : Admissible δ) {T : X →L[ℝ] X}
    (hT : RepTB δ T) : ∃ A₀ : X →L[ℝ] X, ∀ x : X,
      EqOn (toFun δ (T (A₀ x))) (TA (J (toFun δ x))) (Icc 0 1) := by
  have hk := Ker.of hs
  obtain ⟨h0, h1, hne⟩ := hδ
  obtain ⟨C₃, hC₃, hN⟩ := h3.2.2.2 δ ⟨h0, h1, hne⟩
  have f1 := finite_mk h1 (fun _ => b_nonneg) hk.hb
  have f2 := finite_mk h1 (fun _ => a_nonneg) hk.ha
  have f3 := finite_mE h1
  have hpt : ∀ ξ, pt δ ξ - 1 ≠ 0 := by
    intro ξ h
    have := congrArg Complex.re h
    rw [Complex.sub_re, pt_re, Complex.one_re, Complex.zero_re] at this
    linarith
  obtain ⟨R₁, hR₁⟩ := exists_solve01 (cv (mker δ b) (mE δ)) (mker δ a)
    (cv_Iio _ _ mk_Iio (dens_Iio _)) mk_Iio ⟨2 * C₃, by positivity⟩
    (fun ξ => by
      rw [sym_cv, sym_mk_b, sym_mk_a, sym_mE h1]
      have h4 := (hN (pt δ ξ) (pt_re δ ξ)).2
      have hB : 0 < ‖N_B (pt δ ξ)‖ := norm_pos_iff.2 (hne _ (pt_re δ ξ))
      have hp := one_le_pt h1 ξ
      have hp0 : 0 < ‖pt δ ξ‖ := by linarith
      have hP : 0 < ‖pt δ ξ - 1‖ := norm_pos_iff.2 (hpt ξ)
      have h5 : ‖pt δ ξ - 1‖ ≤ 2 * ‖pt δ ξ‖ ^ 2 := by
        have := norm_sub_le (pt δ ξ) 1
        rw [norm_one] at this
        nlinarith
      change _ ≤ 2 * C₃ * _
      rw [norm_div, div_le_iff₀ hB, Real.rpow_neg hp0.le, Real.rpow_ofNat] at h4
      rw [norm_mul, norm_inv]
      refine h4.trans ?_
      have h6 : (‖pt δ ξ‖ ^ 2)⁻¹ ≤ 2 * ‖pt δ ξ - 1‖⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hP]
        linarith
      calc _ = C₃ * ‖N_B (pt δ ξ)‖ * (‖pt δ ξ‖ ^ 2)⁻¹ := by ring
        _ ≤ C₃ * ‖N_B (pt δ ξ)‖ * (2 * ‖pt δ ξ - 1‖⁻¹) := by gcongr
        _ = _ := by ring)
    (fun ξ => by
      rw [sym_cv, sym_mk_b, sym_mE h1]
      exact mul_ne_zero (hne _ (pt_re δ ξ)) (inv_ne_zero (hpt ξ)))
  obtain ⟨Q, hQ⟩ := exists_Q h0 h1
  have hmB := mB_pos hs
  set mB := ∫ r in Ioi (0 : ℝ), b r / (1 + r) with hmB'
  set mA := ∫ r in Ioi (0 : ℝ), a r / (1 + r) with hmA'
  refine ⟨((mA / mB) • evL h1 1).prod (R₁.comp Q), fun x => ?_⟩
  set g : H1 := R₁ (Q x) with hg
  set p1 := toFun δ x 1 with hp1
  have e0 : (((mA / mB) • evL h1 1).prod (R₁.comp Q)) x = (mA / mB * p1, g) := by
    refine Prod.ext ?_ rfl
    change (mA / mB) * evL h1 1 x = _
    rw [evL_apply h1 (by simp)]
  rw [e0]
  let q : ℝ → ℝ := fun t => toFun δ x (1 - t) - p1
  have hqm : Measurable q := ((measurable_toFun δ x).comp (by fun_prop)).sub_const _
  have hqb : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ KX h1 * ‖x‖ + KX h1 * ‖x‖ := fun t ht =>
    (abs_sub _ _).trans (add_le_add (toFun_bound h1 x ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (toFun_bound h1 x (by simp)))
  have key : ∀ᵐ v ∂I01, toFun δ (T (mA / mB * p1, g)) v = TA (J (toFun δ x)) v := by
    filter_upwards [hk.TB_conv h1 g, hk.TA_conv h1 hqm (hQ x), hR₁ (Q x),
      ae_restrict_mem measurableSet_Ioo] with v v1 v2 v3 hv
    have hv' := Ioo_subset_Icc_self hv
    have e1 : TB (toFun δ (mA / mB * p1, g)) v = mA / mB * p1 * mB + TB (toFun δ (0, g)) v := by
      rw [hmB', TB, TB, ← op_const measurable_b (fun _ => b_nonneg) hk.hb (measurable_toFun δ (0, g))
        (fun t ht => toFun_bound h1 (0, g) ht) _ hv']
      simp only [toFun, zero_add]
    have e2 : TA (J (toFun δ x)) v = p1 * mA + TA q v := by
      rw [hmA', TA, TA, ← op_const measurable_a (fun _ => a_nonneg) hk.ha hqm hqb _ hv']
      simp only [q, J, add_sub_cancel]
    rw [hT _ hv', e1, e2, v1, v2, v3]
    field_simp
  refine Measure.eqOn_Icc_of_ae_eq volume zero_ne_one ?_ (toFun_continuousOn h1 _)
    (hk.TA_cont h1 x)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact key

end AIM397.S56
