import S56.Oper
import S56.Series

/-!
# Lemma 6.2: `I^β = T_B ∘ R` with `R` bounded on `X`
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b N_B)

/-! ## Bounded operators `X → L²(0,1)` from families of functionals -/

lemma exists_family (l : ℝ → X →L[ℝ] ℝ) {w : ℝ → ℝ} (hw : MemLp w 2 I01)
    (hm : ∀ x, AEStronglyMeasurable (fun t => l t x) I01)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, ‖l t‖ ≤ w t) :
    ∃ M : X →L[ℝ] H1, ∀ x, M x =ᵐ[I01] fun t => l t x := by
  have h1 : ∀ x, ∀ᵐ t ∂I01, ‖l t x‖ ≤ ‖x‖ * ‖w t‖ := fun x =>
    (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht => by
      calc _ ≤ ‖l t‖ * ‖x‖ := (l t).le_opNorm x
        _ ≤ w t * ‖x‖ := by gcongr; exact hb t ht
        _ ≤ ‖w t‖ * ‖x‖ := by gcongr; exact le_abs_self _
        _ = _ := mul_comm _ _)
  have h2 : ∀ x, MemLp (fun t => l t x) 2 I01 := fun x => hw.of_le_mul (hm x) (h1 x)
  let A : X →ₗ[ℝ] H1 :=
    { toFun := fun x => (h2 x).toLp _
      map_add' := fun x y => by
        rw [← MemLp.toLp_add]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 (.of_forall fun t => by simp)
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 (.of_forall fun t => by simp) }
  refine ⟨A.mkContinuous ‖hw.toLp w‖ fun x => ?_, fun x => (h2 x).coeFn_toLp⟩
  rw [mul_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h1 x, (h2 x).coeFn_toLp, hw.coeFn_toLp] with t a1 a2 a3
  change ‖((h2 x).toLp _ : ℝ → ℝ) t‖ ≤ _
  rwa [a2, a3]

lemma aesm_toFun {δ : ℝ} (x : X) (μ : Measure ℝ) : AEStronglyMeasurable (toFun δ x) μ :=
  (measurable_toFun δ x).aestronglyMeasurable

/-- `G x = β t^{β+δ-1} p + t^β g`, i.e. `t^δ (t^β p)'`. -/
lemma exists_G {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) : ∃ G : X →L[ℝ] H1, ∀ x, G x =ᵐ[I01]
    fun t => beta * t ^ (beta + δ - 1) * toFun δ x t + t ^ beta * x.2 t := by
  have hβ := beta_pos
  have hK := KX_one h1
  have hw : MemLp (fun t : ℝ => t ^ (-(1 / 5 : ℝ))) 2 I01 := memLp_weight (by norm_num)
  have hm : ∀ t ∈ Ioo (0 : ℝ) 1, t ^ (beta + δ - 1) ≤ t ^ (-(1 / 5 : ℝ)) := fun t ht =>
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by unfold beta; linarith)
  obtain ⟨M, hM⟩ := exists_family (fun t => (beta * t ^ (beta + δ - 1)) • evL h1 (projIcc 0 1 zero_le_one t))
    (hw.const_mul (beta * KX h1)) (fun x => by
      have : AEStronglyMeasurable (fun t => beta * t ^ (beta + δ - 1) * toFun δ x (projIcc 0 1 zero_le_one t)) I01 := by
        have h2 := measurable_toFun δ x
        have h3 : Measurable fun t : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) :=
          (continuous_subtype_val.comp continuous_projIcc).measurable
        have h4 := h2.comp h3
        exact (Measurable.mul (by fun_prop) h4).aestronglyMeasurable
      refine this.congr (.of_forall fun t => ?_)
      simp only [smul_apply, smul_eq_mul]
      rw [evL_apply h1 (projIcc 0 1 _ t).2])
    (fun t ht => by
      have h3 : 0 ≤ t ^ (beta + δ - 1) := Real.rpow_nonneg ht.1.le _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ beta * t ^ (-(1 / 5 : ℝ)) * KX h1 := by
            have h4 := Real.rpow_nonneg ht.1.le (-(1 / 5 : ℝ))
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hm t ht) hβ.le) (norm_evL h1 _)
              (norm_nonneg _) (mul_nonneg hβ.le h4)
        _ = _ := by ring)
  obtain ⟨N, hN⟩ := exists_clm (𝕜 := ℝ) (m := I01) (n := I01)
    (fun (f : ℝ → ℝ) t => (Ioo (0 : ℝ) 1).indicator (fun t => t ^ beta) t * f t) 1
    (fun f g h => h.mono fun t ht => by dsimp only; rw [ht])
    (fun f g => .of_forall fun t => by simp [mul_add])
    (fun a f => .of_forall fun t => by simp; ring)
    (fun f => (Lp.memLp f).of_le_mul (c := 1)
      ((Measurable.indicator (by fun_prop) measurableSet_Ioo).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)) (.of_forall fun t => by
          rw [norm_mul]; gcongr
          by_cases h : t ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem h, Real.norm_of_nonneg (Real.rpow_nonneg h.1.le _)]
            exact Real.rpow_le_one h.1.le h.2.le hβ.le
          · rw [indicator_of_notMem h]; simp))
    (fun f => by
      have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := I01) (p := 2) (c := 1)
        (f := fun t => (Ioo (0 : ℝ) 1).indicator (fun t => t ^ beta) t * f t) (g := f)
        (.of_forall fun t => by
          rw [norm_mul]; gcongr
          by_cases h : t ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem h, Real.norm_of_nonneg (Real.rpow_nonneg h.1.le _)]
            exact Real.rpow_le_one h.1.le h.2.le hβ.le
          · rw [indicator_of_notMem h]; simp)
      simpa using this)
  refine ⟨M + N.comp (ContinuousLinearMap.snd ℝ ℝ _), fun x => ?_⟩
  filter_upwards [Lp.coeFn_add (M x) (N x.2), hM x, hN x.2, ae_restrict_mem measurableSet_Ioo]
    with t e1 e2 e3 ht
  change (M x + N x.2 : H1) t = _
  rw [e1, Pi.add_apply, e2, e3, indicator_of_mem ht]
  simp only [smul_apply, smul_eq_mul]
  rw [evL_apply h1 (projIcc 0 1 _ t).2, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]

/-- `t^β p(t) = ∫_0^t s^{-δ} (G x)(s) ds`. -/
lemma toFun_G {δ : ℝ} (h1 : δ < 1 / 2) {x : X} {g : H1} (hg : g =ᵐ[I01]
    fun t => beta * t ^ (beta + δ - 1) * toFun δ x t + t ^ beta * x.2 t) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : toFun δ (0, g) v = v ^ beta * toFun δ x v := by
  have hβ := beta_pos
  have hi : IntervalIntegrable (fun s : ℝ => beta * s ^ (beta - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hF : (fun t : ℝ => ∫ s in (0 : ℝ)..t, beta * s ^ (beta - 1)) = fun t => t ^ beta := by
    funext t
    rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hβ.ne', sub_zero]
    field_simp
  have hac : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ beta) 0 1 := by
    rw [← hF]
    exact hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have h := (hac.mono (sub_interval hv)).integral_deriv_mul_eq_sub
    ((toFun_ac h1 x).mono (sub_interval hv))
  rw [Real.zero_rpow hβ.ne', zero_mul, sub_zero] at h
  rw [← h, toFun, zero_add]
  apply intervalIntegral.integral_congr_ae
  have hn : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [hn, toFun_hasDerivAt h1 x, (ae_restrict_iff' measurableSet_Ioo).1 hg]
    with s s1 s2 s3 hs
  rw [uIoc_of_le hv.1] at hs
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne (hs.2.trans hv.2) s1⟩
  rw [(s2 hs').deriv, (Real.hasDerivAt_rpow_const (.inl hs.1.ne')).deriv]
  change s ^ (-δ) * g s = _
  rw [s3 hs']
  have e : s ^ (beta - 1) = s ^ (-δ) * s ^ (beta + δ - 1) := by
    rw [← Real.rpow_add hs.1]; congr 1; ring
  rw [e]; ring

/-! ## `I^β` as an integral over dilations -/

lemma image_exp_v {v : ℝ} (hv : 0 < v) : (fun y : ℝ => v * Real.exp (-y)) '' Ioi 0 = Ioo 0 v := by
  ext t; constructor
  · rintro ⟨x, hx, rfl⟩
    have : Real.exp (-x) < 1 := by simpa using hx
    exact ⟨by positivity, by dsimp only; nlinarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨-Real.log (t / v), ?_, ?_⟩
    · have := Real.log_neg (div_pos h0 hv) ((div_lt_one hv).2 h1)
      exact mem_Ioi.2 (by linarith)
    · dsimp only
      rw [neg_neg, Real.exp_log (div_pos h0 hv)]; field_simp

lemma integral_exp_v {v : ℝ} (hv : 0 < v) (F : ℝ → ℝ) :
    ∫ s in Ioo 0 v, F s = ∫ y in Ioi (0 : ℝ), v * Real.exp (-y) * F (v * Real.exp (-y)) := by
  rw [← image_exp_v hv, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun x => -(v * Real.exp (-x))) (fun x _ => ?_) (fun x _ y _ h => ?_)]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    try dsimp only
    rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  · have h2 : HasDerivAt (fun y : ℝ => v * Real.exp (-y)) (-(v * Real.exp (-x))) x :=
      ((hasDerivAt_neg x).exp.const_mul v).congr_deriv (by ring)
    exact h2.hasDerivWithinAt
  · have := mul_left_cancel₀ hv.ne' h
    simpa using this

lemma mβ_nonneg {δ : ℝ} (r : ℝ) (hr : 0 < r) :
    0 ≤ 1 / Real.Gamma beta * phi beta (3 / 2 - δ - beta) r :=
  mul_nonneg (one_div_nonneg.2 (Real.Gamma_pos_of_pos beta_pos).le) (phi_nonneg hr)

lemma integrable_mβ {δ : ℝ} (h1 : δ < 1 / 2) :
    IntegrableOn (fun y => 1 / Real.Gamma beta * phi beta (3 / 2 - δ - beta) y) (Ioi 0) :=
  (integrable_phi beta_pos (by unfold beta; norm_num) (by linarith)).const_mul _

lemma finite_mβ {δ : ℝ} (h1 : δ < 1 / 2) : IsFiniteMeasure (mβ δ) :=
  isFiniteMeasure_withDensity_ofReal (integrable_mβ h1).2

lemma integral_mβ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) (F : ℝ → E) :
    ∫ y, F y ∂mβ δ = ∫ y in Ioi (0 : ℝ),
      (1 / Real.Gamma beta * phi beta (3 / 2 - δ - beta) y) • F y :=
  integral_dens ((measurable_phi _ _).const_mul _) mβ_nonneg F

lemma RL_eq {δ : ℝ} {p P : ℝ → ℝ} {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, P t = t ^ beta * p t) :
    RL beta p v = ∫ y, P (v * Real.exp (-y)) * Real.exp ((1 / 2 - δ) * y) ∂mβ δ := by
  have hβ := beta_pos
  rw [integral_mβ]
  rcases hv.1.eq_or_lt with rfl | h0
  · have : P 0 = 0 := by rw [hP 0 hv, Real.zero_rpow hβ.ne', zero_mul]
    simp [RL, this]
  rw [RL, integral_exp_v h0, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  have hq := one_sub_exp_pos hy
  have hE := Real.exp_pos (-y)
  try dsimp only
  rw [hP _ ⟨by positivity, by nlinarith [hv.2]⟩, phi, smul_eq_mul]
  have e1 : v - v * Real.exp (-y) = v * (1 - Real.exp (-y)) := by ring
  have e2 : v ^ (beta - 1) * v = v ^ beta := by
    nth_rewrite 2 [← Real.rpow_one v]; rw [← Real.rpow_add h0]; congr 1; ring
  have e3 : Real.exp (-((3 / 2 - δ - beta) * y)) * Real.exp (-y * beta) *
      Real.exp ((1 / 2 - δ) * y) = Real.exp (-y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e1, Real.mul_rpow h0.le hq.le, Real.mul_rpow h0.le hE.le, ← Real.exp_mul, ← e2]
  linear_combination (-(1 / Real.Gamma beta * (1 - Real.exp (-y)) ^ (beta - 1) * v ^ (beta - 1) * v *
    p (v * Real.exp (-y)))) * e3

/-! ## The symbols -/

/-- The point `P = γ - 2πiξ`. -/
noncomputable def pt (δ ξ : ℝ) : ℂ := ((3 / 2 - δ : ℝ) : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I

lemma pt_re (δ ξ : ℝ) : (pt δ ξ).re = 3 / 2 - δ := by
  simp only [pt, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring

lemma one_le_pt {δ : ℝ} (h1 : δ < 1 / 2) (ξ : ℝ) : 1 ≤ ‖pt δ ξ‖ := by
  have := Complex.abs_re_le_norm (pt δ ξ)
  rw [pt_re, abs_of_pos (by linarith)] at this
  linarith

lemma pt_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (ξ : ℝ) :
    ‖pt δ ξ‖ ≤ 3 / 2 + |2 * Real.pi * ξ| := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
  linarith

lemma sym_mk_b (δ ξ : ℝ) : sym (mker δ b) ξ = N_B (pt δ ξ) :=
  sym_mk measurable_b (fun _ => b_nonneg) ξ

lemma sym_mk_a (δ ξ : ℝ) : sym (mker δ a) ξ = N_A (pt δ ξ) :=
  sym_mk measurable_a (fun _ => a_nonneg) ξ

lemma sym_mβ {δ : ℝ} (h1 : δ < 1 / 2) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖sym (mβ δ) ξ‖ ≤ 1 / Real.Gamma beta * ((Real.pi / |2 * Real.pi * ξ|) ^ beta / beta) := by
  have hG := Real.Gamma_pos_of_pos beta_pos
  have hω : 2 * Real.pi * ξ ≠ 0 := by have := Real.pi_pos; positivity
  have h := phi_symbol (σ := 3 / 2 - δ - beta) beta_pos (by unfold beta; norm_num) (by linarith) hω
  have e : sym (mβ δ) ξ = (1 / Real.Gamma beta : ℝ) * ∫ y in Ioi (0 : ℝ),
      (phi beta (3 / 2 - δ - beta) y : ℂ) * Complex.exp ((2 * Real.pi * ξ * y : ℝ) * Complex.I) := by
    rw [sym, integral_mβ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    try dsimp only
    rw [ch, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    congr 4; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr

lemma sym_mβ_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖sym (mβ δ) ξ‖ ≤ C * ‖pt δ ξ‖ ^ (-beta) := by
  have := finite_mβ h1
  have hG := Real.Gamma_pos_of_pos beta_pos
  have hβ := beta_pos
  have hπ := Real.pi_pos
  set M := (mβ δ).real univ
  have hM : 0 ≤ M := measureReal_nonneg
  set D := 1 / Real.Gamma beta * ((3 * Real.pi) ^ beta / beta) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨M * 3 ^ beta + D, by positivity, fun ξ => ?_⟩
  have hp1 := one_le_pt h1 ξ
  have hp2 := pt_le h0 h1 ξ
  have hp0 : 0 < ‖pt δ ξ‖ := by linarith
  rcases le_or_gt |2 * Real.pi * ξ| 1 with h | h
  · calc _ ≤ M := norm_sym_le _ ξ
      _ = M * 3 ^ beta * 3 ^ (-beta) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]; simp
      _ ≤ M * 3 ^ beta * ‖pt δ ξ‖ ^ (-beta) := by
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos hp0 (by linarith) (by linarith)
      _ ≤ _ := by gcongr; linarith
  · have hξ : ξ ≠ 0 := by rintro rfl; norm_num at h
    have hω : 0 < |2 * Real.pi * ξ| := by linarith
    calc _ ≤ _ := sym_mβ h1 hξ
      _ ≤ 1 / Real.Gamma beta * ((3 * Real.pi / ‖pt δ ξ‖) ^ beta / beta) := by
          gcongr ?_ * (?_ ^ _ / _)
          rw [div_le_div_iff₀ hω hp0]
          nlinarith
      _ = D * ‖pt δ ξ‖ ^ (-beta) := by
          rw [Real.div_rpow (by positivity) hp0.le, Real.rpow_neg hp0.le, hD]; ring
      _ ≤ _ := by gcongr; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) beta, mul_nonneg hM (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) beta)]

/-! ## The lemma -/

/-- `T_B` on elements with coordinates `(0,g)`. -/
lemma Ker.TB_star (hk : Ker) {δ : ℝ} (h1 : δ < 1 / 2) (g : H1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    TB (toFun δ (0, g)) v = ∫ s in Ioo (0 : ℝ) v, s ^ (-δ) * Dil (mker δ b) g s := by
  have := finite_mk h1 (fun _ => b_nonneg) hk.hb
  rw [TB, op_eq (δ := δ) measurable_b (fun _ => b_nonneg) (measurable_toFun δ _),
    star h1 _ mk_Iio g hv]

/-- **Lemma 6.2.** -/
theorem lemma62 (hk : Ker) (h3 : Sec3) {δ : ℝ} (hδ : Admissible δ) {T : X →L[ℝ] X}
    (hT : RepTB δ T) : ∃ R : X →L[ℝ] X, HasR δ T R := by
  obtain ⟨h0, h1, hne⟩ := hδ
  obtain ⟨C₃, hC₃, hN⟩ := h3.2.2.2 δ ⟨h0, h1, hne⟩
  have f1 := finite_mk h1 (fun _ => b_nonneg) hk.hb
  have f2 := finite_mβ h1
  obtain ⟨C, hC0, hC⟩ := sym_mβ_le h0 h1
  obtain ⟨R₂, hR₂⟩ := exists_solve01 (mker δ b) (mβ δ) mk_Iio (dens_Iio _) ⟨C * C₃, by positivity⟩
    (fun ξ => by
      rw [sym_mk_b]
      refine (hC ξ).trans ?_
      have h4 := (hN (pt δ ξ) (pt_re δ ξ)).1
      change _ ≤ C * C₃ * _
      calc _ = C * C₃ * (C₃⁻¹ * ‖pt δ ξ‖ ^ (-beta)) := by field_simp
        _ ≤ _ := by gcongr)
    (fun ξ => by rw [sym_mk_b]; exact hne _ (pt_re δ ξ))
  obtain ⟨G, hG⟩ := exists_G h0 h1
  refine ⟨(ContinuousLinearMap.inr ℝ ℝ H1).comp (R₂.comp G), fun x v hv => ?_⟩
  change toFun δ (T (0, R₂ (G x))) v = _
  rw [hT _ hv, hk.TB_star h1 _ hv, RL_eq (δ := δ) hv fun t ht => toFun_G h1 (hG x) ht,
    star h1 (mβ δ) (dens_Iio _) _ hv]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (hR₂ (G x))] with s hs hsv
  rw [hs ⟨hsv.1, hsv.2.trans_le hv.2⟩]

end AIM397.S56
