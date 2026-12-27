import S9.Decay

/-! # Section 9, step 2: the limits as `λ → +∞`

Written with `λ = σ^α`, `σ → ∞`.  `λ ∫ |e|` stays bounded, `λ e` tends to a unit mass at `0`,
`w → 0` uniformly on `[0,1]`, and `λ (Δ_p(λ) - Δ_0(λ)) → 0` (weaker than (9.8), and enough). -/

open MeasureTheory Set Filter Topology

namespace AIM397.S9

open AIM397.NonrealZero AIM397.Kernels

lemma one_lt_alpha : 1 < alpha := by norm_num [alpha]

/-- `λ = σ^α`. -/
noncomputable def pw (σ : ℝ) : ℂ := ((σ ^ alpha : ℝ) : ℂ)

lemma e_cont (lam : ℂ) : Continuous (eK alpha lam) := eK_continuous one_lt_alpha lam

lemma e_integrable : IntegrableOn (eK alpha 1) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := e_decay
  exact (integrable_inv_one_add_sq.const_mul C).integrableOn.mono'
    (e_cont 1).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t (le_of_lt ht))

/-- `∫_0^∞ |e|` for `λ = 1`. -/
noncomputable def L1 : ℝ := ∫ t in Ioi (0 : ℝ), ‖eK alpha 1 t‖

lemma L1_nonneg : 0 ≤ L1 := integral_nonneg fun _ => norm_nonneg _

lemma e_scale {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    pw σ * eK alpha (pw σ) t = (σ : ℂ) * eK alpha 1 (σ * t) := by
  rw [eK, eK, pw]
  have e1 : -((σ ^ alpha : ℝ) : ℂ) * ((t ^ alpha : ℝ) : ℂ) =
      -1 * (((σ * t) ^ alpha : ℝ) : ℂ) := by
    rw [Real.mul_rpow hσ.le ht]; push_cast; ring
  have e2 : σ ^ alpha * t ^ (alpha - 1) = σ * (σ * t) ^ (alpha - 1) := by
    rw [Real.mul_rpow hσ.le ht, Real.rpow_sub_one hσ.ne']; field_simp
  rw [e1, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, e2, Complex.ofReal_mul]

lemma pw_norm {σ : ℝ} (hσ : 0 < σ) : ‖pw σ‖ = σ ^ alpha := by
  rw [pw, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma e_L1 {σ : ℝ} (hσ : 0 < σ) :
    σ ^ alpha * ∫ t in Ioo (0 : ℝ) 1, ‖eK alpha (pw σ) t‖ ≤ L1 := by
  rw [← integral_const_mul]
  have e : ∀ t ∈ Ioo (0 : ℝ) 1, σ ^ alpha * ‖eK alpha (pw σ) t‖ = σ * ‖eK alpha 1 (σ * t)‖ := by
    intro t ht
    have h := congrArg norm (e_scale hσ ht.1.le)
    rwa [norm_mul, norm_mul, pw_norm hσ, Complex.norm_real, Real.norm_of_nonneg hσ.le] at h
  rw [setIntegral_congr_fun measurableSet_Ioo e, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_left (f := fun t => ‖eK alpha 1 t‖), mul_zero, mul_one,
    intervalIntegral.integral_of_le hσ.le]
  exact setIntegral_mono_set e_integrable.norm (Eventually.of_forall fun _ => norm_nonneg _)
    Ioc_subset_Ioi_self.eventuallyLE

/-- `λ e(t) dt` tends to `(∫ e) δ_0` against continuous functions on `[0,1]`. -/
lemma e_delta_aux {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun σ : ℝ => pw σ * ∫ t in Ioo (0 : ℝ) 1, g t * eK alpha (pw σ) t) atTop
      (𝓝 (g 0 * ∫ t in Ioi (0 : ℝ), eK alpha 1 t)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have e : ∀ᶠ σ : ℝ in atTop, ∫ s in Ioi (0 : ℝ),
      (Ioo 0 σ).indicator (fun s => g (s / σ) * eK alpha 1 s) s =
      pw σ * ∫ t in Ioo (0 : ℝ) 1, g t * eK alpha (pw σ) t := by
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    have e : ∀ t ∈ Ioo (0 : ℝ) 1, pw σ * (g t * eK alpha (pw σ) t) =
        (σ : ℂ) * (g (σ * t / σ) * eK alpha 1 (σ * t)) := by
      intro t ht
      rw [mul_left_comm, e_scale hσ ht.1.le, mul_div_cancel_left₀ _ hσ.ne']; ring
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo e,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s => g (s / σ) * eK alpha 1 s) σ
    rw [Complex.real_smul, mul_zero, mul_one] at h
    rw [h, intervalIntegral.integral_of_le hσ.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]
  refine Tendsto.congr' e ?_
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => M * ‖eK alpha 1 s‖) ?_ ?_
    (e_integrable.norm.const_mul M) ?_
  · filter_upwards [eventually_gt_atTop 0] with σ hσ
    have h1 : ContinuousOn (fun s => g (s / σ) * eK alpha 1 s) (Ioo 0 σ) := by
      refine (hg.comp (by fun_prop) fun s hs => ?_).mul (e_cont 1).continuousOn
      exact ⟨div_nonneg hs.1.le hσ.le, (div_le_one hσ).2 hs.2.le⟩
    have h2 := (h1.aestronglyMeasurable measurableSet_Ioo (μ := volume))
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 h2).mono_measure
      Measure.restrict_le_self
  · filter_upwards [eventually_gt_atTop 0] with σ hσ
    refine Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ Ioo 0 σ
    · rw [indicator_of_mem hs, norm_mul]
      gcongr
      exact hM _ ⟨div_nonneg hs.1.le hσ.le, (div_le_one hσ).2 hs.2.le⟩
    · rw [indicator_of_notMem hs, norm_zero]; positivity
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    have hs : (0 : ℝ) < s := hs
    have h1 : Tendsto (fun σ : ℝ => s / σ) atTop (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [eventually_ge_atTop s] with σ hσ
      have : 0 < σ := hs.trans_le hσ
      exact ⟨by positivity, (div_le_one this).2 hσ⟩
    refine (((hg 0 (by simp)).tendsto.comp h1).mul_const (eK alpha 1 s)).congr' ?_
    filter_upwards [eventually_gt_atTop s] with σ hσ
    have hm : s ∈ Ioo 0 σ := ⟨hs, hσ⟩
    rw [indicator_of_mem hm]; rfl

lemma e_at_one : Tendsto (fun σ : ℝ => eK alpha (pw σ) 1) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := e_decay
  have h0 : Tendsto (fun σ : ℝ => C * σ ^ (-(4 / 5) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).const_mul C
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have h1 := congrArg norm (e_scale hσ zero_le_one)
  rw [norm_mul, norm_mul, pw_norm hσ, Complex.norm_real, Real.norm_of_nonneg hσ.le, mul_one] at h1
  have h2 : ‖eK alpha 1 σ‖ ≤ C := (h σ hσ.le).trans
    (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg σ])))
  have h3 : σ ^ alpha = σ * σ ^ (4 / 5 : ℝ) := by
    nth_rw 2 [← Real.rpow_one σ]
    rw [← Real.rpow_add hσ, alpha]; norm_num
  have h4 : 0 < σ ^ (4 / 5 : ℝ) := by positivity
  rw [h3, mul_assoc] at h1
  have h5 := mul_left_cancel₀ hσ.ne' h1
  rw [Real.rpow_neg hσ.le, ← div_eq_mul_inv, le_div_iff₀ h4]
  linarith

/-- `∫_0^∞ e = 1` for `λ = 1`. -/
lemma e_total : ∫ t in Ioi (0 : ℝ), eK alpha 1 t = 1 := by
  have hk := kK_continuous one_lt_alpha
  have h := e_delta_aux (g := fun t => kK alpha (1 - t)) (hk.comp (by fun_prop)).continuousOn
  have hr : ∀ σ : ℝ, eK alpha (pw σ) 1 =
      kK alpha 1 - pw σ * ∫ t in Ioo (0 : ℝ) 1, kK alpha (1 - t) * eK alpha (pw σ) t := fun σ =>
    eK_resolvent one_lt_alpha (pw σ) zero_le_one
  have h2 := (tendsto_const_nhds (x := kK alpha 1)).sub h
  have h3 := tendsto_nhds_unique (h2.congr fun σ => (hr σ).symm) e_at_one
  rw [sub_zero] at h3
  have hk1 : kK alpha 1 ≠ 0 := by
    rw [kK, Real.one_rpow]
    have := Real.Gamma_pos_of_pos (by norm_num [alpha] : 0 < alpha)
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have h4 : kK alpha 1 * (1 - ∫ t in Ioi (0 : ℝ), eK alpha 1 t) = 0 := by rw [← h3]; ring
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hk1)).symm

lemma e_delta {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun σ : ℝ => pw σ * ∫ t in Ioo (0 : ℝ) 1, g t * eK alpha (pw σ) t) atTop
      (𝓝 (g 0)) := by
  simpa [e_total] using e_delta_aux hg

/-! ### `w` -/

lemma w_one_eq (σ : ℝ) : wK alpha (pw σ) 1 =
    1 - pw σ * ∫ t in Ioo (0 : ℝ) 1, (1 - (t : ℂ)) * eK alpha (pw σ) t := by
  rw [wK_eq_sub one_lt_alpha (pw σ) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1), cv_comm _ _ le_rfl, cv]
  push_cast; rfl

lemma w_one : Tendsto (fun σ : ℝ => wK alpha (pw σ) 1) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℂ))).sub
    (e_delta (g := fun t => 1 - (t : ℂ)) (by fun_prop))
  simp only [Complex.ofReal_zero, sub_zero, sub_self] at h
  exact h.congr fun σ => (w_one_eq σ).symm

lemma e_norm_int (lam : ℂ) : IntegrableOn (fun t => ‖eK alpha lam t‖) (Ioo 0 1) :=
  ((e_cont lam).norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma w_one_bound {σ : ℝ} (hσ : 0 < σ) : ‖wK alpha (pw σ) 1‖ ≤ 1 + L1 := by
  rw [w_one_eq]
  refine (norm_sub_le _ _).trans (add_le_add (by simp) ?_)
  rw [norm_mul, pw_norm hσ]
  refine le_trans ?_ (e_L1 hσ)
  gcongr
  refine norm_integral_le_of_norm_le (e_norm_int _) ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ht.1, ht.2]

lemma w_scale {σ y : ℝ} (hσ : 0 ≤ σ) (hy : 0 ≤ y) :
    wK alpha (pw σ) y = (y : ℂ) * wK alpha (pw (σ * y)) 1 := by
  rw [wK, wK, pw, pw, Real.mul_rpow hσ hy]
  simp only [Real.one_rpow, Complex.ofReal_one, mul_one, one_mul]
  push_cast; congr 2; ring

lemma w_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) 1, ‖wK alpha (pw σ) y‖ ≤ ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 w_one).eventually (gt_mem_nhds hε))
  have hL := L1_nonneg
  filter_upwards [eventually_ge_atTop ((|T| + 1) * (1 + L1) / ε), eventually_gt_atTop 0]
    with σ h1 h2 y hy
  rw [w_scale h2.le hy.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
  rcases hy.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact hε.le
  rcases le_total T (σ * y) with h | h
  · calc _ ≤ 1 * ε := by gcongr; exact hy.2; exact (hT _ h).le
      _ = ε := one_mul _
  · have hb := w_one_bound (mul_pos h2 h0)
    rw [div_le_iff₀ hε] at h1
    refine le_of_mul_le_mul_left (a := σ) ?_ h2
    calc σ * (y * ‖wK alpha (pw (σ * y)) 1‖) = σ * y * ‖wK alpha (pw (σ * y)) 1‖ := by ring
      _ ≤ (|T| + 1) * (1 + L1) := by gcongr; linarith [le_abs_self T]
      _ ≤ σ * ε := h1

/-! ### The solution -/

lemma cv_norm_le (lam : ℂ) {h : ℝ → ℂ} {B x : ℝ} (hB : 0 ≤ B) (hx : x ∈ Icc (0 : ℝ) 1)
    (hh : ∀ t ∈ Ioo (0 : ℝ) x, ‖h t‖ ≤ B) :
    ‖cv (eK alpha lam) h x‖ ≤ B * ∫ t in Ioo (0 : ℝ) 1, ‖eK alpha lam t‖ := by
  have hc := (e_cont lam).norm
  have h1 : ‖cv (eK alpha lam) h x‖ ≤ ∫ t in Ioo (0 : ℝ) x, B * ‖eK alpha lam (x - t)‖ := by
    refine norm_integral_le_of_norm_le ?_ ?_
    · exact ((continuous_const.mul (hc.comp (continuous_const.sub continuous_id)) : Continuous fun t => B * ‖eK alpha lam (x - t)‖).continuousOn
        |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      rw [norm_mul, mul_comm]
      gcongr
      exact hh t ht
  refine h1.trans ?_
  rw [integral_const_mul]
  gcongr
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_comp_sub_left (fun t => ‖eK alpha lam t‖), sub_self, sub_zero,
    intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_set (e_norm_int lam) (Eventually.of_forall fun _ => norm_nonneg _)
    (Ioo_subset_Ioo_right hx.2).eventuallyLE

lemma potential_of_cont {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1)) : IsPotential p := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  exact ⟨(hp.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo, M,
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hM t (Ioo_subset_Icc_self ht)⟩

/-- `λ (Δ_p(λ) - w(1)) → 0` as `λ → +∞`. -/
theorem char_limit {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1)) {D : ℂ → ℂ}
    (hD : IsCharFun (9 / 5) p D) :
    Tendsto (fun σ : ℝ => pw σ * (D (pw σ) - wK alpha (pw σ) 1)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hL := L1_nonneg
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun σ => ha.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  set η := ε / (2 * (M * L1) + 1) / 2 with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [w_uniform hη0, eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by norm_num [alpha] : 0 < alpha)).eventually_ge_atTop (2 * (M * L1))]
    with σ hw hσ hbig
  obtain ⟨u, hu, hu1⟩ := hD (pw σ)
  obtain ⟨huc, hsol⟩ := (lemma_1_1_equiv one_lt_alpha (pw σ) (potential_of_cont hp) u).1 hu
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ huc.norm
  set S := ‖u x₀‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  have hpu : ∀ t ∈ Icc (0 : ℝ) 1, ‖(p t : ℂ) * u t‖ ≤ M * S := fun t ht => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hM t ht) (hmax ht) (norm_nonneg _) hM0
  have hcv : ∀ x ∈ Icc (0 : ℝ) 1, σ ^ alpha * ‖cv (eK alpha (pw σ)) (fun t => (p t : ℂ) * u t) x‖ ≤
      M * S * L1 := fun x hx => by
    have h := cv_norm_le (pw σ) (h := fun t => (p t : ℂ) * u t) (by positivity : 0 ≤ M * S) hx
      fun t ht => hpu t ⟨ht.1.le, ht.2.le.trans hx.2⟩
    calc _ ≤ σ ^ alpha * (M * S * ∫ t in Ioo (0 : ℝ) 1, ‖eK alpha (pw σ) t‖) := by gcongr
      _ = M * S * (σ ^ alpha * ∫ t in Ioo (0 : ℝ) 1, ‖eK alpha (pw σ) t‖) := by ring
      _ ≤ _ := by gcongr; exact e_L1 hσ
  have hσa : 0 < σ ^ alpha := by positivity
  have hS2 : S ≤ 2 * η := by
    have h1 : S ≤ η + ‖cv (eK alpha (pw σ)) (fun t => (p t : ℂ) * u t) x₀‖ := by
      rw [hS, hsol x₀ hx₀]
      exact (norm_add_le _ _).trans (by gcongr; exact hw x₀ hx₀)
    have h2 := hcv x₀ hx₀
    have h3 : ‖cv (eK alpha (pw σ)) (fun t => (p t : ℂ) * u t) x₀‖ ≤ S / 2 := by
      refine le_of_mul_le_mul_left (a := σ ^ alpha) (h2.trans ?_) hσa
      nlinarith
    linarith
  rw [← hu1, hsol 1 (by simp), add_sub_cancel_left, norm_mul, pw_norm hσ]
  refine (hcv 1 (by simp)).trans_lt ?_
  calc M * S * L1 ≤ M * (2 * η) * L1 := by gcongr
    _ = ε * (M * L1 / (2 * (M * L1) + 1)) := by rw [hη]; field_simp
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one (by positivity)]
        nlinarith [mul_nonneg hM0 hL]
    _ = ε := mul_one _

end AIM397.S9
