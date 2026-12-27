import AIM397.Assembly

/-!
# Point evaluations on `X` as bounded functionals, and their continuity in the point
-/

open MeasureTheory Set Filter Topology

namespace AIM397.S78

open AIM397.Assembly

local notation "μ₀" => (volume.restrict (Ioo (0 : ℝ) 1) : Measure ℝ)

variable {δ : ℝ}

/-- `1_{(0,t)}(s) s^{-δ}` as an element of `L²(0,1)`. -/
noncomputable def omega (h : δ < 1 / 2) (t : ℝ) : Lp ℝ 2 μ₀ :=
  ((memLp_weight h).indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := t))).toLp _

/-- `x ↦ toFun δ x t` as a bounded functional. -/
noncomputable def ev (h : δ < 1 / 2) (t : ℝ) : X →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _ + (innerSL ℝ (omega h t)).comp (ContinuousLinearMap.snd ℝ ℝ _)

lemma ev_apply (h : δ < 1 / 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : X) :
    ev h t x = toFun δ x t := by
  change x.1 + inner ℝ (omega h t) x.2 = _
  rw [toFun, MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le ht.1,
    ← integral_Ioc_eq_integral_Ioo.symm]
  congr 1
  have e : ∀ᵐ s ∂μ₀, inner ℝ (omega h t s) (x.2 s) =
      (Ioo (0 : ℝ) t).indicator (fun s => s ^ (-δ) * x.2 s) s := by
    filter_upwards [((memLp_weight h).indicator
      (measurableSet_Ioo (a := (0 : ℝ)) (b := t))).coeFn_toLp] with s hs
    rw [omega, hs]
    by_cases hst : s ∈ Ioo (0 : ℝ) t
    · simp [indicator_of_mem hst, mul_comm]
    · simp [indicator_of_notMem hst]
  rw [integral_congr_ae e, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.2 (Ioo_subset_Ioo_right ht.2)]

lemma norm_omega_sub (h : δ < 1 / 2) {t t' : ℝ} (h0 : 0 ≤ t') (h1 : t' ≤ t) (h2 : t ≤ 1) :
    ‖omega h t - omega h t'‖ ^ 2 = (t ^ (1 - 2 * δ) - t' ^ (1 - 2 * δ)) / (1 - 2 * δ) := by
  have e1 := real_inner_self_eq_norm_sq (omega h t - omega h t')
  rw [← e1, MeasureTheory.L2.inner_def]
  have e : ∀ᵐ s ∂μ₀, inner ℝ ((omega h t - omega h t' : Lp ℝ 2 μ₀) s)
      ((omega h t - omega h t' : Lp ℝ 2 μ₀) s) =
      (Ico t' t).indicator (fun s => s ^ (-(2 * δ))) s := by
    filter_upwards [((memLp_weight h).indicator
      (measurableSet_Ioo (a := (0 : ℝ)) (b := t))).coeFn_toLp, ((memLp_weight h).indicator
      (measurableSet_Ioo (a := (0 : ℝ)) (b := t'))).coeFn_toLp,
      Lp.coeFn_sub (omega h t) (omega h t'), ae_restrict_mem measurableSet_Ioo] with s a1 a2 a3 a4
    have hsq : s ^ (-δ) * s ^ (-δ) = s ^ (-(2 * δ)) := by
      rw [← Real.rpow_add a4.1]; congr 1; ring
    rw [a3, Pi.sub_apply, omega, omega, a1, a2]
    by_cases c1 : s < t'
    · rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨a4.1, c1.trans_le h1⟩),
        indicator_of_mem (show s ∈ Ioo 0 t' from ⟨a4.1, c1⟩),
        indicator_of_notMem (fun hh => absurd hh.1 (not_le.2 c1))]
      simp
    · rw [indicator_of_notMem (show s ∉ Ioo 0 t' from fun hh => c1 hh.2)]
      by_cases c2 : s < t
      · rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨a4.1, c2⟩),
          indicator_of_mem (show s ∈ Ico t' t from ⟨not_lt.1 c1, c2⟩)]
        simp only [sub_zero]
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq, hsq]
      · rw [indicator_of_notMem (show s ∉ Ioo 0 t from fun hh => c2 hh.2),
          indicator_of_notMem (show s ∉ Ico t' t from fun hh => c2 hh.2)]
        simp
  rw [integral_congr_ae e, Measure.restrict_congr_set Ioo_ae_eq_Ico,
    setIntegral_indicator measurableSet_Ico, inter_eq_right.2 (Ico_subset_Ico h0 h2),
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1, integral_rpow
      (Or.inl (by linarith))]
  rw [show -(2 * δ) + 1 = 1 - 2 * δ by ring]

lemma ev_sub (h : δ < 1 / 2) (t t' : ℝ) :
    ev h t - ev h t' =
      (innerSL ℝ (omega h t - omega h t')).comp (ContinuousLinearMap.snd ℝ ℝ _) := by
  ext x <;> simp [ev]

lemma norm_ev_sub_le (h : δ < 1 / 2) (t t' : ℝ) :
    ‖ev h t - ev h t'‖ ≤ ‖omega h t - omega h t'‖ := by
  rw [ev_sub]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖inner ℝ (omega h t - omega h t') x.2‖ ≤ _
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  gcongr
  exact norm_snd_le x

/-- `|p(1-s) - p(1)| ≤ C s^{1/2} ‖p‖`. -/
lemma norm_ev_one_sub (h0 : 0 < δ) (h : δ < 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖ev h (1 - s) - ev h 1‖ ≤ (1 - 2 * δ)⁻¹ ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := by
  have hp : 0 < 1 - 2 * δ := by linarith
  rw [← norm_neg, neg_sub]
  refine (norm_ev_sub_le h _ _).trans ?_
  have h2 := norm_omega_sub h (t := 1) (t' := 1 - s) (by linarith [hs.2]) (by linarith [hs.1]) le_rfl
  have h3 : 1 - s ≤ (1 - s) ^ (1 - 2 * δ) := by
    rcases eq_or_lt_of_le hs.2 with rfl | h5
    · simp [Real.zero_rpow hp.ne']
    · conv_lhs => rw [← Real.rpow_one (1 - s)]
      exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith [hs.1]) (by linarith)
  rw [← Real.mul_rpow (by positivity) hs.1, ← Real.sqrt_eq_rpow]
  refine Real.le_sqrt_of_sq_le ?_
  rw [h2, Real.one_rpow, inv_mul_eq_div]
  gcongr
  linarith

lemma continuousOn_ev (h : δ < 1 / 2) : ContinuousOn (ev h) (Icc 0 1) := by
  have hp : 0 < 1 - 2 * δ := by linarith
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ t' ∈ Icc (0 : ℝ) 1, ‖ev h t' - ev h t‖ ≤
      Real.sqrt (|t' ^ (1 - 2 * δ) - t ^ (1 - 2 * δ)| / (1 - 2 * δ)) := by
    intro t' ht'
    refine (norm_ev_sub_le h _ _).trans (Real.le_sqrt_of_sq_le ?_)
    rcases le_total t t' with hh | hh
    · rw [norm_omega_sub h ht.1 hh ht'.2]
      gcongr; exact le_abs_self _
    · rw [← norm_neg, neg_sub, norm_omega_sub h ht'.1 hh ht.2, abs_sub_comm]
      gcongr; exact le_abs_self _
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall hb) ?_
  have hc : Continuous fun t' : ℝ =>
      Real.sqrt (|t' ^ (1 - 2 * δ) - t ^ (1 - 2 * δ)| / (1 - 2 * δ)) := by
    have : Continuous fun t' : ℝ => t' ^ (1 - 2 * δ) :=
      Real.continuous_rpow_const hp.le
    fun_prop
  have := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc 0 1))
  simpa using this

end AIM397.S78
