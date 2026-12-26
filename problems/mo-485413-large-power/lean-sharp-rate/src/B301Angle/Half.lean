/- For E4: events that asymptotically say "`cos sθ < 0`" have, in the limit, half the mass. -/
import B301Angle.Weyl

open MeasureTheory Set Filter Topology

namespace B301Angle

/-- A continuous stand-in for "`a < 0`". -/
noncomputable def ramp (a : ℝ) : ℝ := max 0 (min 1 (1 / 2 - a / 2))

/-- At least 1 where `ramp` is not exact, and small away from 0. -/
noncomputable def bump (a : ℝ) : ℝ := 2 / (1 + a ^ 2)

lemma continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

lemma continuous_bump : Continuous bump := by
  unfold bump
  exact continuous_const.div (by fun_prop) fun a => by positivity

lemma ramp_add (a : ℝ) : ramp a + ramp (-a) = 1 := by
  simp only [ramp, max_def, min_def]
  split_ifs <;> linarith

lemma ramp_nonneg (a : ℝ) : 0 ≤ ramp a := le_max_left _ _

lemma ramp_le_one (a : ℝ) : ramp a ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_of_le {a : ℝ} (h : a ≤ -1) : ramp a = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma ramp_of_ge {a : ℝ} (h : 1 ≤ a) : ramp a = 0 := by
  rw [ramp]
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma bump_nonneg (a : ℝ) : 0 ≤ bump a := by
  unfold bump
  positivity

lemma bump_le (a : ℝ) : bump a ≤ 2 := by
  rw [bump, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg a]

lemma one_le_bump {a : ℝ} (h1 : -1 < a) (h2 : a < 1) : 1 ≤ bump a := by
  rw [bump, le_div_iff₀ (by positivity)]
  nlinarith

/-- By symmetry, the ramp has mean one half. -/
lemma meanCos_ramp (K : ℝ) : meanCos (fun c => ramp (K * c)) = 1 / 2 := by
  have hc : Continuous fun x : ℝ => ramp (K * Real.cos x) :=
    continuous_ramp.comp (continuous_const.mul Real.continuous_cos)
  have hc' : Continuous fun x : ℝ => ramp (-(K * Real.cos x)) :=
    continuous_ramp.comp (continuous_const.mul Real.continuous_cos).neg
  have hper : Function.Periodic (fun x : ℝ => ramp (K * Real.cos x)) (2 * Real.pi) := fun x => by
    simp only [Real.cos_add_two_pi]
  have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi), ramp (-(K * Real.cos x)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ramp (K * Real.cos x) := by
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi)
      (fun x : ℝ => ramp (K * Real.cos x)) Real.pi
    simp only [Real.cos_add_pi, mul_neg] at h2
    rw [h2, zero_add, add_comm (2 * Real.pi) Real.pi, hper.intervalIntegral_add_eq Real.pi 0,
      zero_add]
  have h3 : (∫ x in (0 : ℝ)..(2 * Real.pi), ramp (K * Real.cos x)) +
      ∫ x in (0 : ℝ)..(2 * Real.pi), ramp (-(K * Real.cos x)) = 2 * Real.pi := by
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
    simp only [ramp_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [h1] at h3
  have h4 : ∫ x in (0 : ℝ)..(2 * Real.pi), ramp (K * Real.cos x) = Real.pi := by linarith
  have hpi := Real.pi_ne_zero
  rw [meanCos, h4]
  field_simp

/-- The band `|cos x| < 1/K` has small mean when `K` is large. -/
lemma meanCos_bump : Tendsto (fun k : ℕ => meanCos fun c => bump ((k : ℝ) * c)) atTop (𝓝 0) := by
  have hnull : ∀ᵐ x : ℝ, Real.cos x ≠ 0 := by
    have hs : {x : ℝ | ¬ Real.cos x ≠ 0} ⊆ range fun k : ℤ => (2 * (k : ℝ) + 1) * Real.pi / 2 := by
      intro x hx
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 (not_not.1 hx)
      exact ⟨k, hk.symm⟩
    exact ae_iff.2 (((countable_range _).mono hs).measure_zero _)
  have h1 : Tendsto (fun k : ℕ => ∫ x in (0 : ℝ)..(2 * Real.pi), bump ((k : ℝ) * Real.cos x))
      atTop (𝓝 (∫ _x in (0 : ℝ)..(2 * Real.pi), (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k =>
        Eventually.of_forall fun x _ => ?_) intervalIntegrable_const ?_
    · exact (continuous_bump.comp
        (continuous_const.mul Real.continuous_cos)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (bump_nonneg _)]
      exact bump_le _
    · filter_upwards [hnull] with x hx _
      have h2 : 0 < Real.cos x ^ 2 := by positivity
      have h3 : Tendsto (fun k : ℕ => (k : ℝ) * Real.cos x ^ 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const h2
      change Tendsto (fun k : ℕ => 2 / (1 + ((k : ℝ) * Real.cos x) ^ 2)) atTop (𝓝 0)
      refine Tendsto.const_div_atTop (tendsto_atTop_mono (fun k => ?_) h3) 2
      have h4 : (k : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      have h5 : Real.cos x ^ 2 ≤ 1 := Real.cos_sq_le_one x
      rw [mul_pow]
      nlinarith [mul_nonneg (sub_nonneg.2 h4) h2.le]
  rw [intervalIntegral.integral_zero] at h1
  have h2 := h1.const_mul (2 * Real.pi)⁻¹
  rw [mul_zero] at h2
  exact h2

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {θ : Ω → ℝ}

/-- **Half the mass.** Suppose `∫ e^{isθ} dν → 0`, and that almost surely, for each `ε > 0` and all
large `s`, `v ∈ F s` when `cos sθ ≤ -ε` and `v ∉ F s` when `cos sθ ≥ ε`. Then `ν (F s) → ν(Ω)/2`. -/
theorem half_of_sign (hθ : Measurable θ)
    (h : Tendsto (fun s : ℕ => ∫ v, Complex.exp (((s : ℝ) * θ v : ℝ) * Complex.I) ∂ν) atTop (𝓝 0))
    {F : ℕ → Set Ω} (hF : ∀ s, MeasurableSet (F s))
    (hs : ∀ᵐ v ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
      (Real.cos ((s : ℝ) * θ v) ≤ -ε → v ∈ F s) ∧ (ε ≤ Real.cos ((s : ℝ) * θ v) → v ∉ F s)) :
    Tendsto (fun s => ν.real (F s)) atTop (𝓝 (ν.real univ / 2)) := by
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have hb := meanCos_bump.const_mul (ν.real univ)
  rw [mul_zero] at hb
  obtain ⟨k, hk, hk0⟩ := ((hb.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).and
    (eventually_gt_atTop 0)).exists
  have hk0' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  let a : ℕ → Ω → ℝ := fun s v => (k : ℝ) * Real.cos ((s : ℝ) * θ v)
  have ham : ∀ s, Measurable (a s) := fun s =>
    (Real.measurable_cos.comp (hθ.const_mul (s : ℝ))).const_mul (k : ℝ)
  let ind : ℕ → Ω → ℝ := fun s => (F s).indicator 1
  have hindm : ∀ s, Measurable (ind s) := fun s => measurable_one.indicator (hF s)
  have hind : ∀ s v, 0 ≤ ind s v ∧ ind s v ≤ 1 := fun s v => by
    by_cases hv : v ∈ F s
    · simp [ind, hv]
    · simp [ind, hv]
  let e : ℕ → Ω → ℝ := fun s v => max 0 (|ind s v - ramp (a s v)| - bump (a s v))
  have hrm : ∀ s, Measurable fun v => ramp (a s v) := fun s =>
    continuous_ramp.measurable.comp (ham s)
  have hbm : ∀ s, Measurable fun v => bump (a s v) := fun s =>
    continuous_bump.measurable.comp (ham s)
  have hdm : ∀ s, Measurable fun v => |ind s v - ramp (a s v)| := fun s =>
    continuous_abs.measurable.comp ((hindm s).sub (hrm s))
  have hem : ∀ s, Measurable (e s) := fun s =>
    measurable_const.max ((hdm s).sub (hbm s))
  have hd1 : ∀ s v, |ind s v - ramp (a s v)| ≤ 1 := fun s v => by
    rw [abs_le]
    constructor <;> linarith [(hind s v).1, (hind s v).2, ramp_nonneg (a s v), ramp_le_one (a s v)]
  have he0 : ∀ s v, 0 ≤ e s v := fun s v => le_max_left _ _
  have he1 : ∀ s v, e s v ≤ 1 := fun s v =>
    max_le zero_le_one (by linarith [hd1 s v, bump_nonneg (a s v)])
  -- the error term tends to 0 pointwise, hence in mean
  have helim : Tendsto (fun s => ∫ v, e s v ∂ν) atTop (𝓝 (∫ _v, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun s => (hem s).aestronglyMeasurable) (integrable_const _)
      (fun s => Eventually.of_forall fun v => ?_) ?_
    · rw [Real.norm_of_nonneg (he0 s v)]
      exact he1 s v
    · filter_upwards [hs] with v hv
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hv (1 / k) (by positivity)] with s hsv
      symm
      refine max_eq_left (sub_nonpos.2 ?_)
      rcases le_or_gt (a s v) (-1) with h1 | h1
      · have h2 : v ∈ F s := hsv.1 (by
          rw [← neg_div, le_div_iff₀ hk0', mul_comm]
          exact h1)
        have h3 : ind s v = 1 := by simp [ind, h2]
        rw [h3, ramp_of_le h1, sub_self, abs_zero]
        exact bump_nonneg _
      · rcases le_or_gt 1 (a s v) with h4 | h4
        · have h2 : v ∉ F s := hsv.2 (by
            rw [div_le_iff₀ hk0', mul_comm]
            exact h4)
          have h3 : ind s v = 0 := by simp [ind, h2]
          rw [h3, ramp_of_ge h4, sub_self, abs_zero]
          exact bump_nonneg _
        · exact (hd1 s v).trans (one_le_bump h1 h4)
  rw [integral_zero] at helim
  have hr := weyl_cos hθ h (g := fun c => ramp ((k : ℝ) * c))
    (continuous_ramp.comp (continuous_const.mul continuous_id))
  rw [meanCos_ramp] at hr
  have hbu := weyl_cos hθ h (g := fun c => bump ((k : ℝ) * c))
    (continuous_bump.comp (continuous_const.mul continuous_id))
  have hev := ((Metric.tendsto_nhds.1 hr (δ / 4) (by positivity)).and
    ((hbu.eventually (gt_mem_nhds hk)).and
      (helim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4)))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun s hsN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN s hsN.le
  have bdd : ∀ {u : Ω → ℝ} (_ : Measurable u) (C : ℝ), (∀ v, |u v| ≤ C) → Integrable u ν :=
    fun hu C hC => Integrable.of_bound hu.aestronglyMeasurable C (Eventually.of_forall hC)
  have i1 : Integrable (ind s) ν := bdd (hindm s) 1 fun v => by
    rw [abs_of_nonneg (hind s v).1]; exact (hind s v).2
  have i2 : Integrable (fun v => ramp (a s v)) ν := bdd (hrm s) 1 fun v => by
    rw [abs_of_nonneg (ramp_nonneg _)]; exact ramp_le_one _
  have i3 : Integrable (fun v => bump (a s v)) ν := bdd (hbm s) 2 fun v => by
    rw [abs_of_nonneg (bump_nonneg _)]; exact bump_le _
  have i4 : Integrable (e s) ν := bdd (hem s) 1 fun v => by
    rw [abs_of_nonneg (he0 s v)]; exact he1 s v
  have h5 : |(∫ v, ind s v ∂ν) - ∫ v, ramp (a s v) ∂ν| ≤
      (∫ v, bump (a s v) ∂ν) + ∫ v, e s v ∂ν := by
    rw [← integral_sub i1 i2, ← integral_add i3 i4]
    refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs (i3.add i4) ?_)
    intro v
    have := le_max_right (0 : ℝ) (|ind s v - ramp (a s v)| - bump (a s v))
    change |ind s v - ramp (a s v)| ≤ bump (a s v) + e s v
    change _ ≤ e s v at this
    linarith
  have h6 : ∫ v, ind s v ∂ν = ν.real (F s) := integral_indicator_one (hF s)
  rw [h6] at h5
  rw [Real.dist_eq] at h1 ⊢
  change |(∫ v, ramp (a s v) ∂ν) - ν.real univ * (1 / 2)| < δ / 4 at h1
  change (∫ v, bump (a s v) ∂ν) < δ / 4 at h2
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h5
  constructor <;> linarith [h1.1, h1.2, h5.1, h5.2]

end B301Angle

#print axioms B301Angle.half_of_sign
