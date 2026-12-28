import NonrealZero.Symbol

/-! Elementary bounds for the denominator `d`, integrability of `b`, and analyticity of `N_B`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

lemma G_eq : G = (1 + √5) / 2 := by
  rw [G, Real.cos_pi_div_five]; ring

lemma sqrt5_bounds : (2.23606 : ℝ) < √5 ∧ √5 < 2.23607 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

lemma G_bounds : (1.618 : ℝ) < G ∧ G < 1.6181 := by
  rw [G_eq]
  constructor <;> linarith [sqrt5_bounds.1, sqrt5_bounds.2]

lemma G_sq : G ^ 2 = G + 1 := by
  rw [G_eq]
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [h, (by ring : ((1 + √5) / 2) ^ 2 = (1 + 2 * √5 + √5 ^ 2) / 4)]

lemma d_eq {r : ℝ} (hr : 0 ≤ r) :
    d r = (r ^ (9 / 5 : ℝ)) ^ 2 - G * r ^ (9 / 5 : ℝ) + 1 := by
  rw [d, alpha, ← Real.rpow_natCast (r ^ (9 / 5 : ℝ)) 2, ← Real.rpow_mul hr]
  norm_num

/-- `d ≥ 1/3` on `[0,∞)`. -/
lemma d_ge_one {r : ℝ} (hr : 0 ≤ r) : 1 / 3 ≤ d r := by
  rw [d_eq hr]
  nlinarith [sq_nonneg (r ^ (9 / 5 : ℝ) - G / 2), G_sq, G_bounds.2]

/-- `d ≥ r^{18/5}/3` on `[0,∞)`. -/
lemma d_ge_pow {r : ℝ} (hr : 0 ≤ r) : r ^ (18 / 5 : ℝ) / 3 ≤ d r := by
  have h : r ^ (18 / 5 : ℝ) = (r ^ (9 / 5 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
  rw [d_eq hr, h]
  set w := r ^ (9 / 5 : ℝ)
  have h2 : 0 ≤ (1 - G / 2 * w) ^ 2 := sq_nonneg _
  have h3 : (1 - G / 2 * w) ^ 2 = 1 - G * w + (G + 1) / 4 * w ^ 2 := by rw [← G_sq]; ring
  nlinarith [G_bounds.2, sq_nonneg w]

lemma d_pos {r : ℝ} (hr : 0 ≤ r) : 0 < d r := by linarith [d_ge_one hr]

lemma b_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ b r :=
  div_nonneg (Real.rpow_nonneg hr _) (d_pos hr).le

lemma b_le_small {r : ℝ} (hr : 0 ≤ r) : b r ≤ 3 * r ^ (-(1 / 5) : ℝ) := by
  rw [b, div_le_iff₀ (d_pos hr), alpha, show (9 / 5 - 2 : ℝ) = -(1 / 5) by norm_num]
  nlinarith [d_ge_one hr, Real.rpow_nonneg hr (-(1 / 5) : ℝ)]

lemma b_le_large {r : ℝ} (hr : 0 < r) : b r ≤ 3 * r ^ (-(19 / 5) : ℝ) := by
  rw [b, div_le_iff₀ (d_pos hr.le), alpha,
    show (9 / 5 - 2 : ℝ) = -(19 / 5) + 18 / 5 by norm_num, Real.rpow_add hr]
  nlinarith [mul_le_mul_of_nonneg_left (d_ge_pow hr.le) (Real.rpow_nonneg hr.le (-(19 / 5) : ℝ))]

lemma d_continuousOn : ContinuousOn d (Ioi 0) := by
  intro r hr
  have hr : r ≠ 0 := ne_of_gt hr
  unfold d
  exact (((Real.continuousAt_rpow_const _ _ (Or.inl hr)).sub
    (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hr)))).add
    continuousAt_const).continuousWithinAt

lemma b_continuousOn : ContinuousOn b (Ioi 0) := by
  refine ContinuousOn.div (fun r hr => ?_) d_continuousOn (fun r hr => (d_pos (le_of_lt hr)).ne')
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).continuousWithinAt

/-- `b` is integrable on `(0,∞)`. -/
lemma b_integrable : IntegrableOn b (Ioi 0) := by
  have hm : ∀ s ⊆ Ioi (0 : ℝ), MeasurableSet s → AEStronglyMeasurable b (volume.restrict s) :=
    fun s hs h => (b_continuousOn.mono hs).aestronglyMeasurable h
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · have h : IntegrableOn (fun r : ℝ => 3 * r ^ (-(1 / 5) : ℝ)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := (-(1 / 5) : ℝ))
        (by norm_num)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this).const_mul 3
    refine Integrable.mono' h (hm _ (fun x hx => hx.1) measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    rw [Real.norm_of_nonneg (b_nonneg hr.1.le)]
    exact b_le_small hr.1.le
  · have h : IntegrableOn (fun r : ℝ => 3 * r ^ (-(19 / 5) : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 3
    refine Integrable.mono' h
      (hm _ (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hr : 0 < r := lt_trans one_pos hr
    rw [Real.norm_of_nonneg (b_nonneg hr.le)]
    exact b_le_large hr

/-- The integral defining `N_B(s)` converges absolutely for `Re s ≥ 0`. -/
theorem N_B_integrable {s : ℂ} (hs : 0 ≤ s.re) :
    IntegrableOn (fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-s)) (Ioi 0) := by
  have h0 : ∀ r, 0 < r → 0 ≤ b r := fun r hr => b_nonneg hr.le
  refine Integrable.mono' b_integrable (density_meas b_continuousOn s) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) => ?_
  rw [density_norm h0 hr]
  exact mul_le_of_le_one_right (b_nonneg hr.le)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))

/-- `N_B` is complex differentiable at every `s` with `Re s > 0`. -/
theorem N_B_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ N_B s :=
  density_differentiableAt b_continuousOn (fun _ hr => b_nonneg hr.le)
    (by simpa using b_integrable) hs

end AIM397.NonrealZero
