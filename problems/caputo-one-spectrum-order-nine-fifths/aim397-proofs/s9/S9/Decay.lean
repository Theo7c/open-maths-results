import Kernels.NegAxis
import Kernels.Series

/-! # Section 9, step 1: decay of `e` on the positive `λ`-axis

`|e(t)| ≤ C/(1+t²)` for `λ = 1`, `t ≥ 0`.  The paper uses Hankel contours (9.1 (c)).  Here Lemma 1.2,
`x^{α-1}E_{α,α}(x^α) = e^x/α - A(x)` for `x > 0`, is continued analytically to `arg x = π/α = 100°`,
where `x^α` is negative; the ray of integration in `A` is turned by `-15°` on the way. -/

open MeasureTheory Set Filter Topology

namespace AIM397.S9

open AIM397.NonrealZero AIM397.Kernels

/-- Parameter integrals of holomorphic functions, with a local integrable bound. -/
lemma holo_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S) {F : ℂ → X → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hm : ∀ z ∈ Metric.closedBall z₀ (2 * R), AEStronglyMeasurable (F z) μ)
    (hd : ∀ x ∈ S, ∀ z ∈ Metric.closedBall z₀ (2 * R), DifferentiableAt ℂ (fun z => F z x) z)
    {g : X → ℝ} (hg : Integrable g μ)
    (hb : ∀ z ∈ Metric.closedBall z₀ (2 * R), ∀ x ∈ S, ‖F z x‖ ≤ g x) :
    DifferentiableAt ℂ (fun z => ∫ x, F z x ∂μ) z₀ := by
  have hz0 : z₀ ∈ Metric.closedBall z₀ (2 * R) := Metric.mem_closedBall_self (by positivity)
  have hlim : AEStronglyMeasurable (fun x => deriv (fun z => F z x) z₀) μ := by
    have hs : Tendsto (fun n : ℕ => ((R * ((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (R * 0)).comp
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R)
        rwa [mul_zero, Complex.ofReal_zero] at this
      · have : (0 : ℝ) < R * (1 / ((n : ℝ) + 1)) := by positivity
        exact Complex.ofReal_ne_zero.2 this.ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) x => ((R * ((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ)⁻¹ •
        (F (z₀ + ((R * ((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ)) x - F z₀ x))
      (fun n => ?_) ?_
    · refine (((hm _ ?_).sub (hm z₀ hz0)).const_smul
        ((R * ((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ)⁻¹).congr (Eventually.of_forall fun _ => rfl)
      have h0 : (0 : ℝ) < R * (1 / ((n : ℝ) + 1)) := by positivity
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg h0.le]
      nlinarith
    · refine hS.mono fun x hx => ?_
      exact ((hd x hx z₀ hz0).hasDerivAt.tendsto_slope_zero).comp hs
  have hball : ∀ z ∈ Metric.ball z₀ R, Metric.closedBall z R ⊆ Metric.closedBall z₀ (2 * R) := by
    intro z hz
    refine Metric.closedBall_subset_closedBall' ?_
    linarith [Metric.mem_ball.1 hz]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ R)
    (F' := fun z x => deriv (fun z => F z x) z) (bound := fun x => g x / R)
    (Metric.ball_mem_nhds _ hR) ?_ ?_ hlim ?_ (hg.div_const R) ?_).2.differentiableAt
  · filter_upwards [Metric.closedBall_mem_nhds z₀ (by positivity : 0 < 2 * R)] with z hz using hm z hz
  · exact hg.mono' (hm z₀ hz0) (hS.mono fun x hx => hb z₀ hz0 x hx)
  · refine hS.mono fun x hx z hz => ?_
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) hR
      (DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall z R)
        (fun y hy => (hd x hx y (hball z hz hy)).differentiableWithinAt) subset_rfl)
      fun y hy => hb y (hball z hz (Metric.sphere_subset_closedBall hy)) x hx
  · exact hS.mono fun x hx z hz =>
      (hd x hx z (hball z hz (Metric.mem_closedBall_self hR.le))).hasDerivAt

/-! ### The rotated denominator -/

lemma den_lower {w : ℂ} {k : ℝ} (hw : w ≠ 0) (h : k * ‖w‖ ≤ w.re) :
    (k - Real.cos (Real.pi / 5)) * (1 + ‖w‖ ^ 2) ≤ ‖w ^ 2 - (G : ℂ) * w + 1‖ := by
  have hc : 0 < Real.cos (Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ((w ^ 2 - (G : ℂ) * w + 1) * (starRingEnd ℂ) w).re =
      (‖w‖ ^ 2 + 1) * w.re - G * ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]; ring
  have h2 : ((w ^ 2 - (G : ℂ) * w + 1) * (starRingEnd ℂ) w).re ≤
      ‖w ^ 2 - (G : ℂ) * w + 1‖ * ‖w‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  rw [h1, G] at h2
  refine le_of_mul_le_mul_right (le_trans ?_ h2) hn
  have h3 : (‖w‖ ^ 2 + 1) * (k * ‖w‖) ≤ (‖w‖ ^ 2 + 1) * w.re :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h4 : 0 ≤ Real.cos (Real.pi / 5) * ‖w‖ * (‖w‖ - 1) ^ 2 := by positivity
  nlinarith

/-- The half-width of the strip. -/
noncomputable def hw : ℝ := 57 / 100 * Real.pi

noncomputable def del : ℝ := Real.cos (27 / 100 * hw) - Real.cos (Real.pi / 5)

lemma del_pos : 0 < del := by
  have := Real.pi_pos
  exact sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by unfold hw; positivity) (by linarith)
    (by unfold hw; linarith))

/-- `r^α e^{-27τ/100}`, that is `(re^{-3τ/20})^α`. -/
noncomputable def ww (τ : ℂ) (r : ℝ) : ℂ := ((r ^ (9 / 5 : ℝ) : ℝ) : ℂ) * Complex.exp (-(27 / 100) * τ)

lemma ww_norm (τ : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖ww τ r‖ = r ^ (9 / 5 : ℝ) * Real.exp (-(27 / 100) * τ.re) := by
  rw [ww, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
  congr 2; simp

lemma ww_ne (τ : ℂ) {r : ℝ} (hr : 0 < r) : ww τ r ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _)

lemma ww_re {τ : ℂ} (hτ : |τ.im| ≤ hw) {r : ℝ} (hr : 0 < r) :
    Real.cos (27 / 100 * hw) * ‖ww τ r‖ ≤ (ww τ r).re := by
  have hπ := Real.pi_pos
  have e : (ww τ r).re = ‖ww τ r‖ * Real.cos (27 / 100 * |τ.im|) := by
    have : (-(27 / 100) * τ).im = -(27 / 100 * τ.im) := by simp
    rw [ww_norm τ hr, ww, Complex.re_ofReal_mul, Complex.exp_re, this, Real.cos_neg, mul_assoc]
    congr 2
    · congr 1; simp
    · rcases abs_cases τ.im with h | h <;> rw [h.1]
      rw [mul_neg, Real.cos_neg]
  rw [e, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by unfold hw; linarith) (by linarith)

lemma ww_den {τ : ℂ} (hτ : |τ.im| ≤ hw) {r : ℝ} (hr : 0 < r) :
    del * (1 + ‖ww τ r‖ ^ 2) ≤ ‖ww τ r ^ 2 - (G : ℂ) * ww τ r + 1‖ :=
  den_lower (ww_ne τ hr) (ww_re hτ hr)

lemma ww_den_ne {τ : ℂ} (hτ : |τ.im| ≤ hw) {r : ℝ} (hr : 0 < r) :
    ww τ r ^ 2 - (G : ℂ) * ww τ r + 1 ≠ 0 := by
  have h := ww_den hτ hr
  have := del_pos
  exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)

lemma ww_frac {τ : ℂ} (hτ : |τ.im| ≤ hw) {r : ℝ} (hr : 0 < r) :
    ‖ww τ r / (ww τ r ^ 2 - (G : ℂ) * ww τ r + 1)‖ ≤ del⁻¹ * (‖ww τ r‖ / (1 + ‖ww τ r‖ ^ 2)) := by
  have h := ww_den hτ hr
  have := del_pos
  rw [norm_div]
  calc _ ≤ ‖ww τ r‖ / (del * (1 + ‖ww τ r‖ ^ 2)) := by gcongr
    _ = _ := by field_simp

lemma frac_le_a {r : ℝ} (hr : 0 < r) :
    r ^ (9 / 5 : ℝ) / (1 + (r ^ (9 / 5 : ℝ)) ^ 2) ≤ a r := by
  have hd := d_pos hr.le
  have hG : 0 < G := mul_pos two_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  rw [a, alpha]
  refine div_le_div_of_nonneg_left (by positivity) hd ?_
  rw [d_eq hr.le]
  nlinarith [mul_nonneg hG.le (Real.rpow_nonneg hr.le (9 / 5 : ℝ))]

/-- The integrand of `A` on the ray turned by `-3/20` of the angle of `x = te^τ`. -/
noncomputable def KK (t : ℝ) (τ : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) * Complex.exp (17 / 20 * τ) * (r : ℂ))) *
    (ww τ r / (ww τ r ^ 2 - (G : ℂ) * ww τ r + 1)) * Complex.exp (-(3 / 20) * τ)

lemma exp_factor {t r : ℝ} (τ : ℂ) :
    ‖Complex.exp (-((t : ℂ) * Complex.exp (17 / 20 * τ) * (r : ℂ)))‖ =
      Real.exp (-(t * r * (Real.exp (17 / 20 * τ.re) * Real.cos (17 / 20 * τ.im)))) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (17 / 20 * τ).re = 17 / 20 * τ.re := by simp
  have h2 : (17 / 20 * τ).im = 17 / 20 * τ.im := by simp
  rw [Complex.neg_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.exp_re, h1, h2]
  ring

lemma cos_pos_strip {τ : ℂ} (hτ : |τ.im| ≤ hw) : 0 < Real.cos (17 / 20 * τ.im) := by
  have hπ := Real.pi_pos
  have h := abs_le.1 hτ
  unfold hw at h
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma KK_bound {t : ℝ} (ht : 0 < t) {N : ℝ} (hN : 0 ≤ N) {τ : ℂ} (hτ : |τ.im| ≤ hw)
    (hre : |τ.re| ≤ N) {r : ℝ} (hr : 0 < r) :
    ‖KK t τ r‖ ≤ del⁻¹ * Real.exp (4 * N) * a r := by
  have hd := del_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hre
  have e1 : ‖Complex.exp (-((t : ℂ) * Complex.exp (17 / 20 * τ) * (r : ℂ)))‖ ≤ 1 := by
    rw [exp_factor, Real.exp_le_one_iff]
    have := cos_pos_strip hτ
    have : 0 ≤ t * r * (Real.exp (17 / 20 * τ.re) * Real.cos (17 / 20 * τ.im)) := by positivity
    linarith
  have e2 : ‖Complex.exp (-(3 / 20) * τ)‖ ≤ Real.exp N := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (-(3 / 20) * τ).re = -(3 / 20) * τ.re := by simp
    rw [this]; linarith
  have e3 : ‖ww τ r‖ / (1 + ‖ww τ r‖ ^ 2) ≤ Real.exp (3 * N) * a r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (frac_le_a hr) (Real.exp_pos _).le)
    rw [ww_norm τ hr]
    set X := r ^ (9 / 5 : ℝ)
    have hX : 0 < X := by positivity
    set y := Real.exp (-(27 / 100) * τ.re) with hy
    have y1 : y ≤ Real.exp N := Real.exp_le_exp.2 (by linarith)
    have y2 : Real.exp (-N) ≤ y := Real.exp_le_exp.2 (by linarith)
    have y0 : 0 < y := Real.exp_pos _
    have q0 : Real.exp (-(2 * N)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have q1 : Real.exp (-(2 * N)) = Real.exp (-N) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have q2 : Real.exp (-(2 * N)) * (1 + X ^ 2) ≤ 1 + (X * y) ^ 2 := by
      have : Real.exp (-N) ^ 2 ≤ y ^ 2 := by gcongr
      have : Real.exp (-(2 * N)) * X ^ 2 ≤ y ^ 2 * X ^ 2 := by rw [q1]; gcongr
      nlinarith
    calc X * y / (1 + (X * y) ^ 2) ≤ X * Real.exp N / (Real.exp (-(2 * N)) * (1 + X ^ 2)) := by
          gcongr
      _ = _ := by
          rw [Real.exp_neg, show 3 * N = N + 2 * N by ring, Real.exp_add]; field_simp
  have ha := a_nonneg hr.le
  rw [KK, norm_mul, norm_mul]
  calc _ ≤ 1 * (del⁻¹ * (Real.exp (3 * N) * a r)) * Real.exp N := by
        gcongr
        exact (ww_frac hτ hr).trans (by gcongr)
    _ = _ := by rw [show 4 * N = 3 * N + N by ring, Real.exp_add]; ring

lemma KK_meas (t : ℝ) (τ : ℂ) : Measurable (KK t τ) := by
  unfold KK ww
  fun_prop

lemma KK_diff (t : ℝ) {τ : ℂ} (hτ : |τ.im| ≤ hw) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℂ (fun τ => KK t τ r) τ := by
  have h : DifferentiableAt ℂ (fun τ => ww τ r) τ := by unfold ww; fun_prop
  unfold KK
  refine DifferentiableAt.mul (DifferentiableAt.mul (by fun_prop) (h.div (by fun_prop) ?_))
    (by fun_prop)
  exact ww_den_ne hτ hr

noncomputable def II (t : ℝ) (τ : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), KK t τ r

def strip : Set ℂ := {τ | |τ.im| < hw}

lemma strip_open : IsOpen strip := isOpen_lt (by fun_prop) continuous_const

lemma strip_preconnected : IsPreconnected strip := by
  have : strip = Complex.imLm ⁻¹' Ioo (-hw) hw := by ext τ; simp [strip, abs_lt]
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage Complex.imLm).isPreconnected

lemma II_diff {t : ℝ} (ht : 0 < t) : DifferentiableOn ℂ (II t) strip := by
  intro τ hτ
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 strip_open τ hτ
  set R := min (ε / 4) (1 / 2) with hR
  have hR0 : 0 < R := by positivity
  have hsub : ∀ z ∈ Metric.closedBall τ (2 * R), |z.im| ≤ hw ∧ |z.re| ≤ |τ.re| + 1 := by
    intro z hz
    have h1 : R ≤ ε / 4 := min_le_left _ _
    have h2 : R ≤ 1 / 2 := min_le_right _ _
    have h3 := Metric.mem_closedBall.1 hz
    refine ⟨le_of_lt (hb (Metric.mem_ball.2 (by linarith)) : z ∈ strip), ?_⟩
    have h4 := (Complex.abs_re_le_norm (z - τ))
    rw [← dist_eq_norm, Complex.sub_re] at h4
    have := abs_sub_abs_le_abs_sub z.re τ.re
    linarith
  exact (holo_integral (S := Ioi 0) (ae_restrict_mem measurableSet_Ioi) hR0
    (fun z _ => (KK_meas t z).aestronglyMeasurable)
    (fun r hr z hz => KK_diff t (hsub z hz).1 hr)
    (a_integrable.const_mul (del⁻¹ * Real.exp (4 * (|τ.re| + 1))))
    (fun z hz r hr => KK_bound ht (by positivity) (hsub z hz).1 (hsub z hz).2 hr)).differentiableWithinAt

/-- On the real axis the turned integral is `A`. -/
lemma II_real (t s : ℝ) : (c : ℂ) * II t (s : ℂ) = (A (t * Real.exp s) : ℂ) := by
  have hy : (0 : ℝ) < Real.exp (-(3 / 20) * s) := Real.exp_pos _
  have h := integral_comp_mul_right_Ioi
    (fun r => Real.exp (-(t * Real.exp s * r)) * a r) 0 hy
  rw [zero_mul, smul_eq_mul] at h
  have e : ∀ r ∈ Ioi (0 : ℝ), KK t (s : ℂ) r =
      ((Real.exp (-(t * Real.exp s * (r * Real.exp (-(3 / 20) * s)))) *
        a (r * Real.exp (-(3 / 20) * s)) * Real.exp (-(3 / 20) * s) : ℝ) : ℂ) := by
    intro r hr
    have hr : (0 : ℝ) < r := hr
    have e1 : ww (s : ℂ) r = (((r * Real.exp (-(3 / 20) * s)) ^ (9 / 5 : ℝ) : ℝ) : ℂ) := by
      rw [ww, Real.mul_rpow hr.le hy.le, ← Real.exp_mul]
      push_cast
      congr 2; ring
    have e2 : Real.exp s * (r * Real.exp (-(3 / 20) * s)) = Real.exp (17 / 20 * s) * r := by
      rw [show (17 / 20 * s : ℝ) = s + -(3 / 20) * s by ring, Real.exp_add]; ring
    rw [KK, e1, a, d_eq (by positivity), alpha, mul_assoc t, e2]
    push_cast
    congr 3
    ring
  rw [II, setIntegral_congr_fun measurableSet_Ioi e, integral_complex_ofReal, integral_mul_const, h,
    A]
  push_cast
  field_simp

/-- Lemma 1.2 continued to the strip. -/
lemma continued {t : ℝ} (ht : 0 < t) {τ : ℂ} (hτ : τ ∈ strip) :
    ((t ^ (4 / 5 : ℝ) : ℝ) : ℂ) * Complex.exp (4 / 5 * τ) *
        ML (9 / 5) (9 / 5) (((t ^ (9 / 5 : ℝ) : ℝ) : ℂ) * Complex.exp (9 / 5 * τ)) =
      Complex.exp ((t : ℂ) * Complex.exp τ) / (9 / 5) - (c : ℂ) * II t τ := by
  have hML := ML_differentiable (α := 9 / 5) (b := 9 / 5) (by norm_num) (by norm_num)
  have h1 : DifferentiableOn ℂ (fun τ : ℂ => ((t ^ (4 / 5 : ℝ) : ℝ) : ℂ) * Complex.exp (4 / 5 * τ) *
        ML (9 / 5) (9 / 5) (((t ^ (9 / 5 : ℝ) : ℝ) : ℂ) * Complex.exp (9 / 5 * τ))) strip := by
    refine Differentiable.differentiableOn ?_
    exact Differentiable.mul (by fun_prop) (hML.comp (by fun_prop))
  have h2 : DifferentiableOn ℂ (fun τ : ℂ =>
      Complex.exp ((t : ℂ) * Complex.exp τ) / (9 / 5) - (c : ℂ) * II t τ) strip :=
    (Differentiable.differentiableOn (by fun_prop)).sub ((II_diff ht).const_mul _)
  have h0 : (0 : ℂ) ∈ strip := by
    simp only [strip, mem_ofPred_eq, Complex.zero_im, abs_zero, hw]; positivity
  refine (h1.analyticOnNhd strip_open).eqOn_of_preconnected_of_frequently_eq
    (h2.analyticOnNhd strip_open) strip_preconnected h0 ?_ hτ
  have hs : Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [Complex.ofReal_zero] at this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact Complex.ofReal_ne_zero.2 this.ne'
  refine hs.frequently (Frequently.of_forall fun n => ?_)
  generalize (1 : ℝ) / ((n : ℝ) + 1) = s
  have hx : 0 < t * Real.exp s := by positivity
  have h := (lemma_1_2 hx.le).1
  rw [II_real]
  have e1 : (t * Real.exp s) ^ (alpha - 1) = t ^ (4 / 5 : ℝ) * Real.exp (4 / 5 * s) := by
    rw [Real.mul_rpow ht.le (Real.exp_pos _).le, ← Real.exp_mul, alpha]
    congr 2 <;> [norm_num; ring]
  have e2 : (t * Real.exp s) ^ alpha = t ^ (9 / 5 : ℝ) * Real.exp (9 / 5 * s) := by
    rw [Real.mul_rpow ht.le (Real.exp_pos _).le, ← Real.exp_mul, alpha]
    congr 2; ring
  rw [e1, e2, alpha] at h
  push_cast at h ⊢
  exact h

lemma sq_mul_exp_neg {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hu
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- **Decay of `e` for `λ = 1`.** -/
theorem e_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖eK alpha 1 t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  have hπ := Real.pi_pos
  have hdel := del_pos
  have hc := c_pos
  set τ : ℂ := ((5 / 9 * Real.pi : ℝ) : ℂ) * Complex.I with hτd
  have him : τ.im = 5 / 9 * Real.pi := by simp [hτd]
  have hre : τ.re = 0 := by simp [hτd]
  have hle : |τ.im| < hw := by
    rw [him, abs_of_pos (by positivity), hw]; linarith
  set η := Real.cos (17 / 20 * (5 / 9 * Real.pi)) with hη
  have hη0 : 0 < η := by rw [hη, ← him]; exact cos_pos_strip hle.le
  set η' := -Real.cos (5 / 9 * Real.pi) with hη'
  have hη0' : 0 < η' := by
    rw [hη', neg_pos]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  set Ia := ∫ r in Ioi (0 : ℝ), a r
  set Ib := ∫ r in Ioi (0 : ℝ), b r
  have hIa : 0 ≤ Ia := setIntegral_nonneg measurableSet_Ioi fun r hr => a_nonneg (le_of_lt hr)
  have hIb : 0 ≤ Ib := setIntegral_nonneg measurableSet_Ioi fun r hr => b_nonneg (le_of_lt hr)
  -- the value of `|e|`
  have key : ∀ t : ℝ, 0 < t → ‖eK alpha 1 t‖ ≤ Real.exp (-(η' * t)) + c * ‖II t τ‖ := by
    intro t ht
    have h := continued ht hle
    have e1 : Complex.exp (9 / 5 * τ) = -1 := by
      rw [hτd, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
    have e2 : ‖Complex.exp (4 / 5 * τ)‖ = 1 := by
      rw [Complex.norm_exp]; simp [hre]
    have e3 : ‖eK alpha 1 t‖ = ‖((t ^ (4 / 5 : ℝ) : ℝ) : ℂ) * Complex.exp (4 / 5 * τ) *
        ML (9 / 5) (9 / 5) (((t ^ (9 / 5 : ℝ) : ℝ) : ℂ) * Complex.exp (9 / 5 * τ))‖ := by
      rw [e1, norm_mul, norm_mul, e2, mul_one, eK, norm_mul, alpha,
        show (9 / 5 - 1 : ℝ) = 4 / 5 by norm_num, mul_neg_one, neg_one_mul]
    rw [e3, h]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, Complex.norm_exp, Complex.re_ofReal_mul, Complex.exp_re, hre, him,
        Real.exp_zero, one_mul]
      have : ‖(9 / 5 : ℂ)‖ = 9 / 5 := by norm_num
      rw [this, show t * Real.cos (5 / 9 * Real.pi) = -(η' * t) by rw [hη']; ring]
      exact div_le_self (Real.exp_pos _).le (by norm_num)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have pt : ∀ t : ℝ, 0 < t → ∀ r ∈ Ioi (0 : ℝ),
      ‖KK t τ r‖ ≤ del⁻¹ * (Real.exp (-(t * r * η)) * a r) := by
    intro t ht r hr
    have hr : (0 : ℝ) < r := hr
    have h3 : ‖Complex.exp (-(3 / 20) * τ)‖ = 1 := by rw [Complex.norm_exp]; simp [hre]
    have h4 := ww_frac hle.le hr
    have h5 := frac_le_a hr
    rw [ww_norm τ hr, hre, mul_zero, Real.exp_zero, mul_one] at h4
    rw [KK, norm_mul, norm_mul, exp_factor, h3, hre, him, mul_zero, Real.exp_zero, one_mul, mul_one]
    calc _ ≤ Real.exp (-(t * r * η)) * (del⁻¹ * a r) := by
          gcongr; exact h4.trans (by gcongr)
      _ = _ := by ring
  have b1 : ∀ t : ℝ, 0 < t → ‖II t τ‖ ≤ del⁻¹ * Ia := by
    intro t ht
    rw [II, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (a_integrable.const_mul _) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => (pt t ht r hr).trans ?_
    have hr : (0 : ℝ) < r := hr
    have := a_nonneg hr.le
    gcongr
    exact mul_le_of_le_one_left this (Real.exp_le_one_iff.2 (by
      have : 0 ≤ t * r * η := by positivity
      linarith))
  have b2 : ∀ t : ℝ, 0 < t → t ^ 2 * ‖II t τ‖ ≤ del⁻¹ * (2 / η ^ 2) * Ib := by
    intro t ht
    have h : ‖II t τ‖ ≤ ∫ r in Ioi (0 : ℝ), del⁻¹ * (2 / η ^ 2) / t ^ 2 * b r := by
      refine norm_integral_le_of_norm_le (b_integrable.const_mul _) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => (pt t ht r hr).trans ?_
      have hr : (0 : ℝ) < r := hr
      have hb := b_nonneg hr.le
      have hs := sq_mul_exp_neg (u := t * r * η) (by positivity)
      rw [a_eq hr]
      calc _ = del⁻¹ / (η ^ 2 * t ^ 2) * ((t * r * η) ^ 2 * Real.exp (-(t * r * η))) * b r := by
            field_simp
        _ ≤ del⁻¹ / (η ^ 2 * t ^ 2) * 2 * b r := by gcongr
        _ = _ := by field_simp
    rw [integral_const_mul] at h
    calc _ ≤ t ^ 2 * (del⁻¹ * (2 / η ^ 2) / t ^ 2 * Ib) := by gcongr
      _ = _ := by field_simp
  refine ⟨1 + c * (del⁻¹ * Ia) + (2 / η' ^ 2 + c * (del⁻¹ * (2 / η ^ 2) * Ib)), by positivity,
    fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [eK, Real.zero_rpow (by norm_num [alpha]), Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  have k := key t ht
  have k1 : ‖eK alpha 1 t‖ ≤ 1 + c * (del⁻¹ * Ia) := by
    refine k.trans (add_le_add (Real.exp_le_one_iff.2 ?_) (by gcongr; exact b1 t ht))
    have : 0 ≤ η' * t := by positivity
    linarith
  have k2 : t ^ 2 * ‖eK alpha 1 t‖ ≤ 2 / η' ^ 2 + c * (del⁻¹ * (2 / η ^ 2) * Ib) := by
    have h1 : t ^ 2 * Real.exp (-(η' * t)) ≤ 2 / η' ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc _ = (η' * t) ^ 2 * Real.exp (-(η' * t)) := by ring
        _ ≤ 2 := sq_mul_exp_neg (by positivity)
    calc _ ≤ t ^ 2 * (Real.exp (-(η' * t)) + c * ‖II t τ‖) := by gcongr
      _ = t ^ 2 * Real.exp (-(η' * t)) + c * (t ^ 2 * ‖II t τ‖) := by ring
      _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left (b2 t ht) hc.le)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

end AIM397.S9
