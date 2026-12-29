import RUBIN55.Curve

/-! Proof of `CurveFamily`: `ψ c w = w * h c w`, where `h` is the uniform limit of the iterates
`h (n+1) c w = √(h n c (w²) - c / w²)` from `h 0 = 1`. A step towards Problem 5.5, not a proof
of it. See PROBE.md. -/

open Set Metric Filter Topology

namespace RUBIN55

/-- Principal square root. -/
noncomputable def rt (z : ℂ) : ℂ := z ^ (((2 : ℕ) : ℂ)⁻¹)

lemma rt_sq (z : ℂ) : rt z ^ 2 = z := Complex.cpow_nat_inv_pow z two_ne_zero

lemma rt_re_nonneg (z : ℂ) : 0 ≤ (rt z).re := by
  by_cases hz : z = 0
  · simp [rt, hz]
  · rw [rt, Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have him : (Complex.log z * ((2 : ℕ) : ℂ)⁻¹).im = z.arg / 2 := by
      have : (((2 : ℕ) : ℂ)⁻¹) = (((1 / 2 : ℝ)) : ℂ) := by push_cast; norm_num
      rw [this, Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [him]
    constructor <;> linarith [Complex.neg_pi_lt_arg z, Complex.arg_le_pi z]

lemma rt_sub_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) : ‖rt z - 1‖ ≤ 4 / 7 * ‖z - 1‖ := by
  have hm : ‖rt z - 1‖ * ‖rt z + 1‖ = ‖z - 1‖ := by
    rw [← norm_mul]; congr 1; linear_combination rt_sq z
  have h1 : 1 ≤ ‖rt z + 1‖ := by
    have := Complex.re_le_norm (rt z + 1)
    simp only [Complex.add_re, Complex.one_re] at this
    linarith [rt_re_nonneg z]
  have h2 : ‖rt z - 1‖ ≤ 1 / 4 := by nlinarith [norm_nonneg (rt z - 1)]
  have h3 : 7 / 4 ≤ ‖rt z + 1‖ := by
    have := norm_sub_norm_le (2 : ℂ) (1 - rt z)
    rw [show (2 : ℂ) - (1 - rt z) = rt z + 1 by ring, norm_sub_rev 1 (rt z)] at this
    norm_num at this; linarith
  nlinarith [norm_nonneg (rt z - 1)]

lemma rt_lip {z y : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) (hy : ‖y - 1‖ ≤ 1 / 4) :
    ‖rt z - rt y‖ ≤ 2 / 3 * ‖z - y‖ := by
  have hm : ‖rt z - rt y‖ * ‖rt z + rt y‖ = ‖z - y‖ := by
    rw [← norm_mul]; congr 1; linear_combination rt_sq z - rt_sq y
  have h3 : 3 / 2 ≤ ‖rt z + rt y‖ := by
    have := norm_sub_norm_le (2 : ℂ) ((1 - rt z) + (1 - rt y))
    rw [show (2 : ℂ) - ((1 - rt z) + (1 - rt y)) = rt z + rt y by ring] at this
    have h4 := norm_add_le (1 - rt z) (1 - rt y)
    rw [norm_sub_rev 1 (rt z), norm_sub_rev 1 (rt y)] at h4
    norm_num at this
    linarith [rt_sub_one hz, rt_sub_one hy]
  nlinarith [norm_nonneg (rt z - rt y)]

lemma mem_slit {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) : z ∈ Complex.slitPlane := by
  have := Complex.mem_slitPlane_of_norm_lt_one (z := z - 1) (by linarith)
  simpa using this

lemma rt_diff {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) : DifferentiableAt ℂ rt z :=
  differentiableAt_id.cpow_const (mem_slit hz)

/-- The iterates. -/
noncomputable def it : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | n + 1, c, w => rt (it n c (w ^ 2) - c / w ^ 2)

lemma one_le_sq {w : ℂ} (hw : 1 ≤ ‖w‖) : 1 ≤ ‖w ^ 2‖ := by
  rw [norm_pow]; exact one_le_pow₀ hw

lemma arg_bound {c w H : ℂ} (hw : 1 ≤ ‖w‖) (hH : ‖H - 1‖ ≤ 2 * ‖c‖ / ‖w ^ 2‖ ^ 2) :
    ‖H - c / w ^ 2 - 1‖ ≤ 3 * (‖c‖ / ‖w‖ ^ 2) := by
  have h1 : ‖H - c / w ^ 2 - 1‖ ≤ ‖H - 1‖ + ‖c / w ^ 2‖ := by
    rw [show H - c / w ^ 2 - 1 = (H - 1) - c / w ^ 2 by ring]; exact norm_sub_le _ _
  have h2 : ‖c / w ^ 2‖ = ‖c‖ / ‖w‖ ^ 2 := by rw [norm_div, norm_pow]
  have h3 : 2 * ‖c‖ / ‖w ^ 2‖ ^ 2 ≤ 2 * (‖c‖ / ‖w‖ ^ 2) := by
    rw [norm_pow, ← mul_div_assoc]
    have : 1 ≤ ‖w‖ ^ 2 := one_le_pow₀ hw
    gcongr
    nlinarith
  linarith

lemma quot_le {c w : ℂ} (hc : ‖c‖ < 1 / 16) (hw : 1 ≤ ‖w‖) : ‖c‖ / ‖w‖ ^ 2 ≤ 1 / 16 :=
  (div_le_self (norm_nonneg c) (one_le_pow₀ hw)).trans hc.le

lemma it_bound (n : ℕ) {c : ℂ} (hc : ‖c‖ < 1 / 16) :
    ∀ w : ℂ, 1 ≤ ‖w‖ → ‖it n c w - 1‖ ≤ 2 * ‖c‖ / ‖w‖ ^ 2 := by
  induction n with
  | zero => intro w _; simp only [it, sub_self, norm_zero]; positivity
  | succ n ih =>
    intro w hw
    have h1 := arg_bound hw (ih _ (one_le_sq hw))
    have h2 := quot_le hc hw
    have h3 := rt_sub_one (h1.trans (by linarith))
    have h4 : 0 ≤ ‖c‖ / ‖w‖ ^ 2 := by positivity
    rw [mul_div_assoc]
    simp only [it]
    linarith

lemma it_arg (n : ℕ) {c w : ℂ} (hc : ‖c‖ < 1 / 16) (hw : 1 ≤ ‖w‖) :
    ‖it n c (w ^ 2) - c / w ^ 2 - 1‖ ≤ 1 / 4 := by
  have h1 := arg_bound hw (it_bound n hc _ (one_le_sq hw))
  linarith [quot_le hc hw]

lemma it_step (n : ℕ) {c : ℂ} (hc : ‖c‖ < 1 / 16) :
    ∀ w : ℂ, 1 ≤ ‖w‖ → dist (it n c w) (it (n + 1) c w) ≤ 1 / 8 * (2 / 3 : ℝ) ^ n := by
  induction n with
  | zero =>
    intro w hw
    have h1 := it_bound 1 hc w hw
    have h2 := quot_le hc hw
    rw [mul_div_assoc] at h1
    rw [dist_comm, dist_eq_norm]
    simp only [zero_add, pow_zero, mul_one]
    change ‖it 1 c w - 1‖ ≤ _
    linarith
  | succ n ih =>
    intro w hw
    have h1 := ih _ (one_le_sq hw)
    have h2 := rt_lip (it_arg n hc hw) (it_arg (n + 1) hc hw)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm] at h2
    change dist (rt _) (rt _) ≤ _
    rw [pow_succ (2 / 3 : ℝ) n]
    linarith

/-- The limit of the iterates. -/
noncomputable def hl (c w : ℂ) : ℂ := limUnder atTop (fun n => it n c w)

lemma it_tendsto {c w : ℂ} (hc : ‖c‖ < 1 / 16) (hw : 1 ≤ ‖w‖) :
    Tendsto (fun n => it n c w) atTop (𝓝 (hl c w)) :=
  (cauchySeq_of_le_geometric (2 / 3) (1 / 8) (by norm_num)
    (fun n => it_step n hc w hw)).tendsto_limUnder

lemma it_dist (n : ℕ) {c w : ℂ} (hc : ‖c‖ < 1 / 16) (hw : 1 ≤ ‖w‖) :
    dist (it n c w) (hl c w) ≤ 1 / 8 * (2 / 3 : ℝ) ^ n / (1 - 2 / 3) :=
  dist_le_of_le_geometric_of_tendsto (2 / 3) (1 / 8) (by norm_num)
    (fun n => it_step n hc w hw) (it_tendsto hc hw) n

lemma exists_err {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 / 8 * (2 / 3 : ℝ) ^ n / (1 - 2 / 3) < ε := by
  have h : Tendsto (fun n : ℕ => 1 / 8 * (2 / 3 : ℝ) ^ n / (1 - 2 / 3)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (1 / 8)).div_const (1 - 2 / 3)
    rwa [mul_zero, zero_div] at this
  exact h.eventually_lt_const hε

lemma unif_w {c : ℂ} (hc : ‖c‖ < 1 / 16) :
    TendstoUniformlyOn (fun n w => it n c w) (hl c) atTop {w | 1 ≤ ‖w‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [exists_err hε] with n hn w hw
  rw [dist_comm]; exact (it_dist n hc hw).trans_lt hn

lemma unif_c {w : ℂ} (hw : 1 ≤ ‖w‖) :
    TendstoUniformlyOn (fun n c => it n c w) (fun c => hl c w) atTop (ball 0 (1 / 16)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [exists_err hε] with n hn c hc
  rw [dist_comm]; exact (it_dist n (mem_ball_zero_iff.1 hc) hw).trans_lt hn

lemma ne_zero' {w : ℂ} (hw : 1 ≤ ‖w‖) : w ≠ 0 := norm_pos_iff.1 (by linarith)

lemma it_cont (n : ℕ) {c : ℂ} (hc : ‖c‖ < 1 / 16) : ContinuousOn (it n c) {w | 1 ≤ ‖w‖} := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    intro w hw
    have h1 : ContinuousWithinAt (fun w => it n c (w ^ 2) - c / w ^ 2) {w | 1 ≤ ‖w‖} w :=
      ((ih.comp (continuous_pow 2).continuousOn fun _ h => one_le_sq h) w hw).sub
        (continuousWithinAt_const.div (continuous_pow 2).continuousWithinAt
          (pow_ne_zero 2 (ne_zero' hw)))
    exact ContinuousAt.comp_continuousWithinAt (g := rt)
      (f := fun w => it n c (w ^ 2) - c / w ^ 2) (rt_diff (it_arg n hc hw)).continuousAt h1

lemma it_diff_w (n : ℕ) {c : ℂ} (hc : ‖c‖ < 1 / 16) :
    DifferentiableOn ℂ (it n c) {w | 1 < ‖w‖} := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    intro w hw
    have hw' : 1 ≤ ‖w‖ := le_of_lt hw
    have hm : MapsTo (fun w : ℂ => w ^ 2) {w | 1 < ‖w‖} {w | 1 < ‖w‖} := by
      intro v hv
      change 1 < ‖v ^ 2‖
      rw [norm_pow]
      exact one_lt_pow₀ hv two_ne_zero
    have h1 : DifferentiableWithinAt ℂ (fun w => it n c (w ^ 2) - c / w ^ 2) {w | 1 < ‖w‖} w :=
      ((ih.comp (differentiable_pow 2).differentiableOn hm) w hw).sub
        ((differentiableWithinAt_const c).div (differentiable_pow 2 w).differentiableWithinAt
          (pow_ne_zero 2 (ne_zero' hw')))
    exact (rt_diff (it_arg n hc hw')).comp_differentiableWithinAt w h1

lemma it_diff_c (n : ℕ) : ∀ w : ℂ, 1 ≤ ‖w‖ →
    DifferentiableOn ℂ (fun c => it n c w) (ball 0 (1 / 16)) := by
  induction n with
  | zero => intro w _; exact differentiableOn_const _
  | succ n ih =>
    intro w hw c hc
    have h1 : DifferentiableWithinAt ℂ (fun c => it n c (w ^ 2) - c / w ^ 2)
        (ball 0 (1 / 16)) c :=
      (ih _ (one_le_sq hw) c hc).sub (differentiableWithinAt_id.div_const _)
    exact (rt_diff (it_arg n (mem_ball_zero_iff.1 hc) hw)).comp_differentiableWithinAt c h1

lemma hl_bound {c w : ℂ} (hc : ‖c‖ < 1 / 16) (hw : 1 ≤ ‖w‖) :
    ‖hl c w - 1‖ ≤ 2 * ‖c‖ / ‖w‖ ^ 2 :=
  le_of_tendsto ((it_tendsto hc hw).sub_const 1).norm
    (Eventually.of_forall fun n => it_bound n hc w hw)

lemma hl_eq {c w : ℂ} (hc : ‖c‖ < 1 / 16) (hw : 1 ≤ ‖w‖) :
    hl c w ^ 2 = hl c (w ^ 2) - c / w ^ 2 := by
  have h1 := ((it_tendsto hc hw).comp (tendsto_add_atTop_nat 1)).pow 2
  have h2 := (it_tendsto hc (one_le_sq hw)).sub_const (c / w ^ 2)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (rt_sq _).symm

/-- Doubling: a map close to the identity with the functional equation is injective. -/
lemma inj_of_near {c : ℂ} {f : ℂ → ℂ} (hf : ∀ w : ℂ, 1 ≤ ‖w‖ → f (w ^ 2) = f w ^ 2 + c)
    (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖f w - w‖ ≤ 1 / 8) : InjOn f {w | 1 ≤ ‖w‖} := by
  have near : ∀ a b : ℂ, 1 ≤ ‖a‖ → 1 ≤ ‖b‖ → f a = f b → ‖a - b‖ ≤ 1 / 4 := by
    intro a b ha hb' hab
    have h := norm_sub_le (f b - b) (f a - a)
    rw [show f b - b - (f a - a) = a - b by rw [hab]; ring] at h
    linarith [hb a ha, hb b hb']
  have grow : ∀ n : ℕ, ∀ a b : ℂ, 1 ≤ ‖a‖ → 1 ≤ ‖b‖ → f a = f b →
      (7 / 4 : ℝ) ^ n * ‖a - b‖ ≤ 1 / 4 := by
    intro n
    induction n with
    | zero => intro a b ha hb' hab; simpa using near a b ha hb' hab
    | succ n ih =>
      intro a b ha hb' hab
      have h1 := ih _ _ (one_le_sq ha) (one_le_sq hb') (by rw [hf a ha, hf b hb', hab])
      have h2 : ‖a ^ 2 - b ^ 2‖ = ‖a + b‖ * ‖a - b‖ := by rw [← norm_mul]; congr 1; ring
      have h3 : 7 / 4 ≤ ‖a + b‖ := by
        have h := norm_sub_norm_le (2 * a) (a - b)
        rw [show 2 * a - (a - b) = a + b by ring, norm_mul] at h
        norm_num at h
        linarith [near a b ha hb' hab]
      have h4 : 7 / 4 * ‖a - b‖ ≤ ‖a ^ 2 - b ^ 2‖ := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      calc (7 / 4 : ℝ) ^ (n + 1) * ‖a - b‖ = (7 / 4 : ℝ) ^ n * (7 / 4 * ‖a - b‖) := by ring
        _ ≤ (7 / 4 : ℝ) ^ n * ‖a ^ 2 - b ^ 2‖ := by gcongr
        _ ≤ 1 / 4 := h1
  intro a ha b hb' hab
  by_contra hne
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / 4 / ‖a - b‖) (by norm_num : (1 : ℝ) < 7 / 4)
  rw [div_lt_iff₀ hpos] at hn
  exact absurd (grow n a b ha hb' hab) (not_le.2 hn)

theorem curveFamily : CurveFamily := by
  refine ⟨1 / 16, 2, fun c w => w * hl c w, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro c hc
    have hc' : ‖c‖ < 1 / 16 := mem_ball_zero_iff.1 hc
    have hfun : ∀ w : ℂ, 1 ≤ ‖w‖ → w ^ 2 * hl c (w ^ 2) = (w * hl c w) ^ 2 + c := by
      intro w hw
      have hw0 := ne_zero' hw
      rw [mul_pow, hl_eq hc' hw]
      field_simp
      ring
    have hbd : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w * hl c w - w‖ ≤ 2 * ‖c‖ / ‖w‖ := by
      intro w hw
      have hw0 : 0 < ‖w‖ := by linarith
      rw [show w * hl c w - w = w * (hl c w - 1) by ring, norm_mul]
      calc ‖w‖ * ‖hl c w - 1‖ ≤ ‖w‖ * (2 * ‖c‖ / ‖w‖ ^ 2) := by gcongr; exact hl_bound hc' hw
        _ = 2 * ‖c‖ / ‖w‖ := by field_simp
    refine ⟨hfun, hbd, ?_, ?_, ?_⟩
    · exact continuousOn_id.mul
        ((unif_w hc').continuousOn (Frequently.of_forall fun n => it_cont n hc'))
    · have hsub : {w : ℂ | 1 < ‖w‖} ⊆ {w | 1 ≤ ‖w‖} := fun w (hw : 1 < ‖w‖) => show 1 ≤ ‖w‖ from hw.le
      have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      exact differentiableOn_id.mul
        (((unif_w hc').mono hsub).tendstoLocallyUniformlyOn.differentiableOn
          (Eventually.of_forall fun n => it_diff_w n hc') hopen)
    · refine inj_of_near hfun fun w hw => (hbd w hw).trans ?_
      exact (div_le_self (by positivity) hw).trans (by linarith)
  · intro w hw
    exact (differentiableOn_const w).mul ((unif_c hw).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => it_diff_c n w hw) isOpen_ball)

end RUBIN55

#print axioms RUBIN55.curveFamily
