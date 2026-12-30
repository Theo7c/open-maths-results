import RUBIN55.CurveMain

/-! The curve `ψ` with `ψ(w²) = ψ(w)² + c` on `|w| ≥ R`, for every `R ≥ 1` and `|c| < R²/4`. Same
iteration as in `RUBIN55.CurveMain`, with sharp constants: `e` is the small root of
`R² (e - e²) = |c|`. -/

open Set Metric Filter Topology RUBIN55

namespace WidomJulia

lemma rt_near {z : ℂ} {e s : ℝ} (he0 : 0 ≤ e) (he : e < 1 / 2) (hs0 : 0 ≤ s) (hs : s ≤ 1)
    (hz : ‖z - 1‖ ≤ s * (2 * e - e ^ 2)) : ‖rt z - 1‖ ≤ s * e := by
  have hm : ‖rt z - 1‖ * ‖rt z + 1‖ = ‖z - 1‖ := by
    rw [← norm_mul]; congr 1; linear_combination rt_sq z
  have h1 : ‖rt z - 1‖ ≤ ‖rt z + 1‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have := rt_re_nonneg z
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im]
    nlinarith
  have h2 : 2 - ‖rt z - 1‖ ≤ ‖rt z + 1‖ := by
    have := norm_sub_norm_le (2 : ℂ) (1 - rt z)
    rw [show (2 : ℂ) - (1 - rt z) = rt z + 1 by ring, norm_sub_rev 1 (rt z)] at this
    norm_num at this; linarith
  set a := ‖rt z - 1‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hse : s * e ≤ e := mul_le_of_le_one_left he0 hs
  have hse0 : 0 ≤ s * e := mul_nonneg hs0 he0
  have h3 : a * a ≤ ‖z - 1‖ := by rw [← hm]; exact mul_le_mul_of_nonneg_left h1 ha0
  have h4 : a * (2 - a) ≤ ‖z - 1‖ := by rw [← hm]; exact mul_le_mul_of_nonneg_left h2 ha0
  have h5 : s * (2 * e - e ^ 2) ≤ 2 * (s * e) - (s * e) ^ 2 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs), sq_nonneg e]
  have ha1 : a < 1 := by
    by_contra h
    have : 1 ≤ a * a := by nlinarith
    nlinarith
  by_contra h
  rw [not_le] at h
  nlinarith

section
variable {c : ℂ} {e R : ℝ}

/-- The hypotheses on `e`. -/
structure Small (c : ℂ) (e R : ℝ) : Prop where
  one : 1 ≤ R
  pos : 0 ≤ e
  half : e < 1 / 2
  eq : ‖c‖ = R ^ 2 * (e - e ^ 2)

lemma arg_near (h : Small c e R) {w H : ℂ} (hw : R ≤ ‖w‖) (hH : ‖H - 1‖ ≤ R ^ 2 / ‖w ^ 2‖ ^ 2 * e) :
    ‖H - c / w ^ 2 - 1‖ ≤ R ^ 2 / ‖w‖ ^ 2 * (2 * e - e ^ 2) := by
  have h1 : ‖H - c / w ^ 2 - 1‖ ≤ ‖H - 1‖ + ‖c / w ^ 2‖ := by
    rw [show H - c / w ^ 2 - 1 = (H - 1) - c / w ^ 2 by ring]; exact norm_sub_le _ _
  have h2 : ‖c / w ^ 2‖ = R ^ 2 / ‖w‖ ^ 2 * (e - e ^ 2) := by
    rw [norm_div, norm_pow, h.eq]; ring
  have h3 : R ^ 2 / ‖w ^ 2‖ ^ 2 * e ≤ R ^ 2 / ‖w‖ ^ 2 * e := by
    refine mul_le_mul_of_nonneg_right ?_ h.pos
    rw [norm_pow]
    have h4 : 1 ≤ ‖w‖ := h.one.trans hw
    have h5 : 1 ≤ ‖w‖ ^ 2 := one_le_pow₀ h4
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)
  linarith

lemma inv_sq_le (h : Small c e R) {w : ℂ} (hw : R ≤ ‖w‖) :
    0 ≤ R ^ 2 / ‖w‖ ^ 2 ∧ R ^ 2 / ‖w‖ ^ 2 ≤ 1 := by
  have h1 := h.one
  have h2 : 0 < ‖w‖ := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (by linarith) hw 2

lemma le_sq (h1 : 1 ≤ R) {w : ℂ} (hw : R ≤ ‖w‖) : R ≤ ‖w ^ 2‖ := by
  rw [norm_pow]; nlinarith

lemma it_near (h : Small c e R) (n : ℕ) :
    ∀ w : ℂ, R ≤ ‖w‖ → ‖it n c w - 1‖ ≤ R ^ 2 / ‖w‖ ^ 2 * e := by
  induction n with
  | zero =>
    intro w _
    simp only [it, sub_self, norm_zero]
    exact mul_nonneg (by positivity) h.pos
  | succ n ih =>
    intro w hw
    exact rt_near h.pos h.half (inv_sq_le h hw).1 (inv_sq_le h hw).2
      (arg_near h hw (ih _ (le_sq h.one hw)))

lemma it_arg' (h : Small c e R) (n : ℕ) {w : ℂ} (hw : R ≤ ‖w‖) :
    ‖it n c (w ^ 2) - c / w ^ 2 - 1‖ ≤ 1 * (2 * e - e ^ 2) := by
  refine (arg_near h hw (it_near h n _ (le_sq h.one hw))).trans
    (mul_le_mul_of_nonneg_right (inv_sq_le h hw).2 ?_)
  nlinarith [h.pos, h.half]

lemma rt_diff' (h : Small c e R) {z : ℂ} (hz : ‖z - 1‖ ≤ 1 * (2 * e - e ^ 2)) :
    DifferentiableAt ℂ rt z := by
  have h1 : ‖z - 1‖ < 1 := by nlinarith [h.pos, h.half]
  have := Complex.mem_slitPlane_of_norm_lt_one (z := z - 1) h1
  exact differentiableAt_id.cpow_const (by simpa using this)

/-- Contraction factor. -/
noncomputable def qq (e : ℝ) : ℝ := 1 / (2 * (1 - e))

lemma qq_lt (h : Small c e R) : 0 < qq e ∧ qq e < 1 := by
  have := h.half
  constructor
  · unfold qq; have : 0 < 1 - e := by linarith
    positivity
  · unfold qq; rw [div_lt_one (by linarith)]; linarith

lemma rt_lip' (h : Small c e R) {z y : ℂ} (hz : ‖z - 1‖ ≤ 1 * (2 * e - e ^ 2))
    (hy : ‖y - 1‖ ≤ 1 * (2 * e - e ^ 2)) : ‖rt z - rt y‖ ≤ qq e * ‖z - y‖ := by
  have hm : ‖rt z - rt y‖ * ‖rt z + rt y‖ = ‖z - y‖ := by
    rw [← norm_mul]; congr 1; linear_combination rt_sq z - rt_sq y
  have h3 : 2 * (1 - e) ≤ ‖rt z + rt y‖ := by
    have := norm_sub_norm_le (2 : ℂ) ((1 - rt z) + (1 - rt y))
    rw [show (2 : ℂ) - ((1 - rt z) + (1 - rt y)) = rt z + rt y by ring] at this
    have h4 := norm_add_le (1 - rt z) (1 - rt y)
    rw [norm_sub_rev 1 (rt z), norm_sub_rev 1 (rt y)] at h4
    norm_num at this
    linarith [rt_near h.pos h.half zero_le_one le_rfl hz, rt_near h.pos h.half zero_le_one le_rfl hy]
  have h5 : 0 < 2 * (1 - e) := by linarith [h.half]
  rw [qq, one_div, inv_mul_eq_div, le_div_iff₀ h5, ← hm]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

lemma it_step' (h : Small c e R) (n : ℕ) :
    ∀ w : ℂ, R ≤ ‖w‖ → dist (it n c w) (it (n + 1) c w) ≤ e * qq e ^ n := by
  induction n with
  | zero =>
    intro w hw
    have h1 := it_near h 1 w hw
    rw [dist_comm, dist_eq_norm, pow_zero, mul_one]
    exact h1.trans (mul_le_of_le_one_left h.pos (inv_sq_le h hw).2)
  | succ n ih =>
    intro w hw
    have h1 := ih _ (le_sq h.one hw)
    have h2 := rt_lip' h (it_arg' h n hw) (it_arg' h (n + 1) hw)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm] at h2
    change dist (rt _) (rt _) ≤ _
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 (qq_lt h).1.le).trans_eq ?_)
    ring

lemma it_tendsto' (h : Small c e R) {w : ℂ} (hw : R ≤ ‖w‖) :
    Tendsto (fun n => it n c w) atTop (𝓝 (hl c w)) :=
  (cauchySeq_of_le_geometric (qq e) e (qq_lt h).2 (fun n => it_step' h n w hw)).tendsto_limUnder

lemma unif_w' (h : Small c e R) :
    TendstoUniformlyOn (fun n w => it n c w) (hl c) atTop {w | R ≤ ‖w‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 : Tendsto (fun n : ℕ => e * qq e ^ n / (1 - qq e)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (qq_lt h).1.le (qq_lt h).2).const_mul
      e).div_const (1 - qq e)
    rwa [mul_zero, zero_div] at this
  filter_upwards [h0.eventually_lt_const hε] with n hn w hw
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (qq e) e (qq_lt h).2 (fun n => it_step' h n w hw)
    (it_tendsto' h hw) n).trans_lt hn

lemma it_cont' (h : Small c e R) (n : ℕ) : ContinuousOn (it n c) {w | R ≤ ‖w‖} := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    intro w hw
    have h1 : ContinuousWithinAt (fun w => it n c (w ^ 2) - c / w ^ 2) {w | R ≤ ‖w‖} w :=
      ((ih.comp (continuous_pow 2).continuousOn fun _ h' => le_sq h.one h') w hw).sub
        (continuousWithinAt_const.div (continuous_pow 2).continuousWithinAt
          (pow_ne_zero 2 (ne_zero' (h.one.trans hw))))
    exact ContinuousAt.comp_continuousWithinAt (g := rt)
      (f := fun w => it n c (w ^ 2) - c / w ^ 2) (rt_diff' h (it_arg' h n hw)).continuousAt h1

lemma it_diff' (h : Small c e R) (n : ℕ) : DifferentiableOn ℂ (it n c) {w | R < ‖w‖} := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    intro w hw
    have hw' : R ≤ ‖w‖ := le_of_lt hw
    have hm : MapsTo (fun w : ℂ => w ^ 2) {w | R < ‖w‖} {w | R < ‖w‖} := by
      intro v hv
      change R < ‖v ^ 2‖
      have hv' : R < ‖v‖ := hv
      have := h.one
      rw [norm_pow]; nlinarith
    have h1 : DifferentiableWithinAt ℂ (fun w => it n c (w ^ 2) - c / w ^ 2) {w | R < ‖w‖} w :=
      ((ih.comp (differentiable_pow 2).differentiableOn hm) w hw).sub
        ((differentiableWithinAt_const c).div (differentiable_pow 2 w).differentiableWithinAt
          (pow_ne_zero 2 (ne_zero' (h.one.trans hw'))))
    exact (rt_diff' h (it_arg' h n hw')).comp_differentiableWithinAt w h1

/-- A map close to the identity with the functional equation is injective. -/
lemma inj_of_near' {f : ℂ → ℂ} (h1R : 1 ≤ R) (he : e < 1 / 2)
    (hf : ∀ w : ℂ, R ≤ ‖w‖ → f (w ^ 2) = f w ^ 2 + c)
    (hb : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w - w‖ ≤ R * e) : InjOn f {w | R ≤ ‖w‖} := by
  have near : ∀ a b : ℂ, R ≤ ‖a‖ → R ≤ ‖b‖ → f a = f b → ‖a - b‖ ≤ 2 * (R * e) := by
    intro a b ha hb' hab
    have h := norm_sub_le (f b - b) (f a - a)
    rw [show f b - b - (f a - a) = a - b by rw [hab]; ring] at h
    linarith [hb a ha, hb b hb']
  have grow : ∀ n : ℕ, ∀ a b : ℂ, R ≤ ‖a‖ → R ≤ ‖b‖ → f a = f b →
      (2 - 2 * e) ^ n * ‖a - b‖ ≤ 2 * (R * e) := by
    intro n
    induction n with
    | zero => intro a b ha hb' hab; simpa using near a b ha hb' hab
    | succ n ih =>
      intro a b ha hb' hab
      have h1 := ih _ _ (le_sq h1R ha) (le_sq h1R hb') (by rw [hf a ha, hf b hb', hab])
      have h2 : ‖a ^ 2 - b ^ 2‖ = ‖a + b‖ * ‖a - b‖ := by rw [← norm_mul]; congr 1; ring
      have h3 : 2 - 2 * e ≤ ‖a + b‖ := by
        have h := norm_sub_norm_le (2 * a) (a - b)
        rw [show 2 * a - (a - b) = a + b by ring, norm_mul] at h
        norm_num at h
        have h6 := near a b ha hb' hab
        nlinarith [mul_nonneg (sub_nonneg.2 h1R) (by linarith : (0 : ℝ) ≤ 1 - e)]
      have h4 : (2 - 2 * e) * ‖a - b‖ ≤ ‖a ^ 2 - b ^ 2‖ := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      have h5 : 0 ≤ 2 - 2 * e := by linarith
      calc (2 - 2 * e) ^ (n + 1) * ‖a - b‖ = (2 - 2 * e) ^ n * ((2 - 2 * e) * ‖a - b‖) := by ring
        _ ≤ (2 - 2 * e) ^ n * ‖a ^ 2 - b ^ 2‖ := by gcongr
        _ ≤ 2 * (R * e) := h1
  intro a ha b hb' hab
  by_contra hne
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (R * e) / ‖a - b‖) (by linarith : (1 : ℝ) < 2 - 2 * e)
  rw [div_lt_iff₀ hpos] at hn
  exact absurd (grow n a b ha hb' hab) (not_le.2 hn)

end

/-- The curve family of `RUBIN55.Curve`, for one `c`, on `|w| ≥ R`. -/
theorem exists_curve {c : ℂ} {R : ℝ} (hR : 1 ≤ R) (hc : ‖c‖ < R ^ 2 / 4) :
    ∃ (K : ℝ) (ψ : ℂ → ℂ), (∀ w : ℂ, R ≤ ‖w‖ → ψ (w ^ 2) = ψ w ^ 2 + c) ∧
      (∀ w : ℂ, R ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖) ∧ ContinuousOn ψ {w | R ≤ ‖w‖} ∧
      DifferentiableOn ℂ ψ {w | R < ‖w‖} ∧ InjOn ψ {w | R ≤ ‖w‖} := by
  have hR0 : 0 < R := by linarith
  obtain ⟨e, h⟩ : ∃ e, Small c e R := by
    have hx : ‖c‖ / R ^ 2 < 1 / 4 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hx0 : 0 ≤ ‖c‖ / R ^ 2 := by positivity
    have hcx : ‖c‖ = R ^ 2 * (‖c‖ / R ^ 2) := by field_simp
    set x := ‖c‖ / R ^ 2
    have h0 : 0 < 1 - 4 * x := by linarith
    have h1 := Real.sq_sqrt h0.le
    have h2 := Real.sqrt_pos.2 h0
    refine ⟨(1 - √(1 - 4 * x)) / 2, hR, by nlinarith, by linarith, ?_⟩
    rw [hcx]; congr 1; nlinarith
  have hfun : ∀ w : ℂ, R ≤ ‖w‖ → w ^ 2 * hl c (w ^ 2) = (w * hl c w) ^ 2 + c := by
    intro w hw
    have hw0 := ne_zero' (h.one.trans hw)
    have h1 := ((it_tendsto' h hw).comp (tendsto_add_atTop_nat 1)).pow 2
    have h2 := (it_tendsto' h (le_sq h.one hw)).sub_const (c / w ^ 2)
    have h3 : hl c w ^ 2 = hl c (w ^ 2) - c / w ^ 2 :=
      tendsto_nhds_unique h1 (h2.congr fun n => (rt_sq _).symm)
    rw [mul_pow, h3]
    field_simp
    ring
  have hbd : ∀ w : ℂ, R ≤ ‖w‖ → ‖w * hl c w - w‖ ≤ R ^ 2 * e / ‖w‖ := by
    intro w hw
    have hw0 : 0 < ‖w‖ := by linarith
    have h1 : ‖hl c w - 1‖ ≤ R ^ 2 / ‖w‖ ^ 2 * e :=
      le_of_tendsto ((it_tendsto' h hw).sub_const 1).norm
        (Eventually.of_forall fun n => it_near h n w hw)
    rw [show w * hl c w - w = w * (hl c w - 1) by ring, norm_mul]
    calc ‖w‖ * ‖hl c w - 1‖ ≤ ‖w‖ * (R ^ 2 / ‖w‖ ^ 2 * e) := by gcongr
      _ = R ^ 2 * e / ‖w‖ := by field_simp
  refine ⟨R ^ 2 * e, fun w => w * hl c w, hfun, hbd, ?_, ?_, ?_⟩
  · exact continuousOn_id.mul
      ((unif_w' h).continuousOn (Frequently.of_forall fun n => it_cont' h n))
  · have hsub : {w : ℂ | R < ‖w‖} ⊆ {w | R ≤ ‖w‖} := fun w (hw : R < ‖w‖) => show R ≤ ‖w‖ from hw.le
    have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
    exact differentiableOn_id.mul
      (((unif_w' h).mono hsub).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun n => it_diff' h n) hopen)
  · refine inj_of_near' hR h.half hfun fun w hw => (hbd w hw).trans ?_
    rw [div_le_iff₀ (hR0.trans_le hw)]
    nlinarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hR0.le h.pos)]

end WidomJulia

#print axioms WidomJulia.exists_curve
