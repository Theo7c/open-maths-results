import WidomJulia.Cardioid
import WidomJulia.QuadCurve
import RUBIN55.FirstOrder

/-! The exterior map of the Julia set of `z² + c` on all of `|w| > 1`, when the critical orbit is
bounded. It starts on `|w| > 2` and is extended by square roots. Its Laurent coefficients are
polynomials in `c`. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

/-- The exterior map on `|w| > ρ`. -/
structure Near (c : ℂ) (ρ : ℝ) (ψ : ℂ → ℂ) : Prop where
  one : 1 ≤ ρ
  eq : ∀ w : ℂ, ρ < ‖w‖ → ψ (w ^ 2) = ψ w ^ 2 + c
  diff : DifferentiableOn ℂ ψ {w | ρ < ‖w‖}
  inj : InjOn ψ {w | ρ < ‖w‖}
  lim : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)

lemma lt_inv_norm {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < ρ⁻¹) : ρ < ‖z⁻¹‖ := by
  rw [norm_inv]; exact (lt_inv_comm₀ hρ (norm_pos_iff.2 hz)).2 h

lemma inv_norm_lt {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (h : ρ < ‖w‖) : ‖w⁻¹‖ < ρ⁻¹ := by
  rw [norm_inv]; exact inv_strictAnti₀ hρ h

/-- `z ψ(1/z)` is holomorphic at `0`. -/
lemma HH_diff' {ρ : ℝ} (hρ : 0 < ρ) {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ {w | ρ < ‖w‖})
    (ht : Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0)) :
    DifferentiableOn ℂ (RUBIN55.HH ψ) (ball 0 ρ⁻¹) := by
  have hr : 0 < ρ⁻¹ := inv_pos.2 hρ
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds (0 : ℂ) hr)]
  constructor
  · intro z hz
    have hz0 : z ≠ 0 := hz.2
    have h2 : DifferentiableAt ℂ (fun z => ψ z⁻¹) z :=
      DifferentiableAt.comp z (hd.differentiableAt ((isOpen_ext ρ).mem_nhds
        (lt_inv_norm hρ hz0 (by simpa using hz.1)))) (differentiableAt_inv hz0)
    refine ((differentiableAt_id.mul h2).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
    have hy' : y ≠ 0 := hy
    simp [RUBIN55.HH, hy']
  · have h0 : Tendsto (fun z : ℂ => z * (ψ z⁻¹ - z⁻¹) + 1) (𝓝[≠] 0) (𝓝 1) := by
      have h1 := (ht.comp tendsto_inv₀_nhdsNE_zero)
      have h2 : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (h2.mul h1).add_const 1
    rw [continuousAt_iff_punctured_nhds]
    have h1 : RUBIN55.HH ψ 0 = 1 := by simp [RUBIN55.HH]
    rw [h1]
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp only [RUBIN55.HH, hz0, ite_false]; field_simp; ring

/-- Two holomorphic functions with equal squares that agree at `0`. -/
lemma eqOn_of_sq {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r)) (h : ∀ z ∈ ball (0 : ℂ) r, f z ^ 2 = g z ^ 2)
    (h0 : f 0 = g 0) (hne : g 0 ≠ 0) : EqOn f g (ball 0 r) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  refine (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected h00 ?_
  have hc : ContinuousAt (fun z => f z + g z) 0 :=
    ((hf.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt).add
      (hg.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  have hs : f 0 + g 0 ≠ 0 := by rw [h0, ← two_mul]; exact mul_ne_zero two_ne_zero hne
  filter_upwards [hc.eventually_ne hs, isOpen_ball.mem_nhds h00] with z hz hzb
  have : (f z - g z) * (f z + g z) = 0 := by linear_combination h z hzb
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hz)

namespace Near
variable {c : ℂ} {ρ : ℝ} {ψ : ℂ → ℂ}

lemma HH_sq (h : Near c ρ ψ) {z : ℂ} (hz : ‖z‖ < ρ⁻¹) :
    RUBIN55.HH ψ z ^ 2 = RUBIN55.HH ψ (z ^ 2) - c * z ^ 2 := by
  by_cases h0 : z = 0
  · simp [RUBIN55.HH, h0]
  · have h2 : z ^ 2 ≠ 0 := pow_ne_zero _ h0
    simp only [RUBIN55.HH, h0, h2, ite_false]
    rw [← inv_pow, h.eq _ (lt_inv_norm (by linarith [h.one]) h0 hz)]; ring

lemma not_filled (h : Near c ρ ψ) {w : ℂ} (hw : ρ < ‖w‖) : ψ w ∉ filled (quad c) := by
  intro hbd
  have h1 := h.one
  have hw1 : 1 < ‖w‖ := h1.trans_lt hw
  have hit : ∀ n : ℕ, (fun x => (quad c).eval x)^[n] (ψ w) = ψ (w ^ 2 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : ρ < ‖w ^ 2 ^ n‖ := by
        rw [norm_pow]; exact hw.trans_le (le_self_pow₀ hw1.le (by positivity))
      rw [Function.iterate_succ_apply', ih, quad_eval, ← h.eq _ this, ← pow_mul, pow_succ]
  obtain ⟨C, hC⟩ := mem_filled_iff.1 hbd
  obtain ⟨R, -, hR⟩ := exists_near h.lim
  have ht : Tendsto (fun n : ℕ => ‖w‖ ^ 2 ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hw1).comp
      (_root_.tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (max R (C + 1))).exists
  have h2 := hC n
  rw [hit] at h2
  have h3 := hR (w ^ 2 ^ n) (by rw [norm_pow]; exact (le_max_left _ _).trans hn.le)
  have h4 := norm_sub_norm_le (w ^ 2 ^ n) (ψ (w ^ 2 ^ n))
  rw [norm_sub_rev, norm_pow] at h4
  linarith [le_max_right R (C + 1)]

/-- One square root: from `|w| > ρ²` to `|w| > ρ`. -/
lemma gain (hρ : 1 ≤ ρ) (h : Near c (ρ ^ 2) ψ) (h0 : (0 : ℂ) ∈ filled (quad c)) :
    ∃ φ, Near c ρ φ := by
  have hρ0 : 0 < ρ ^ 2 := by positivity
  have hr : 0 < (ρ ^ 2)⁻¹ := inv_pos.2 hρ0
  have hr1 : (ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.one
  have hH := HH_diff' hρ0 h.diff h.lim
  have hc : c ∈ filled (quad c) := by
    have := eval_mem_filled.2 h0
    rwa [quad_eval, zero_pow two_ne_zero, zero_add] at this
  have hne : ∀ u ∈ ball (0 : ℂ) (ρ ^ 2)⁻¹, RUBIN55.HH ψ u - c * u ≠ 0 := by
    intro u hu hz
    by_cases hu0 : u = 0
    · simp [RUBIN55.HH, hu0] at hz
    · simp only [RUBIN55.HH, hu0, ite_false] at hz
      have h1 : u * (ψ u⁻¹ - c) = 0 := by linear_combination hz
      have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu0)
      exact h.not_filled (lt_inv_norm hρ0 hu0 (by simpa using hu)) (h2 ▸ hc)
  obtain ⟨s, hs, hs0, hsq⟩ := exists_sqrt (f := fun u => RUBIN55.HH ψ u - c * u) hr
    (hH.sub ((differentiableOn_const c).mul differentiableOn_id)) hne (s0 := 1)
    (by simp [RUBIN55.HH])
  have hnorm : ∀ w : ℂ, ρ < ‖w‖ → ρ ^ 2 < ‖w ^ 2‖ := fun w hw => by
    rw [norm_pow]; exact pow_lt_pow_left₀ hw (by linarith) two_ne_zero
  have hball : ∀ w : ℂ, ρ < ‖w‖ → (w ^ 2)⁻¹ ∈ ball (0 : ℂ) (ρ ^ 2)⁻¹ := fun w hw => by
    rw [mem_ball_zero_iff]; exact inv_norm_lt hρ0 (hnorm w hw)
  have hw0 : ∀ w : ℂ, ρ < ‖w‖ → w ≠ 0 := fun w hw => norm_pos_iff.1 (by linarith)
  have hsquare : ∀ w : ℂ, ρ < ‖w‖ → (w * s (w ^ 2)⁻¹) ^ 2 = ψ (w ^ 2) - c := fun w hw => by
    have h1 := hw0 w hw
    have h2 : w ^ 2 ≠ 0 := pow_ne_zero 2 h1
    rw [mul_pow, hsq _ (hball w hw)]
    simp only [RUBIN55.HH, inv_eq_zero, h2, ite_false, inv_inv]
    field_simp
  have hsqball : ∀ u ∈ ball (0 : ℂ) (ρ ^ 2)⁻¹, u ^ 2 ∈ ball (0 : ℂ) (ρ ^ 2)⁻¹ := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_pow]; nlinarith [norm_nonneg u]
  have hagree : ∀ w : ℂ, ρ ^ 2 < ‖w‖ → w * s (w ^ 2)⁻¹ = ψ w := fun w hw => by
    have hE := eqOn_of_sq hr hH (g := fun u => s (u ^ 2))
      (hs.comp (differentiable_pow 2).differentiableOn hsqball)
      (fun u hu => by
        rw [h.HH_sq (by simpa using hu), hsq _ (hsqball u hu)])
      (by simp [RUBIN55.HH, hs0]) (by simp [hs0])
    have hwn : w ≠ 0 := norm_pos_iff.1 (hρ0.trans hw)
    have h1 := hE (show w⁻¹ ∈ ball (0 : ℂ) (ρ ^ 2)⁻¹ by
      rw [mem_ball_zero_iff]; exact inv_norm_lt hρ0 hw)
    simp only [RUBIN55.HH, inv_eq_zero, hwn, ite_false, inv_inv, inv_pow] at h1
    rw [← h1]; field_simp
  refine ⟨fun w => w * s (w ^ 2)⁻¹, hρ, ?_, ?_, ?_, ?_⟩
  · intro w hw
    try simp only
    rw [hagree _ (hnorm w hw), hsquare w hw]; ring
  · intro w hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w ^ 2)⁻¹) w :=
      (differentiableAt_pow 2).inv (pow_ne_zero 2 (hw0 w hw))
    have h2 : DifferentiableAt ℂ (fun w : ℂ => s (w ^ 2)⁻¹) w :=
      DifferentiableAt.comp w (hs.differentiableAt (isOpen_ball.mem_nhds (hball w hw))) h1
    exact (differentiableAt_id.mul h2).differentiableWithinAt
  · intro a ha b hb hab
    simp only at hab
    have h1 : ψ (a ^ 2) = ψ (b ^ 2) := by
      have := hsquare a ha
      rw [hab, hsquare b hb] at this
      exact (sub_left_injective this).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.inj (hnorm a ha) (hnorm b hb) h1) with h2 | h2
    · exact h2
    · exfalso
      have h3 : b * s (b ^ 2)⁻¹ = 0 := by
        rw [h2, neg_sq] at hab
        linear_combination (-1 / 2 : ℂ) * hab
      have h4 := hsquare b hb
      rw [h3, zero_pow two_ne_zero] at h4
      exact h.not_filled (hnorm b hb) (sub_eq_zero.1 h4.symm ▸ hc)
  · refine h.lim.congr' ?_
    have : ∀ᶠ w : ℂ in cobounded ℂ, ρ ^ 2 < ‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop _
    filter_upwards [this] with w hw
    simp only [hagree w hw]

lemma mono {σ : ℝ} (h : Near c ρ ψ) (hσ : ρ ≤ σ) : Near c σ ψ where
  one := h.one.trans hσ
  eq := fun w hw => h.eq w (hσ.trans_lt hw)
  diff := h.diff.mono fun w (hw : σ < ‖w‖) => hσ.trans_lt hw
  inj := h.inj.mono fun w (hw : σ < ‖w‖) => hσ.trans_lt hw
  lim := h.lim

/-- The exterior map exists on `|w| > ρ` for every `ρ > 1`. -/
lemma exists_near_of_gt (hc : ‖c‖ < 1) (h0 : (0 : ℂ) ∈ filled (quad c)) (hρ : 1 < ρ) :
    ∃ φ, Near c ρ φ := by
  have key : ∀ n : ℕ, ∀ ρ : ℝ, 1 ≤ ρ → 2 ≤ ρ ^ 2 ^ n → ∃ φ, Near c ρ φ := by
    intro n
    induction n with
    | zero =>
      intro ρ _ h2
      obtain ⟨K, ψ, h1, hb, -, hd, hi⟩ := exists_curve (c := c) (R := 2) (by norm_num) (by linarith)
      have hN : Near c 2 ψ := by
        refine ⟨by norm_num, fun w hw => h1 w hw.le, hd,
          hi.mono fun w (hw : 2 < ‖w‖) => show 2 ≤ ‖w‖ from hw.le, ?_⟩
        have h3 : Tendsto (fun w : ℂ => K / ‖w‖) (cobounded ℂ) (𝓝 0) :=
          tendsto_norm_cobounded_atTop.const_div_atTop _
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 2] with w hw using hb w hw
      exact ⟨ψ, hN.mono (by simpa using h2)⟩
    | succ n ih =>
      intro ρ h1 h2
      obtain ⟨ψ, h⟩ := ih (ρ ^ 2) (one_le_pow₀ h1) (by rwa [← pow_mul, ← pow_succ'])
      exact h.gain h1 h0
  have ht : Tendsto (fun n : ℕ => ρ ^ 2 ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ).comp
      (_root_.tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop 2).exists
  exact key n ρ hρ.le hn

end Near

/-! ### Coefficients -/

/-- Taylor coefficients of `z ψ(1/z)`, as polynomials in `c`. -/
noncomputable def tt : ℕ → ℂ[X]
  | 0 => 1
  | k + 1 => C (1 / 2) * ((if Even (k + 1) then tt ((k + 1) / 2) else 0)
      - (if k + 1 = 2 then X else 0) - ∑ i : Fin k, tt (i + 1) * tt (k - i))
  termination_by k => k
  decreasing_by all_goals omega

/-- The same coefficients as numbers. -/
noncomputable def tn (c : ℂ) (k : ℕ) : ℂ := (tt k).eval c

/-- The recursion that the functional equation gives. -/
def Rec (c : ℂ) (a : ℕ → ℂ) : Prop :=
  a 0 = 1 ∧ ∀ k, PowerSeries.coeff k (PowerSeries.mk a ^ 2)
    = (if Even k then a (k / 2) else 0) - if k = 2 then c else 0

lemma coeff_sq {a : ℕ → ℂ} (h0 : a 0 = 1) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.mk a ^ 2)
      = 2 * a (k + 1) + ∑ i ∈ Finset.range k, a (i + 1) * a (k - i) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [PowerSeries.coeff_mk, Nat.sub_self, Nat.sub_zero, h0, Nat.succ_sub_succ]
  ring

lemma rec_tn (c : ℂ) : Rec c (tn c) := by
  have h0 : tn c 0 = 1 := by simp [tn, tt]
  refine ⟨h0, fun k => ?_⟩
  cases k with
  | zero => simp [sq, PowerSeries.coeff_mul, h0]
  | succ k =>
    rw [coeff_sq h0]
    have e : tn c (k + 1) = 1 / 2 * ((if Even (k + 1) then tn c ((k + 1) / 2) else 0)
        - (if k + 1 = 2 then c else 0) - ∑ i ∈ Finset.range k, tn c (i + 1) * tn c (k - i)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => tn c (i + 1) * tn c (k - i)) k]
      simp only [tn]
      rw [tt]
      simp only [eval_mul, eval_sub, eval_C, eval_finsetSum]
      congr 3 <;> split_ifs <;> simp
    rw [e]; ring

lemma Rec.unique {c : ℂ} {a b : ℕ → ℂ} (ha : Rec c a) (hb : Rec c b) (k : ℕ) : a k = b k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [ha.1, hb.1]
    | succ k =>
      have h1 := ha.2 (k + 1)
      have h2 := hb.2 (k + 1)
      rw [coeff_sq ha.1] at h1
      rw [coeff_sq hb.1] at h2
      have e1 : ∑ i ∈ Finset.range k, a (i + 1) * a (k - i)
          = ∑ i ∈ Finset.range k, b (i + 1) * b (k - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.1 hi
        rw [ih (i + 1) (by omega), ih (k - i) (by omega)]
      have e2 : a ((k + 1) / 2) = b ((k + 1) / 2) := ih _ (by omega)
      rw [e1, e2, ← h2] at h1
      linear_combination h1 / 2

/-- Coefficients of a power series are determined by its values near `0`. -/
lemma coef_unique' {a b : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k => a k * z ^ k) (f z))
    (hb : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k => b k * z ^ k) (f z)) (k : ℕ) : a k = b k := by
  have h : HasFPowerSeriesAt (0 : ℂ → ℂ)
      (FormalMultilinearSeries.ofScalars ℂ fun k => a k - b k) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    have hz1 : ‖z‖ < r := by simpa using hz
    have h1 := (ha z hz1).sub (hb z hz1)
    rw [sub_self] at h1
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, Pi.zero_apply]
    convert h1 using 2
    ring
  have h2 : (FormalMultilinearSeries.ofScalars ℂ fun k => a k - b k).coeff k = 0 := by
    rw [h.eq_zero]; simp [FormalMultilinearSeries.coeff]
  rw [FormalMultilinearSeries.coeff_ofScalars] at h2
  exact sub_eq_zero.1 h2

lemma Near.hasSum {c : ℂ} {ρ : ℝ} {ψ : ℂ → ℂ} (h : Near c ρ ψ) {z : ℂ} (hz : ‖z‖ < ρ⁻¹) :
    HasSum (fun k => tn c k * z ^ k) (RUBIN55.HH ψ z) := by
  have h1 := h.one
  have hρ0 : 0 < ρ := by linarith
  have hr : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hr1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hs : ∀ z : ℂ, ‖z‖ < ρ⁻¹ → HasSum (fun k => RUBIN55.tc ψ k * z ^ k) (RUBIN55.HH ψ z) := by
    intro z hz
    have h := Complex.hasSum_taylorSeries_on_ball (HH_diff' hρ0 h.diff h.lim) (z := z)
      (by simpa using hz)
    convert h using 2
    simp only [RUBIN55.tc, sub_zero, smul_eq_mul]; ring
  have hrec : Rec c (RUBIN55.tc ψ) := by
    refine ⟨RUBIN55.tc_zero, fun k => ?_⟩
    refine coef_unique' (a := fun k => PowerSeries.coeff k (PowerSeries.mk (RUBIN55.tc ψ) ^ 2)) (f := fun z => RUBIN55.HH ψ z ^ 2) hr
      (b := fun k => (if Even k then RUBIN55.tc ψ (k / 2) else 0) - if k = 2 then c else 0)
      (fun z hz => ?_) (fun z hz => ?_) k
    · exact RUBIN55.hasSum_coeff_pow (A := PowerSeries.mk (RUBIN55.tc ψ)) (by simpa using hs z hz) 2
    · have hz2 : ‖z ^ 2‖ < ρ⁻¹ := by
        rw [norm_pow]; nlinarith [norm_nonneg z]
      have h1 : HasSum (fun k => (if Even k then RUBIN55.tc ψ (k / 2) else 0) * z ^ k)
          (RUBIN55.HH ψ (z ^ 2)) := by
        have hinj : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
        rw [← hinj.hasSum_iff]
        · convert hs _ hz2 using 2 with k
          simp [pow_mul]
        · intro x hx
          have : ¬ Even x := fun ⟨r, hr⟩ => hx ⟨r, by simp; omega⟩
          simp [this]
      have h2 : HasSum (fun k => (if k = 2 then c else 0) * z ^ k) (c * z ^ 2) := by
        convert hasSum_ite_eq (2 : ℕ) (c * z ^ 2) using 2 with k
        by_cases hk : k = 2 <;> simp [hk]
      simp only [h.HH_sq hz]
      convert h1.sub h2 using 2 with k
      ring
  convert hs z hz using 3 with k
  exact (rec_tn c).unique hrec k

/-- The exterior map, as one series. -/
noncomputable def psi (c w : ℂ) : ℂ := w * ∑' k, tn c k * w⁻¹ ^ k

lemma Near.eq_psi {c : ℂ} {ρ : ℝ} {ψ : ℂ → ℂ} (h : Near c ρ ψ) {w : ℂ} (hw : ρ < ‖w‖) :
    psi c w = ψ w := by
  have hρ0 : 0 < ρ := by linarith [h.one]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [psi, (h.hasSum (inv_norm_lt hρ0 hw)).tsum_eq]
  simp only [RUBIN55.HH, inv_eq_zero, hw0, ite_false, inv_inv]; field_simp

/-- The exterior map on all of `|w| > 1`. -/
theorem near_psi {c : ℂ} (hc : ‖c‖ < 1) (h0 : (0 : ℂ) ∈ filled (quad c)) : Near c 1 (psi c) := by
  have hN : ∀ ρ : ℝ, 1 < ρ → ∃ φ, Near c ρ φ := fun ρ hρ => Near.exists_near_of_gt hc h0 hρ
  refine ⟨le_rfl, fun w hw => ?_, fun w hw => ?_, fun a ha b hb hab => ?_, ?_⟩
  · obtain ⟨ρ, h1, h2⟩ := exists_between hw
    obtain ⟨φ, h⟩ := hN ρ h1
    have h3 : ρ < ‖w ^ 2‖ := by rw [norm_pow]; nlinarith
    rw [h.eq_psi h3, h.eq_psi h2, h.eq w h2]
  · obtain ⟨ρ, h1, h2⟩ := exists_between (show 1 < ‖w‖ from hw)
    obtain ⟨φ, h⟩ := hN ρ h1
    have hnb := (isOpen_ext ρ).mem_nhds h2
    refine ((h.diff.differentiableAt hnb).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hnb] with v hv using h.eq_psi hv
  · obtain ⟨ρ, h1, h2⟩ := exists_between (lt_min (show 1 < ‖a‖ from ha) (show 1 < ‖b‖ from hb))
    obtain ⟨φ, h⟩ := hN ρ h1
    have ha2 := h2.trans_le (min_le_left _ _)
    have hb2 := h2.trans_le (min_le_right _ _)
    rw [h.eq_psi ha2, h.eq_psi hb2] at hab
    exact h.inj ha2 hb2 hab
  · obtain ⟨φ, h⟩ := hN 2 (by norm_num)
    refine h.lim.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 2] with w hw
    rw [h.eq_psi hw]

lemma psi_hasSum {c : ℂ} (h : Near c 1 (psi c)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => tn c k * z ^ k) (RUBIN55.HH (psi c) z) := h.hasSum (by simpa using hz)

end WidomJulia

#print axioms WidomJulia.near_psi
