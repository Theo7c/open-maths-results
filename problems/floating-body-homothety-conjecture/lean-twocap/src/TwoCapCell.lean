import TwoCapBounds

/-! Soundness of the bound that `twocap2.js` uses on one sphere cell. -/

open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section
namespace TwoCap
open TStar

/-- first threshold -/
lemma thr1 {l0 lam D0 D τ r c : ℝ} (hl : l0 ≤ lam) (h0 : 0 ≤ D0) (hD : D0 ≤ D) (hDp : 0 < D)
    (h1 : 1 ≤ D0) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hr : r ≤ 1 + τ * (D - 1)) (hc : 0 ≤ c)
    (hin : lam * D ≤ r * c) : l0 * D0 / (1 + τ * (D0 - 1)) ≤ c := by
  have d1 : 0 < 1 + τ * (D0 - 1) := by
    have := mul_nonneg hτ (sub_nonneg.2 h1); linarith
  rw [div_le_iff₀ d1]
  have b1 : l0 * D ≤ (1 + τ * (D - 1)) * c :=
    ((mul_le_mul_of_nonneg_right hl hDp.le).trans hin).trans (mul_le_mul_of_nonneg_right hr hc)
  have b2 : D0 * (1 + τ * (D - 1)) ≤ D * (1 + τ * (D0 - 1)) := by
    linarith [mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 hτ1)]
  have b3 := mul_le_mul_of_nonneg_right b2 hc
  have b4 := mul_le_mul_of_nonneg_left b1 h0
  refine le_of_mul_le_mul_left ?_ hDp
  linarith

lemma ite1 {a cM : ℤ} {A c : ℝ} (P : Prop) [Decidable P] (ha : (a : ℝ) / 1048576 ≤ A)
    (hP : P → A ≤ c) (hc : 1048576 * c ≤ cM) :
    1048576 * (if P then (1 : ℝ) / 2 else 0) ≤ ((if a ≤ cM then 524288 else 0 : ℤ) : ℝ) := by
  by_cases h : P
  · have h1 := ha.trans (hP h)
    rw [div_le_iff₀ (by norm_num)] at h1
    have h2 : (a : ℝ) ≤ cM := by linarith
    rw [ite_eq_left h, ite_eq_left (by exact_mod_cast h2)]; norm_num
  · rw [ite_eq_right h]; split_ifs <;> norm_num

lemma ite2 {b z0 : ℤ} {B z : ℝ} (P : Prop) [Decidable P] (hb : B ≤ (b : ℝ) / 1048576)
    (hP : B ≤ z → P) (hz : (z0 : ℝ) ≤ 1048576 * z) :
    ((if b ≤ z0 then 524288 else 0 : ℤ) : ℝ) ≤ 1048576 * (if P then (1 : ℝ) / 2 else 0) := by
  by_cases h : b ≤ z0
  · have h1 : (b : ℝ) ≤ z0 := by exact_mod_cast h
    have h2 : (b : ℝ) / 1048576 ≤ z := by rw [div_le_iff₀ (by norm_num)]; linarith
    rw [ite_eq_left h, ite_eq_left (hP (hb.trans h2))]; norm_num
  · rw [ite_eq_right h]; split_ifs <;> norm_num

section Main
variable {T : Tables} {z0 z1 x0 x1 : ℤ} {m : ℕ} {l0 l1 D0 D1 t0 t1 t lam D : ℝ} {θ : E3}

/-- The slope bound on shell `l`. -/
lemma slope_sound (h : T.Ok m l0 l1 D0 D1 t0 t1) (hθ : ‖θ‖ = 1)
    (hc : InCell z0 z1 x0 x1 (θ 0) (θ 2)) (hl0 : l0 ≤ lam) (hl1 : lam ≤ l1) (hD0 : D0 ≤ D)
    (hD1 : D ≤ D1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) {l : ℕ} (hl : l < m) {r : ℝ}
    (hr0 : 1 + l * ((D - 1) / m) ≤ r) (hr1 : r ≤ 1 + (l + 1) * ((D - 1) / m)) :
    r ^ 2 * g lam D e3 (uu t) (form T) (r • θ) ≤
      slope T z0 (cUp T z0 z1 x0 x1) (qUp T z0 z1 x0 x1) l / 1048576 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.m_pos
  have hlm : (l : ℝ) + 1 ≤ m := by exact_mod_cast hl
  have hD0g := h.D0_gt
  have hs := sq_sum hθ
  have hxz : θ 0 ^ 2 + θ 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (θ 1)]
  have hcM := cUp_sound h hc hxz ht0 ht1
  have hQ := qUp_sound h.dvd hc
  have hz : 0 ≤ θ 2 := by have := hc.z_nonneg; linarith
  -- the two ends of the shell, in terms of `D0` and `D1`
  set τ0 : ℝ := l / m with hτ0
  set τ1 : ℝ := (l + 1) / m with hτ1
  have p0 : 0 ≤ τ0 := by positivity
  have p1 : 0 ≤ τ1 := by positivity
  have p2 : τ1 ≤ 1 := (div_le_one hm).2 hlm
  have hr0' : 1 + τ0 * (D - 1) ≤ r := le_of_eq_of_le (by rw [hτ0]; ring) hr0
  have hr1' : r ≤ 1 + τ1 * (D - 1) := hr1.trans_eq (by rw [hτ1]; ring)
  have R0 : 1 + τ0 * (D0 - 1) ≤ r := by nlinarith
  have R1 : r ≤ 1 + τ1 * (D1 - 1) := by nlinarith
  have R00 : 1 ≤ 1 + τ0 * (D0 - 1) := by nlinarith
  have hrp : 0 < r := by linarith
  have q0 : (T.r2l[l]! : ℝ) / 1048576 ≤ r ^ 2 :=
    (h.r2l_le l hl).trans (pow_le_pow_left₀ (by linarith) R0 2)
  have q1 : r ^ 2 ≤ (T.r2h[l]! : ℝ) / 1048576 :=
    (pow_le_pow_left₀ hrp.le R1 2).trans (h.le_r2h l hl)
  have key : 1048576 * g lam D e3 (uu t) (form T) (r • θ) ≤
      (((if T.a[l]! ≤ cUp T z0 z1 x0 x1 then 524288 else 0) - (if T.b[l]! ≤ z0 then 524288 else 0)
        + scale (qUp T z0 z1 x0 x1) T.r2l[l]! T.r2h[l]! : ℤ) : ℝ) := by
    have k3 : 1048576 * (r ^ 2 * quad (form T) θ) ≤ scale (qUp T z0 z1 x0 x1) T.r2l[l]! T.r2h[l]! :=
      scale_sound (by rw [quad_form T hθ]; exact hQ) (sq_nonneg r) q0 q1
    have k1 := ite1 (lam * D ≤ r * |dir (θ 0) (θ 2) t|) (h.a_le l hl)
      (thr1 hl0 (by linarith) hD0 (by linarith) hD0g.le p1 p2 hr1' (abs_nonneg _)) hcM
    have k2 := ite2 (lam ≤ r * θ 2) (h.le_b l hl) (fun hb => by
      rw [div_le_iff₀ (by linarith)] at hb
      have := mul_le_mul_of_nonneg_left R0 hz
      linarith) hc.hz0
    have e1 : half (uu t) (lam * D) (r • θ) = _ := half_eq _ _ _ hrp.le _
    have e2 : half e3 lam (r • θ) = _ := half_eq _ _ _ hrp.le _
    rw [inner_uu] at e1
    rw [inner_e3, abs_of_nonneg hz] at e2
    unfold g
    rw [quad_smul, e1, e2, Int.cast_add, Int.cast_sub]
    linarith
  have := scale_sound key (sq_nonneg r) q0 q1
  rw [le_div_iff₀ (by norm_num)]
  unfold slope
  linarith

/-- **Cell bound.** For every parameter in the cell and every unit `θ` in the sphere cell, the integral
in (T*) up to any allowed `p` is at most `(D-1)/m · best/S`, `best` the integer of the program. -/
theorem cell_bound (h : T.Ok m l0 l1 D0 D1 t0 t1) (hθ : ‖θ‖ = 1)
    (hc : InCell z0 z1 x0 x1 (θ 0) (θ 2)) (hl0 : l0 ≤ lam) (hl1 : lam ≤ l1) (hD0 : D0 ≤ D)
    (hD1 : D ≤ D1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    ∀ p ∈ allowed D e3 (uu t) θ,
      Phi lam D e3 (uu t) (form T) θ p ≤ (D - 1) / m * (best T m z0 z1 x0 x1 / 1048576) := by
  intro p hp
  have hm : (0 : ℝ) < m := by exact_mod_cast h.m_pos
  have hD0g := h.D0_gt
  have hDg : 1 < D := by linarith
  set w : ℝ := (D - 1) / m with hw
  have hw0 : 0 ≤ w := div_nonneg (by linarith) hm.le
  have hmw : m * w = D - 1 := by rw [hw]; field_simp
  have hu1 : |⟪θ, uu t⟫| ≤ 1 := by
    simpa [norm_uu, hθ] using abs_real_inner_le_norm θ (uu t)
  have hG : Grows (Phi lam D e3 (uu t) (form T) θ) w
      (slope T z0 (cUp T z0 z1 x0 x1) (qUp T z0 z1 x0 x1)) m := by
    intro l hl a b ha hab hb
    have hint : ∀ a b, IntervalIntegrable
        (fun r => r ^ 2 * g lam D e3 (uu t) (form T) (r • θ)) volume a b := fun a b =>
      ((by fun_prop : Continuous fun r : ℝ =>
        r ^ 2 * (1 / 2 + r ^ 2 * |quad (form T) θ|)).intervalIntegrable a b).mono_fun
        (measurable_integrand θ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => (g_bound θ r).trans (le_abs_self _))
    have e : Phi lam D e3 (uu t) (form T) θ b = Phi lam D e3 (uu t) (form T) θ a +
        ∫ r in a..b, r ^ 2 * g lam D e3 (uu t) (form T) (r • θ) := by
      unfold Phi; rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    rw [e]
    refine add_le_add le_rfl ?_
    refine (intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const
      fun r hr => slope_sound h hθ hc hl0 hl1 hD0 hD1 ht0 ht1 hl (ha.trans hr.1)
        (hr.2.trans hb)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hls := reach_le T z0 m 0
  rw [zero_add] at hls
  have hout : ∀ l < m, below (cLow T z0 z1 x0 x1) T.cs[l]! = false →
      1 + (l + 1 : ℕ) * w ≤ rhoC D |⟪θ, uu t⟫| := by
    intro l hl hb
    rcases hcs : T.cs[l]! with _ | c
    · rw [hcs] at hb; simp [below] at hb
    · rw [hcs] at hb
      simp only [below, decide_eq_false_iff_not, not_lt] at hb
      obtain ⟨c1, c2⟩ := h.cs_ok l hl c hcs
      have hlow := cLow_sound h hc ht0 ht1
      have hb' : (c : ℝ) ≤ cLow T z0 z1 x0 x1 := by exact_mod_cast hb
      have hτ : (0 : ℝ) ≤ (l + 1) / m := by positivity
      refine le_rhoC hD0g hD0 c1 ?_ hu1 ?_ ?_ c2
      · rw [inner_uu]; linarith
      · have : ((l + 1 : ℕ) : ℝ) * w = (l + 1) / m * (D - 1) := by rw [hw]; push_cast; ring
        rw [this]; nlinarith
      · nlinarith
  have hend : p ≤ 1 + ((0 + reach T z0 m 0 : ℕ) : ℝ) * w := by
    rw [zero_add]
    rcases reach_stop T z0 m 0 with e | e
    · rw [e, zero_add, hmw]; linarith [hp.2.1]
    · by_cases hlt : reach T z0 m 0 < m
      · by_contra hcon
        push Not at hcon
        generalize reach T z0 m 0 = n at *
        have a1 := h.rl_le n hlt
        have a2 : (1048576 : ℝ) * 1048576 < z0 * T.rl[n]! := by exact_mod_cast e
        have a3 : (0 : ℝ) ≤ z0 := by exact_mod_cast hc.z0_nonneg
        have a4 := hc.hz0
        have a5 : 1 + (n : ℝ) / m * (D0 - 1) ≤ p := by
          have : (n : ℝ) * w = n / m * (D - 1) := by rw [hw]; ring
          have : (0 : ℝ) ≤ n / m := by positivity
          nlinarith
        have a6 : (T.rl[n]! : ℝ) ≤ 1048576 * p := by
          rw [div_le_iff₀ (by norm_num)] at a1; linarith
        have a7 := hp.2.2
        rw [inner_e3] at a7
        have a8 : p * θ 2 ≤ 1 :=
          (mul_le_mul_of_nonneg_left (le_abs_self _) (by
            have : (0 : ℝ) ≤ n / m := by positivity
            nlinarith)).trans a7
        have a9 : (z0 : ℝ) * T.rl[n]! ≤ z0 * (1048576 * p) := mul_le_mul_of_nonneg_left a6 a3
        have a10 : (z0 : ℝ) * (1048576 * p) ≤ (1048576 * θ 2) * (1048576 * p) :=
          mul_le_mul_of_nonneg_right a4 (by
            have : (0 : ℝ) ≤ n / m := by positivity
            nlinarith)
        nlinarith
      · rw [show reach T z0 m 0 = m by omega, hmw]; linarith [hp.2.1]
  exact loopC_sound hw0 hG hout _ 0 0 (by omega) (by simp [Phi])
    (by simpa using one_le_rhoC hDg hu1) p hp.1 hend

end Main

end TwoCap

#print axioms TwoCap.cell_bound
