import Mathlib

/-! Real-variable inequalities. Throughout `a + e = 1`, `A = a^s`, `r = s + 1`. -/

namespace TSALLIS

open Real

variable {a e s x : ℝ}

/-- The case `0 < s ≤ 1`. -/
lemma sc_small (ha : 0 < a) (he : 0 ≤ e) (hae : a + e = 1) (hs : 0 < s) (hs1 : s ≤ 1) (hx : 0 ≤ x)
    (hxa : x ≤ a) :
    x * (x + e) ^ s ≤ a * ((1 - a ^ (s + 1)) + (x ^ (s + 1) - e * (a ^ s - x ^ s))) := by
  have ha1 : a ≤ 1 := by linarith
  have hA1 : a ^ s ≤ 1 := rpow_le_one ha.le ha1 hs.le
  have hA0 : 0 < a ^ s := rpow_pos_of_pos ha s
  have ea : a ^ (s + 1) = a ^ s * a := by rw [rpow_add_of_nonneg ha.le hs.le zero_le_one, rpow_one]
  have ex : x ^ (s + 1) = x ^ s * x := by rw [rpow_add_of_nonneg hx hs.le zero_le_one, rpow_one]
  have hR : a * ((1 - a ^ (s + 1)) + (x ^ (s + 1) - e * (a ^ s - x ^ s)))
      = a * (1 - a ^ s + x ^ s * (x + e)) := by
    rw [ea, ex]; have : e = 1 - a := by linarith
    rw [this]; ring
  rw [hR]
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, zero_rpow hs.ne']
    have := mul_nonneg ha.le (sub_nonneg.2 hA1); simpa using this
  set y := x / a with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := (div_le_one ha).2 hxa
  have hxy : x = a * y := by rw [hy]; field_simp
  set q := x + e with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by linarith
  have hyq : y ≤ q := by
    have : q - y = e * (1 - y) := by rw [hq, hxy]; have : a = 1 - e := by linarith
                                     rw [this]; ring
    have := mul_nonneg he (sub_nonneg.2 hy1); linarith
  have hys : y ^ s ≤ 1 := rpow_le_one hy0.le hy1 hs.le
  have hys0 : 0 < y ^ s := rpow_pos_of_pos hy0 s
  have hqs0 : 0 < q ^ s := rpow_pos_of_pos hq0 s
  have k : y * q ^ s ≤ y ^ s * q := by
    have h1 : (y / q) ^ (1 : ℝ) ≤ (y / q) ^ s :=
      rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hq0).2 hyq) hs1
    rw [rpow_one, div_rpow hy0.le hq0.le, div_le_div_iff₀ hq0 hqs0] at h1
    exact h1
  have hxs : x ^ s = a ^ s * y ^ s := by rw [hxy, mul_rpow ha.le hy0.le]
  have h2 : y ^ s * q ≤ 1 := by nlinarith
  calc x * q ^ s = a * (y * q ^ s) := by rw [hxy]; ring
    _ ≤ a * (y ^ s * q) := mul_le_mul_of_nonneg_left k ha.le
    _ ≤ a * (1 - a ^ s + x ^ s * q) := by
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      rw [hxs]; nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 h2)]

lemma pow_succ' (ha : 0 ≤ a) (hs : 0 ≤ s) : a ^ (s + 1) = a ^ s * a := by
  rw [rpow_add_of_nonneg ha hs zero_le_one, rpow_one]

/-- `1 - a^s ≥ s e a^s` for `s ≥ 1`. -/
lemma sc_gap (ha : 0 < a) (he : 0 ≤ e) (hae : a + e = 1) (hs : 1 ≤ s) :
    s * e * a ^ s ≤ 1 - a ^ s := by
  have h := one_add_mul_self_le_rpow_one_add (s := e / a) (by have := div_nonneg he ha.le; linarith) hs
  have h1 : 1 + e / a = a⁻¹ := by field_simp; linarith
  rw [h1, inv_rpow ha.le] at h
  have hA0 : 0 < a ^ s := rpow_pos_of_pos ha s
  have h2 : e ≤ e / a := by rw [le_div_iff₀ ha]; nlinarith
  have h3 : 1 + s * e ≤ (a ^ s)⁻¹ := by nlinarith
  have := mul_le_mul_of_nonneg_right h3 hA0.le
  rw [inv_mul_cancel₀ hA0.ne'] at this; linarith

/-- Reduction of (V) at a spectral point. -/
lemma sc_red (ha : 0 < a) (he : 0 ≤ e) (hae : a + e = 1) (hs : 1 ≤ s) {K X u : ℝ}
    (hu1 : u ≤ 1) (hu : x ≤ u * a) (h : a * K ≤ s * a ^ s * (1 - u) * a + a * a ^ s - X) :
    (1 - a ^ s) * x + X ≤ a * ((1 - a ^ (s + 1)) + (X - e * K)) := by
  have h1 := sc_gap ha he hae hs
  rw [pow_succ' ha.le (by linarith)]
  have hA0 : 0 < a ^ s := rpow_pos_of_pos ha s
  set A := a ^ s
  have hA1 : 0 ≤ 1 - A := le_trans (by positivity) h1
  have h2 : (1 - A) * ((1 - u) * a) ≤ (1 - A) * (a - x) :=
    mul_le_mul_of_nonneg_left (by linarith) hA1
  have h3 : a = 1 - e := by linarith
  have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.2 hu1) ha.le)
  have h5 := mul_le_mul_of_nonneg_left h he
  have e1 : a * ((1 - A * a) + (X - e * K)) - ((1 - A) * x + X)
      = (1 - A) * (a - x) + e * (a * A) - e * X - e * (a * K) := by rw [h3]; ring
  nlinarith

/-- Case 2(a): the power of `b` is dropped. -/
lemma sc_2a (ha : 0 < a) (he : 0 ≤ e) (hae : a + e = 1) (hs : 1 ≤ s) {X q : ℝ}
    (hx : x ≤ 2 / 3 * a) (hX : X ≤ q * (a ^ s * a)) (hq : q ≤ e * (s / 3 + 1)) :
    (1 - a ^ s) * x + X ≤ a * ((1 - a ^ (s + 1)) + 0) := by
  have h1 := sc_gap ha he hae hs
  rw [pow_succ' ha.le (by linarith)]
  have hA0 : 0 < a ^ s := rpow_pos_of_pos ha s
  set A := a ^ s
  have hA1 : 0 ≤ 1 - A := le_trans (by positivity) h1
  have h3 : a = 1 - e := by linarith
  have h2 : (1 - A) * (1 / 3 * a) ≤ (1 - A) * (a - x) :=
    mul_le_mul_of_nonneg_left (by linarith) hA1
  have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 / 3 * a by positivity)
  have h5 := mul_le_mul_of_nonneg_right hq (show 0 ≤ A * a by positivity)
  have e1 : a * ((1 - A * a) + 0) - ((1 - A) * x + X)
      = (1 - A) * (a - x) + e * (a * A) - X := by rw [h3]; ring
  nlinarith

lemma pow_le_of (ha : 0 ≤ a) (hx : 0 ≤ x) {c p : ℝ} (hc : 0 ≤ c) (h : x ≤ c * a) (hp : 0 ≤ p) :
    x ^ p ≤ c ^ p * a ^ p := by
  rw [← mul_rpow hc ha]; exact rpow_le_rpow hx h hp

/-- Tangent line of `x^p` at `a`. -/
lemma tangent (ha : 0 < a) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    a ^ s * a + (s + 1) * a ^ s * (x - a) ≤ x ^ (s + 1) := by
  have h := one_add_mul_self_le_rpow_one_add (s := x / a - 1)
    (by have := div_nonneg hx ha.le; linarith) (show (1 : ℝ) ≤ s + 1 by linarith)
  have hp : 0 < a ^ (s + 1) := rpow_pos_of_pos ha _
  rw [show 1 + (x / a - 1) = x / a by ring, div_rpow hx ha.le, le_div_iff₀ hp,
    pow_succ' ha.le hs] at h
  convert h using 1
  field_simp

/-- `r a^r > 1` keeps `e/a` small: `(e/a)(8√r - 3) ≤ 6`. -/
lemma eta_bd (ha : 0 < a) (he : 0 ≤ e) (hae : a + e = 1) {r : ℝ} (hr : 1 ≤ r) (h : 1 < r * a ^ r) :
    e / a * (8 * √r - 3) ≤ 6 := by
  set η := e / a with hη
  have hη0 : 0 ≤ η := by positivity
  have h1 : 1 + η = a⁻¹ := by rw [hη]; field_simp; linarith
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < √r := sqrt_pos.2 hr0
  have hxx : √r * √r = r := mul_self_sqrt hr0.le
  have hp : 0 < a ^ r := rpow_pos_of_pos ha r
  have l1 : r * log (1 + η) ≤ log r := by
    rw [h1, log_inv]
    have := log_pos h
    rw [log_mul hr0.ne' hp.ne', log_rpow ha] at this
    linarith
  have l2 : log r ≤ 3 / 4 * √r := by
    have e1 : log r = 2 * log √r := by rw [log_sqrt hr0.le]; ring
    have e2 := log_le_sub_one_of_pos (show 0 < 3 / 8 * √r by positivity)
    rw [log_mul (by norm_num) hx0.ne'] at e2
    have e3 : -1 ≤ log (3 / 8) := by
      rw [le_log_iff_exp_le (by norm_num), exp_neg]
      have := exp_one_gt_d9
      rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]; linarith
    linarith
  have l3 := le_log_one_add_of_nonneg hη0
  have l4 : r * (2 * η / (η + 2)) ≤ 3 / 4 * √r :=
    (mul_le_mul_of_nonneg_left l3 hr0.le).trans (l1.trans l2)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at l4
  have l5 : √r * (√r * (2 * η)) ≤ √r * (3 / 4 * (η + 2)) := by nlinarith
  have := le_of_mul_le_mul_left l5 hx0
  nlinarith

/-- The step inequality in Case 1, at the largest constant. -/
lemma key1 (ha : 0 < a) (he : 0 ≤ e) (hae : a + e = 1) {r θ : ℝ} (hr : 3 ≤ r) (h : 1 < r * a ^ r)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 3 / 2 * (e / a)) :
    (r - 1) ^ 2 * θ ^ 2 / 4 + (r - 1) / 2 * (θ + θ ^ 2) ≤ 1 + 3 / 4 * (r - 1) := by
  have hb := eta_bd ha he hae (by linarith) h
  set x := √r with hx
  have hxx : r = x ^ 2 := (sq_sqrt (by linarith)).symm
  have hx1 : 1 ≤ x := by rw [hx, one_le_sqrt]; linarith
  set D := 8 * x - 3 with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  have hT : θ * D ≤ 9 := by nlinarith
  have hT0 : 0 ≤ θ * D := by positivity
  have hT2 : (θ * D) ^ 2 ≤ 81 := by nlinarith
  have hr1 : 0 ≤ r - 1 := by linarith
  have hpoly : 81 * (r - 1) ^ 2 / 4 + (r - 1) / 2 * (9 * D + 81) ≤ (1 + 3 / 4 * (r - 1)) * D ^ 2 := by
    rw [hxx, hD]
    nlinarith [sq_nonneg (21 / 4 * x ^ 2 - 48 / 7 * x - 1), sq_nonneg (x ^ 2 - 1)]
  have h1 : (r - 1) ^ 2 * (θ * D) ^ 2 ≤ (r - 1) ^ 2 * 81 := by gcongr
  have h2 : (r - 1) * (θ * D * D + (θ * D) ^ 2) ≤ (r - 1) * (9 * D + 81) := by gcongr
  have h3 : ((r - 1) ^ 2 * θ ^ 2 / 4 + (r - 1) / 2 * (θ + θ ^ 2)) * D ^ 2
      ≤ (1 + 3 / 4 * (r - 1)) * D ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- Case 1 step for all smaller constants. -/
lemma step1 {C C0 θ y k P : ℝ} (hC : 0 ≤ C) (hC0 : C ≤ C0) (hθ : 0 ≤ θ)
    (h : C0 ^ 2 * θ ^ 2 + C0 * (θ + θ ^ 2) ≤ 1 + 3 / 2 * C0)
    (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2) (hk : 0 ≤ k) (hkC : k ≤ C) (hP : 0 ≤ P) (hP1 : P ≤ 1) :
    C * θ ^ 2 < 2 ∧ y ^ 2 * k + (1 - P + θ * y * k) ^ 2 / (2 - C * θ ^ 2) ≤ C + 1 := by
  have hF : C ^ 2 * θ ^ 2 + C * (θ + θ ^ 2) ≤ 1 + 3 / 2 * C := by
    rcases (hC.trans hC0).eq_or_lt with h0 | h0
    · have : C = 0 := by linarith
      rw [this]; norm_num
    · have h1 : C0 * (C ^ 2 * θ ^ 2 + C * (θ + θ ^ 2)) ≤ C0 * (1 + 3 / 2 * C) := by
        have t1 := mul_le_mul_of_nonneg_left h hC
        have t2 : 0 ≤ C * C0 * θ ^ 2 * (C0 - C) := by
          have := sub_nonneg.2 hC0; positivity
        nlinarith
      exact le_of_mul_le_mul_left h1 h0
  have h2 : C * θ ^ 2 < 2 := by
    have : (C + 1) * (C * θ ^ 2) ≤ (C + 1) * (3 / 2) := by nlinarith [mul_nonneg hC hθ]
    linarith [le_of_mul_le_mul_left this (by linarith)]
  refine ⟨h2, ?_⟩
  have hd : 0 < 2 - C * θ ^ 2 := by linarith
  have hyk : y * k ≤ 1 / 2 * C := mul_le_mul hy1 hkC hk (by norm_num)
  have hyk0 : 0 ≤ y * k := mul_nonneg hy hk
  have b1 : 1 - P + θ * y * k ≤ 1 + θ * C / 2 := by nlinarith [mul_le_mul_of_nonneg_left hyk hθ]
  have b0 : 0 ≤ 1 - P + θ * y * k := by have := mul_nonneg hθ hyk0; linarith
  have b2 : (1 - P + θ * y * k) ^ 2 ≤ (1 + θ * C / 2) ^ 2 := pow_le_pow_left₀ b0 b1 2
  have b3 : (1 + θ * C / 2) ^ 2 ≤ (1 + 3 / 4 * C) * (2 - C * θ ^ 2) := by nlinarith
  have b4 : (1 - P + θ * y * k) ^ 2 / (2 - C * θ ^ 2) ≤ 1 + 3 / 4 * C := by
    rw [div_le_iff₀ hd]; exact b2.trans b3
  have b5 : y ^ 2 * k ≤ 1 / 4 * C := by
    have : y ^ 2 ≤ 1 / 4 := by nlinarith
    exact mul_le_mul this hkC hk (by norm_num)
  linarith

/-- `(2/3)^r (1 + 2/5 (r-3)) ≤ 8/27` for `r ≥ 3`. -/
lemma two_thirds {r : ℝ} (hr : 3 ≤ r) : (2 / 3 : ℝ) ^ r * (1 + 2 / 5 * (r - 3)) ≤ 8 / 27 := by
  have h1 : (2 / 3 : ℝ) ^ r = 8 / 27 * ((3 / 2 : ℝ) ^ (r - 3))⁻¹ := by
    rw [← inv_rpow (by norm_num), show ((3 : ℝ) / 2)⁻¹ = 2 / 3 by norm_num,
      show r = 3 + (r - 3) by ring, rpow_add (by norm_num)]
    norm_num
  have h2 : 1 + 2 / 5 * (r - 3) ≤ (3 / 2 : ℝ) ^ (r - 3) := by
    rw [rpow_def_of_pos (by norm_num)]
    have l := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    norm_num at l
    have := add_one_le_exp (log (3 / 2) * (r - 3))
    nlinarith
  have h3 : 0 < (3 / 2 : ℝ) ^ (r - 3) := rpow_pos_of_pos (by norm_num) _
  rw [h1, mul_assoc]
  have : ((3 / 2 : ℝ) ^ (r - 3))⁻¹ * (1 + 2 / 5 * (r - 3)) ≤ 1 := by
    rw [inv_mul_le_one₀ h3]; exact h2
  linarith

/-- Case 2(b): smallness of `θ = 3e/(2a)`. -/
lemma small2 (he : 0 ≤ e) (hae : a + e = 1) (hs : 2 ≤ s)
    (h : e * (s + 3) < 3 * (2 / 3 : ℝ) ^ (s + 1)) :
    0 < a ∧ 3 / 2 * (e / a) ≤ 12 / 37 ∧ s / 2 * (3 / 2 * (e / a)) ≤ 12 / 37 := by
  have q := two_thirds (show 3 ≤ s + 1 by linarith)
  set Q := (2 / 3 : ℝ) ^ (s + 1)
  have hd : 0 < 1 + 2 / 5 * (s + 1 - 3) := by linarith
  have h1 : e * (s + 3) * (1 + 2 / 5 * (s + 1 - 3)) ≤ 8 / 9 := by nlinarith
  have h2 : e ≤ 8 / 45 := by nlinarith [mul_nonneg he (sub_nonneg.2 hs), mul_nonneg (mul_nonneg he (sub_nonneg.2 hs)) (sub_nonneg.2 hs)]
  have h3 : s * e ≤ 16 / 45 := by
    have t : 5 / 2 * s ≤ (s + 3) * (1 + 2 / 5 * (s + 1 - 3)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left t he]
  have ha : 0 < a := by linarith
  refine ⟨ha, ?_, ?_⟩
  · have : e / a ≤ 8 / 37 := by rw [div_le_iff₀ ha]; linarith
    linarith
  · have : s * (e / a) ≤ 16 / 37 := by rw [← mul_div_assoc, div_le_iff₀ ha]; linarith
    linarith

lemma step2 {C C0 θ y k P : ℝ} (hC : 0 ≤ C) (hC0 : C ≤ C0) (hθ : 0 ≤ θ) (h1 : θ ≤ 12 / 37)
    (h2 : C0 * θ ≤ 12 / 37) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hk : 0 ≤ k) (hkC : k ≤ C) (hP : 0 ≤ P)
    (hP1 : P ≤ 1) :
    C * θ ^ 2 < 2 ∧ y ^ 2 * k + (1 - P + θ * y * k) ^ 2 / (2 - C * θ ^ 2) ≤ C + 1 := by
  have h3 : C * θ ≤ 12 / 37 := (mul_le_mul_of_nonneg_right hC0 hθ).trans h2
  have h30 : 0 ≤ C * θ := mul_nonneg hC hθ
  have h4 : C * θ ^ 2 ≤ 144 / 1369 := by nlinarith
  refine ⟨by linarith, ?_⟩
  have hyk : y * k ≤ C := by nlinarith
  have hyk0 : 0 ≤ y * k := mul_nonneg hy hk
  have b1 : 1 - P + θ * y * k ≤ 49 / 37 := by nlinarith [mul_le_mul_of_nonneg_left hyk hθ]
  have b0 : 0 ≤ 1 - P + θ * y * k := by have := mul_nonneg hθ hyk0; linarith
  have b2 : (1 - P + θ * y * k) ^ 2 ≤ (49 / 37) ^ 2 := pow_le_pow_left₀ b0 b1 2
  have b4 : (1 - P + θ * y * k) ^ 2 / (2 - C * θ ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have b5 : y ^ 2 * k ≤ C := by nlinarith [mul_nonneg hy hk]
  linarith

end TSALLIS
