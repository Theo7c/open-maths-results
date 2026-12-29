import TCHSH.Right
/-! Every chart on the right of the ideal angle computes the same bounded formula. -/
open Matrix Real
noncomputable section
namespace TCHSH
section
variable {t a b : ℝ} (h0 : 0 < t) (h1 : t < π / 2)
include h0 h1
theorem be_facts : 0 < be t ∧ be t < π / 4 ∧ Real.sin (be t) = Real.sin t * (1 / √2) :=
  ⟨be_pos h0 h1.le, be_lt h1 h0, sin_be t⟩
/-- chart `b = (1 + y) b*` -/
theorem pos_Ir (hb : be t < b) (hb1 : b ≤ π / 2) (hc : 0 < chartIr a (b / be t - 1) t) : 0 < (RR t a b).det := by
  obtain ⟨b0, b1, bs⟩ := be_facts h0 h1
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hst := sg_pos h0 h1.le
  have h3 : 0 < π / 2 - be t := by linarith [Real.pi_pos]
  have r1 : (b / be t - 1) * be t = b - be t := by field_simp
  have r2 : (b / be t - 1 + 1) * Real.sinc b * (Real.sinc (be t))⁻¹ = Real.sin b * (Real.sin t * (1 / √2))⁻¹ := by
    have hb' : b ≠ 0 := by linarith
    rw [Real.sinc_of_ne_zero b0.ne', Real.sinc_of_ne_zero hb', bs, sub_add_cancel]; field_simp
  have hv : (Real.sin t * (1 / √2)) ^ 2 = Real.sin t ^ 2 / 2 := by rw [mul_pow, half_sq]; ring
  have hv0 : 0 < Real.sin t * (1 / √2) := by positivity
  rw [det_right h0 h1 hb (first := (Real.cos a * Real.sin a * 2) ^ 2 * ((Real.sin b * (Real.sin t * (1 / √2))⁻¹) ^ 2 - 1) ^ 2 + ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) ^ 2) (by
    rw [← hv]
    have e : ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) ^ 2 = 1 - (2 * Real.cos a * Real.sin a) ^ 2 := by
      linear_combination (Real.cos a ^ 2 + Real.sin a ^ 2 + 1) * Real.cos_sq_add_sin_sq a
    rw [e]; field_simp)]
  refine mul_pos (pow_pos (s_pos h0 h1.le) 3) ?_
  have e : chartIr a (b / be t - 1) t = VV t a b ((Real.cos a * Real.sin a * 2) ^ 2 * ((Real.sin b * (Real.sin t * (1 / √2))⁻¹) ^ 2 - 1) ^ 2 + ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) ^ 2) := by
    unfold chartIr VV; dsimp only
    rw [show arcsin (Real.sin t * (1 / √2)) = be t from rfl, r1, show be t + (b - be t) = b by ring, r2]
    congr 2
    obtain ⟨e, he⟩ : ∃ e, e = (π / 2 - b) * (π / 4) * (π / 2 - be t)⁻¹ := ⟨_, rfl⟩
    rw [← he, show (b - be t) * (π / 4) * (π / 2 - be t)⁻¹ = π / 4 - e by rw [he]; linear_combination (π / 4) * (mul_inv_cancel₀ h3.ne'), Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination (Real.cos e + Real.sin e) / 2 * r2_sq
  rw [← e]; exact hc
/-- chart `π/2 - b = y (π/2 - b*)` -/
theorem pos_IIA (hb : be t < b) (hb1 : b ≤ π / 2) (hc : 0 < chartIIA a ((π / 2 - b) * (π / 2 - be t)⁻¹) t) : 0 < (RR t a b).det := by
  obtain ⟨b0, b1, bs⟩ := be_facts h0 h1
  have hst := sg_pos h0 h1.le
  have h3 : 0 < π / 2 - be t := by linarith [Real.pi_pos]
  have r1 : (π / 2 - b) * (π / 2 - be t)⁻¹ * (π / 2 - be t) = π / 2 - b := by linear_combination (π / 2 - b) * (mul_inv_cancel₀ h3.ne')
  have hv : (Real.sin t * (1 / √2)) ^ 2 = Real.sin t ^ 2 / 2 := by rw [mul_pow, half_sq]; ring
  have hv0 : 0 < Real.sin t * (1 / √2) := by positivity
  rw [det_right h0 h1 hb (first := (Real.cos a * Real.sin a * 2) ^ 2 * ((Real.sin b * (Real.sin t * (1 / √2))⁻¹) ^ 2 - 1) ^ 2 + ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) ^ 2) (by
    rw [← hv]
    have e : ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) ^ 2 = 1 - (2 * Real.cos a * Real.sin a) ^ 2 := by
      linear_combination (Real.cos a ^ 2 + Real.sin a ^ 2 + 1) * Real.cos_sq_add_sin_sq a
    rw [e]; field_simp)]
  refine mul_pos (pow_pos (s_pos h0 h1.le) 3) ?_
  refine hc.trans_eq ?_
  unfold chartIIA VV; dsimp only
  rw [show arcsin (Real.sin t * (1 / √2)) = be t from rfl, r1, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    show (π / 2 - b) * (π / 2 - be t)⁻¹ * (π / 4) = (π / 2 - b) * (π / 4) * (π / 2 - be t)⁻¹ by ring]

/-- `ρ = (sin b*/sin b)²` -/
def rh (t b : ℝ) : ℝ := (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) ^ 2
theorem rh_pos (hsb : 0 < Real.sin b) : 0 < rh t b := by have := sg_pos h0 h1.le; unfold rh; positivity
omit h0 h1 in
theorem n_rh (hr : 0 < rh t b) : 2 * Real.cos a * Real.sin a / rh t b * rh t b = 2 * Real.cos a * Real.sin a := by field_simp
theorem det_n (hb : be t < b) (hb1 : b ≤ π / 2) : (RR t a b).det = s (Real.cos t * 2) ^ 3 * VV t a b ((2 * Real.cos a * Real.sin a / rh t b) ^ 2 * (1 - rh t b * 2) + 1) := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith [be_pos h0 h1.le, show be t = _ from rfl, be_facts h0 h1]) (by linarith [Real.pi_pos])
  exact det_right h0 h1 hb (first_n h0 h1 (rho_sq h0 hsb) (n_rh (rh_pos h0 h1 hsb)))
/-- charts with `n = sin 2a / ρ` -/
theorem pos_IIB (ha0 : 0 ≤ a) (ha : a ≤ π / 4) (hb : be t < b) (hb1 : b ≤ π / 2)
    (hc : 0 < chartIIB (2 * Real.cos a * Real.sin a / rh t b) (π / 2 - b) t) : 0 < (RR t a b).det := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith [be_facts h0 h1]) (by linarith [Real.pi_pos])
  obtain ⟨x1, x2, x3⟩ := half_angle ha0 ha rfl
  rw [det_n h0 h1 hb hb1]; refine mul_pos (pow_pos (s_pos h0 h1.le) 3) (hc.trans_eq ?_)
  unfold chartIIB VV; dsimp only
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, show (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) ^ 2 = rh t b from rfl, n_rh (rh_pos h0 h1 hsb), x2, x3, x1,
    show arcsin (Real.sin t * (1 / √2)) = be t from rfl]
  congr 1; ring
theorem pos_IICn (ha0 : 0 ≤ a) (ha : a ≤ π / 4) (hb : be t < b) (hb1 : b ≤ π / 2)
    (hc : 0 < chartIICn (2 * Real.cos a * Real.sin a / rh t b) (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) b) : 0 < (RR t a b).det := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith [be_facts h0 h1]) (by linarith [Real.pi_pos])
  obtain ⟨x1, x2, x3⟩ := half_angle ha0 ha rfl
  rw [det_n h0 h1 hb hb1]; refine mul_pos (pow_pos (s_pos h0 h1.le) 3) (hc.trans_eq ?_)
  unfold chartIICn VV; dsimp only
  have y1 : Real.sin t * (1 / √2) * (Real.sin b)⁻¹ * Real.sin b = Real.sin t * (1 / √2) := by field_simp
  have y2 : Real.sin t * (1 / √2) * √2 = Real.sin t := by field_simp
  have y3 : √(1 - Real.sin t ^ 2) = Real.cos t := by rw [← Real.cos_sq', Real.sqrt_sq (cg_nonneg h0 h1.le)]
  rw [y1, y2, y3, show (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) ^ 2 = rh t b from rfl, n_rh (rh_pos h0 h1 hsb), x2, x3, x1,
    show arcsin (Real.sin t * (1 / √2)) = be t from rfl]
  congr 1; ring
omit h0 h1 in
theorem first_tail {n ρ : ℝ} (hn : 3 ≤ n) (hr : ρ ≤ 1 / 2) : 10 - ρ * 18 ≤ n ^ 2 * (1 - ρ * 2) + 1 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ n ^ 2 - 9) (by linarith : 0 ≤ 1 - ρ * 2)]
theorem pos_IIBt (hb : be t < b) (hb1 : b ≤ π / 2) (hn : 3 ≤ 2 * Real.cos a * Real.sin a / rh t b) (hr : rh t b ≤ 1 / 2)
    (hc : 0 < chartIIBt a (π / 2 - b) t) : 0 < (RR t a b).det := by
  rw [det_n h0 h1 hb hb1]; refine mul_pos (pow_pos (s_pos h0 h1.le) 3) (lt_of_lt_of_le (hc.trans_eq ?_) (VV_mono h0 h1 (first_tail hn hr)))
  unfold chartIIBt VV; dsimp only
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, show (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) ^ 2 = rh t b from rfl,
    show arcsin (Real.sin t * (1 / √2)) = be t from rfl]
theorem pos_IICt (hb : be t < b) (hb1 : b ≤ π / 2) (hn : 3 ≤ 2 * Real.cos a * Real.sin a / rh t b) (hr : rh t b ≤ 1 / 2)
    (hc : 0 < chartIICt a (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) b) : 0 < (RR t a b).det := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith [be_facts h0 h1]) (by linarith [Real.pi_pos])
  rw [det_n h0 h1 hb hb1]; refine mul_pos (pow_pos (s_pos h0 h1.le) 3) (lt_of_lt_of_le (hc.trans_eq ?_) (VV_mono h0 h1 (first_tail hn hr)))
  unfold chartIICt VV; dsimp only
  have y1 : Real.sin t * (1 / √2) * (Real.sin b)⁻¹ * Real.sin b = Real.sin t * (1 / √2) := by field_simp
  have y2 : Real.sin t * (1 / √2) * √2 = Real.sin t := by field_simp
  have y3 : √(1 - Real.sin t ^ 2) = Real.cos t := by rw [← Real.cos_sq', Real.sqrt_sq (cg_nonneg h0 h1.le)]
  rw [y1, y2, y3, show (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) ^ 2 = rh t b from rfl, show arcsin (Real.sin t * (1 / √2)) = be t from rfl]
/-- left chart `b = y b*` -/
theorem pos_I (hb0 : 0 ≤ b) (hb : b ≤ be t) (hc : 0 < chartI a (b / be t) t) : 0 < (RR t a b).det := by
  obtain ⟨b0, b1, bs⟩ := be_facts h0 h1
  have hst := sg_pos h0 h1.le
  have r1 : b / be t * be t = b := by field_simp
  have r2 : b / be t * Real.sinc b * (Real.sinc (be t))⁻¹ = Real.sin b * (Real.sin t * (1 / √2))⁻¹ := by
    rcases hb0.eq_or_lt with rfl | hb0
    · simp
    · rw [Real.sinc_of_ne_zero b0.ne', Real.sinc_of_ne_zero hb0.ne', bs]; field_simp
  have hv : (Real.sin t * (1 / √2)) ^ 2 = Real.sin t ^ 2 / 2 := by rw [mul_pow, half_sq]; ring
  have hv0 : 0 < Real.sin t * (1 / √2) := by positivity
  rw [RR_left h0 h1 hb, det_FF h0 h1.le (Real.cos_sq_add_sin_sq a) (Real.cos_sq_add_sin_sq b)
    (first := (Real.cos a * Real.sin a * 2) ^ 2 * ((Real.sin b * (Real.sin t * (1 / √2))⁻¹) ^ 2 - 1) ^ 2 + ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) ^ 2) (by
    rw [← hv]
    have e : ((Real.cos a - Real.sin a) * (Real.cos a + Real.sin a)) ^ 2 = 1 - (2 * Real.cos a * Real.sin a) ^ 2 := by
      linear_combination (Real.cos a ^ 2 + Real.sin a ^ 2 + 1) * Real.cos_sq_add_sin_sq a
    rw [e]; field_simp)]
  refine mul_pos (pow_pos (s_pos h0 h1.le) 3) (hc.trans_eq ?_)
  unfold chartI; dsimp only
  rw [show arcsin (Real.sin t * (1 / √2)) = be t from rfl, r1, r2, g_eq, g_eq]
  congr 1
  · ring
  · ring
  · rw [show (b / be t + 1) * (π / 4) = b / be t * (π / 4) + π / 4 by ring, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination (1 + √2) * (Real.sin (b / be t * (π / 4)) + Real.cos (b / be t * (π / 4))) / 2 * r2_sq
end
/-! ### the patches around the zero curves -/
section
variable {t a b : ℝ} (h0 : 0 < t) (h1 : t < π / 2)
include h0 h1
theorem trig_d (a : ℝ) : Real.cos a = (Real.cos (π / 4 - a) + Real.sin (π / 4 - a)) * (1 / √2) ∧ Real.sin a = (Real.cos (π / 4 - a) - Real.sin (π / 4 - a)) * (1 / √2) := by
  rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, half2]
  constructor <;> [linear_combination (-Real.cos a / 2) * r2_sq; linear_combination (-Real.sin a / 2) * r2_sq]
theorem patch_L (ha : π / 4 - a ∈ Set.Ioc 0 (1 / 10)) (hb : 1 - b / be t ∈ Set.Icc 0 (1 / 10)) : 0 < (RR t a b).det := by
  obtain ⟨b0, b1, bs⟩ := be_facts h0 h1
  have hb' : b ≤ be t := by have := hb.1; rw [sub_nonneg, div_le_one b0] at this; exact this
  have k := posP1L h0 h1.le ⟨ha.1.le, ha.2⟩ hb (Or.inl ha.1.ne')
  refine k.trans_eq ?_
  congr 1
  obtain ⟨t1, t2⟩ := trig_d h0 h1 a
  rw [RR_left h0 h1 hb']; unfold FP1L
  rw [show arcsin (Real.sin t * (1 / √2)) = be t from rfl, ← bs, ← t1, ← t2, ← Real.cos_sub, ← Real.sin_sub,
    show be t - (1 - b / be t) * be t = b by field_simp; ring, g_eq, g_eq]
  congr 2
  · rw [t1, t2, half2]; linear_combination (-Real.cos (π / 4 - a) / 1) * 0
  · rw [show (1 - b / be t) * (π / 4) = π / 4 - b / be t * (π / 4) by ring, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination (Real.sin (b / be t * (π / 4)) + Real.cos (b / be t * (π / 4))) / 2 * r2_sq
theorem patch_R (ha : π / 4 - a ∈ Set.Ioc 0 (1 / 20)) (hb0 : be t < b) (hb : b / be t - 1 ≤ 1 / 10) : 0 < (RR t a b).det := by
  obtain ⟨b0, b1, bs⟩ := be_facts h0 h1
  have h3 : 0 < π / 2 - be t := by linarith [Real.pi_pos]
  have hu : 0 ≤ b / be t - 1 := by rw [sub_nonneg, one_le_div b0]; exact hb0.le
  have k := posP1R h0 h1.le ⟨ha.1.le, ha.2⟩ ⟨hu, hb⟩ (Or.inl ha.1.ne')
  refine k.trans_eq ?_
  congr 1
  obtain ⟨t1, t2⟩ := trig_d h0 h1 a
  rw [RR_right h0 h1 hb0]; unfold FP1R
  rw [show arcsin (Real.sin t * (1 / √2)) = be t from rfl, ← bs, ← t1, ← t2, ← Real.cos_add, ← Real.sin_add,
    show be t + (b / be t - 1) * be t = b by field_simp; ring]
  congr 2
  · rw [t1, t2, half2]; linear_combination (-Real.cos (π / 4 - a) / 1) * 0
  · obtain ⟨e, he⟩ : ∃ e, e = (π / 2 - b) * (π / 4) * (π / 2 - be t)⁻¹ := ⟨_, rfl⟩
    rw [← he, show (b / be t - 1) * be t = b - be t by field_simp, show (b - be t) * (π / 4) * (π / 2 - be t)⁻¹ = π / 4 - e by rw [he]; linear_combination (π / 4) * (mul_inv_cancel₀ h3.ne'), Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination (Real.cos e + Real.sin e) / 2 * r2_sq
theorem patch_2 (h1' : t ≤ 139 / 100) (ha0 : 0 < a) (ha : a ≤ π / 4) (hb : be t < b) (hb1 : b ≤ π / 2) (hn : 2 * Real.cos a * Real.sin a / rh t b ≤ 29 / 100) (he : π / 2 - b ≤ 29 / 100) :
    0 < (RR t a b).det := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith [be_facts h0 h1]) (by linarith [Real.pi_pos])
  have hr := rh_pos h0 h1 hsb
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨x1, x2, x3⟩ := half_angle ha0.le ha rfl
  have n0 : 0 < 2 * Real.cos a * Real.sin a / rh t b := by positivity
  have k := posP2 h0 h1' ⟨n0.le, hn⟩ ⟨by linarith, he⟩ (Or.inl n0.ne')
  refine k.trans_eq ?_
  congr 1
  rw [RR_right h0 h1 hb]; unfold FP2
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, show (Real.sin t * (1 / √2) * (Real.sin b)⁻¹) ^ 2 = rh t b from rfl, n_rh hr, x2, x3,
    show arcsin (Real.sin t * (1 / √2)) = be t from rfl]
end
end TCHSH
#print axioms TCHSH.pos_I
#print axioms TCHSH.pos_IICt
#print axioms TCHSH.patch_2
#print axioms TCHSH.patch_R
