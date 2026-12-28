import Mathlib

/-! # The real inequalities behind Lemma 7.3 (no derivatives) -/

namespace BDIM

/-- The constant `κ_α` of Theorem 7.1. -/
noncomputable def kap (α : ℝ) : ℝ := 2 / ((4 : ℝ) ^ α - 2)

lemma four_rpow (α : ℝ) : (4 : ℝ) ^ α = 2 ^ α * 2 ^ α := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num

lemma two_lt_four_rpow {α : ℝ} (h : 1 / 2 < α) : 2 < (4 : ℝ) ^ α := by
  have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) < 4 ^ α := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
  have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  linarith

lemma four_rpow_lt {α : ℝ} (h : α < Real.logb 2 3 - 1) : (4 : ℝ) ^ α < 9 / 4 := by
  have h1 : (2 : ℝ) ^ (α + 1) < 3 :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).1 (by linarith)
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  have h0 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos (by norm_num) _
  rw [four_rpow]; nlinarith

lemma lt_one_of_lt {α : ℝ} (h : α < Real.logb 2 3 - 1) : α < 1 := by
  have : Real.logb 2 3 < 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  linarith

lemma eight_lt_kap {α : ℝ} (h : 1 / 2 < α) (h' : α < Real.logb 2 3 - 1) : 8 < kap α := by
  have h1 := two_lt_four_rpow h
  have h2 := four_rpow_lt h'
  rw [kap, lt_div_iff₀ (by linarith)]; linarith

/-- Concavity of `x ^ α`, unfolded. -/
lemma conc {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * x ^ α + b * y ^ α ≤ (a * x + b * y) ^ α := by
  simpa only [smul_eq_mul] using
    (Real.concaveOn_rpow h0 h1).2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) ha hb hab

/-- Increments of `x ^ α` decrease: moving an interval of length `h` to the right. -/
lemma incr {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {t y h : ℝ} (ht : 0 ≤ t) (hy : t ≤ y) (hh : 0 ≤ h) :
    (y + h) ^ α + t ^ α ≤ y ^ α + (t + h) ^ α := by
  rcases hh.eq_or_lt with rfl | hh
  · simp
  have hD : 0 < y + h - t := by linarith
  have a := conc h0 h1 (x := t) (y := y + h) ht (by linarith)
    (a := h / (y + h - t)) (b := (y - t) / (y + h - t))
    (by positivity) (div_nonneg (by linarith) hD.le) (by field_simp; ring)
  have b := conc h0 h1 (x := t) (y := y + h) ht (by linarith)
    (a := (y - t) / (y + h - t)) (b := h / (y + h - t))
    (div_nonneg (by linarith) hD.le) (by positivity) (by field_simp; ring)
  have ea : h / (y + h - t) * t + (y - t) / (y + h - t) * (y + h) = y := by
    field_simp; ring
  have eb : (y - t) / (y + h - t) * t + h / (y + h - t) * (y + h) = t + h := by
    field_simp; ring
  rw [ea] at a
  rw [eb] at b
  have e : h / (y + h - t) + (y - t) / (y + h - t) = 1 := by field_simp; ring
  have : (h / (y + h - t) + (y - t) / (y + h - t)) * ((y + h) ^ α + t ^ α)
      ≤ y ^ α + (t + h) ^ α := by linarith
  rwa [e, one_mul] at this

/-- Two blocks: `2^α (x^α + y^α) ≤ 2 (x+y)^α`. -/
lemma two_blocks {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 ^ α * (x ^ α + y ^ α) ≤ 2 * (x + y) ^ α := by
  have a := conc h0 h1 (x := x) (y := y) hx hy
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e : (x + y) ^ α = 2 ^ α * (1 / 2 * x + 1 / 2 * y) ^ α := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have h2 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos (by norm_num) _
  rw [e]; nlinarith

/-- The two-variable inequality, cleared of denominators. -/
lemma two_var {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) :
    (4 ^ α - 2) * s ^ α + 2 * t ^ α ≤ 2 ^ α * (s + t) ^ α := by
  have a := incr h0 h1 (t := t) (y := 3 * s + t) (h := s - t) ht (by linarith) (by linarith)
  have b := incr h0 h1 (t := t) (y := 2 * (s + t)) (h := s - t) ht (by linarith) (by linarith)
  rw [show 3 * s + t + (s - t) = 4 * s by ring, show t + (s - t) = s by ring] at a
  rw [show 2 * (s + t) + (s - t) = 3 * s + t by ring, show t + (s - t) = s by ring] at b
  rw [Real.mul_rpow (by norm_num) (by linarith)] at a
  rw [Real.mul_rpow (by norm_num) (by linarith)] at b
  linarith

/-- The induction step of Lemma 7.3: two solved blocks and two blocks with loss `κ`. -/
lemma four_blocks {α : ℝ} (h : 1 / 2 < α) (h1 : α ≤ 1) {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hs : z + w ≤ x + y) :
    x ^ α + y ^ α + kap α * (z ^ α + w ^ α) ≤ kap α * (x + y + (z + w)) ^ α := by
  have h4 := two_lt_four_rpow h
  have h2 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have h0 : 0 ≤ α := by linarith
  have hk : 0 < kap α := div_pos two_pos (by linarith)
  have hk' : kap α * (4 ^ α - 2) = 2 := div_mul_cancel₀ _ (by linarith)
  have a := two_blocks h0 h1 hx hy
  have b := mul_le_mul_of_nonneg_left (two_blocks h0 h1 hz hw) hk.le
  have c := mul_le_mul_of_nonneg_left (two_var h0 h1 (add_nonneg hz hw) hs) hk.le
  have d : kap α * ((4 ^ α - 2) * (x + y) ^ α) = 2 * (x + y) ^ α := by rw [← mul_assoc, hk']
  refine le_of_mul_le_mul_left ?_ h2
  linarith

end BDIM
