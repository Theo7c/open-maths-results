import MSM.Defs

/-! Rounding toolkit for `fl`. -/

namespace MSM

variable {p : ℕ} {x y : ℝ} {s t : ℤ}

/-- `x` is an integer multiple of `2^t`. -/
def Grid (t : ℤ) (x : ℝ) : Prop := ∃ n : ℤ, x = n * (2 : ℝ) ^ t

theorem Grid.add (hx : Grid t x) (hy : Grid t y) : Grid t (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩
theorem Grid.neg (hx : Grid t x) : Grid t (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by push_cast; ring⟩
theorem Grid.sub (hx : Grid t x) (hy : Grid t y) : Grid t (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem Grid.mono (h : s ≤ t) (hx : Grid t x) : Grid s x := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  refine ⟨a * 2 ^ j, ?_⟩
  rw [show t = (j : ℤ) + s by omega, zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring
theorem grid_mk (a t : ℤ) : Grid t ((a : ℝ) * 2 ^ t) := ⟨a, rfl⟩
theorem grid_zpow (h : s ≤ t) : Grid s ((2 : ℝ) ^ t) := Grid.mono h ⟨1, by simp⟩

theorem two_zpow_lt : (2 : ℝ) ^ s < 2 ^ t ↔ s < t := zpow_lt_zpow_iff_right₀ (by norm_num)
theorem two_zpow_le : (2 : ℝ) ^ s ≤ 2 ^ t ↔ s ≤ t := zpow_le_zpow_iff_right₀ (by norm_num)
theorem two_zpow_pos (t : ℤ) : (0 : ℝ) < 2 ^ t := zpow_pos (by norm_num) t

theorem Grid.isFloat (hx : Grid t x) (h : |x| < 2 ^ (t + p)) : IsFloat p x := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨a, t, ?_, rfl⟩
  rw [abs_mul, abs_of_pos (two_zpow_pos t), zpow_add₀ two_ne_zero, mul_comm, zpow_natCast] at h
  have := lt_of_mul_lt_mul_left h (two_zpow_pos t).le
  exact_mod_cast this

theorem IsFloat.abs_lt {a : ℤ} (ha : |a| < 2 ^ p) : |(a : ℝ) * 2 ^ s| < 2 ^ (s + p) := by
  rw [abs_mul, abs_of_pos (two_zpow_pos s), zpow_add₀ two_ne_zero, mul_comm, zpow_natCast]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast ha) (two_zpow_pos s)

theorem IsFloat.grid (hx : IsFloat p x) (h : 2 ^ (t + p - 1) ≤ |x|) : Grid t x := by
  obtain ⟨a, s, ha, rfl⟩ := hx
  have := two_zpow_lt.1 (h.trans_lt (IsFloat.abs_lt ha))
  exact Grid.mono (by omega) ⟨a, rfl⟩

theorem IsFloat.neg (hx : IsFloat p x) : IsFloat p (-x) := by
  obtain ⟨a, s, ha, rfl⟩ := hx; exact ⟨-a, s, by simpa using ha, by push_cast; ring⟩
theorem IsFloat.mul_zpow (hx : IsFloat p x) (s : ℤ) : IsFloat p (x * 2 ^ s) := by
  obtain ⟨a, t, ha, rfl⟩ := hx
  exact ⟨a, t + s, ha, by rw [zpow_add₀ two_ne_zero]; ring⟩
theorem isFloat_zero : IsFloat p (0 : ℝ) := ⟨0, 0, by simp, by simp⟩

theorem roundEven_int (n : ℤ) : roundEven (n : ℝ) = n := by
  simp [roundEven]

theorem roundEven_near {n : ℤ} {r : ℝ} (h : |r - n| < 1 / 2) : roundEven r = n := by
  rw [abs_lt] at h
  unfold roundEven
  rcases le_or_gt (n : ℝ) r with hn | hn
  · have f : ⌊r⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [Int.fract, f, ite_eq_left (by linarith)]
  · have f : ⌊r⌋ = n - 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [Int.fract, f, ite_eq_right (by push_cast; linarith), ite_eq_left (by push_cast; linarith)]; ring

theorem roundEven_err (r : ℝ) : |(roundEven r : ℝ) - r| ≤ 1 / 2 := by
  have h1 := Int.floor_add_fract r
  have h2 := Int.fract_nonneg r
  have h3 := Int.fract_lt_one r
  unfold roundEven
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem log_bounds (hx : x ≠ 0) : (2 : ℝ) ^ (Int.log 2 |x|) ≤ |x| ∧ |x| < 2 ^ (Int.log 2 |x| + 1) := by
  have a := Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.2 hx)
  have b := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

theorem ulp_pos : 0 < ulp p x := two_zpow_pos _

/-- Floats are fixed by rounding. -/
theorem fl_float (hx : IsFloat p x) : fl p x = x := by
  unfold fl
  split_ifs with h0
  · exact h0.symm
  obtain ⟨a, s, ha, e⟩ := hx
  have h1 : (2 : ℝ) ^ Int.log 2 |x| < 2 ^ (s + p) :=
    (log_bounds h0).1.trans_lt (by rw [e]; exact IsFloat.abs_lt ha)
  have h2 := two_zpow_lt.1 h1
  obtain ⟨n, hn⟩ : Grid (Int.log 2 |x| + 1 - (p : ℤ)) x := Grid.mono (t := s) (by omega) ⟨a, e⟩
  have h3 : x / ulp p x = n := by
    rw [div_eq_iff ulp_pos.ne']; exact hn
  rw [h3, roundEven_int]; exact hn.symm

theorem fl_zero : fl p (0 : ℝ) = 0 := by simp [fl]

/-- Rounding to the nearest point of a grid when the binade is known and there is no tie. -/
theorem fl_near (t : ℤ) (hy : Grid t y) (h1 : (2 : ℝ) ^ (t + p - 1) ≤ |x|) (h2 : |x| < 2 ^ (t + p))
    (h : |x - y| < 2 ^ t / 2) : fl p x = y := by
  have h0 : x ≠ 0 := by
    rintro rfl; have := two_zpow_pos (t + p - 1); simp at h1; linarith
  obtain ⟨a, b⟩ := log_bounds h0
  have a' := two_zpow_lt.1 (a.trans_lt h2)
  have b' := two_zpow_lt.1 (h1.trans_lt b)
  have u : ulp p x = 2 ^ t := by unfold ulp; congr 1; omega
  obtain ⟨n, rfl⟩ := hy
  have tp := two_zpow_pos t
  rw [fl, ite_eq_right h0, u, roundEven_near (n := n)]
  rw [show x / 2 ^ t - n = (x - n * 2 ^ t) / 2 ^ t by field_simp, abs_div, abs_of_pos tp, div_lt_iff₀ tp]
  linarith

theorem fl_err (p : ℕ) (x : ℝ) : |fl p x - x| ≤ eps p * |x| := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [fl]
  have up : 0 < ulp p x := ulp_pos
  rw [fl, ite_eq_right h0]
  have h1 : (roundEven (x / ulp p x) : ℝ) * ulp p x - x = (roundEven (x / ulp p x) - x / ulp p x) * ulp p x := by
    field_simp
  have h2 : ulp p x = 2 * (eps p * 2 ^ Int.log 2 |x|) := by
    unfold ulp eps
    rw [show Int.log 2 |x| + 1 - (p : ℤ) = 1 + (-(p : ℤ) + Int.log 2 |x|) by ring, zpow_add₀ two_ne_zero,
      zpow_add₀ two_ne_zero, zpow_one]
  rw [h1, abs_mul, abs_of_pos up]
  calc _ ≤ 1 / 2 * ulp p x := mul_le_mul_of_nonneg_right (roundEven_err _) up.le
    _ = eps p * 2 ^ Int.log 2 |x| := by rw [h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_bounds h0).1 (two_zpow_pos _).le

/-- Rounded values are floats. -/
theorem isFloat_fl (hp : 1 ≤ p) (x : ℝ) : IsFloat p (fl p x) := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [fl_zero]; exact isFloat_zero
  have up : 0 < ulp p x := ulp_pos
  rw [fl, ite_eq_right h0]
  have h1 : |x / ulp p x| < 2 ^ p := by
    rw [abs_div, abs_of_pos up, div_lt_iff₀ up, ulp, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    refine (log_bounds h0).2.trans_eq ?_
    congr 1; ring
  set r := roundEven (x / ulp p x)
  have h2 : |(r : ℝ)| < 2 ^ p + 1 := by
    have := roundEven_err (x / ulp p x)
    have h3 := abs_sub_abs_le_abs_sub (r : ℝ) (x / ulp p x)
    linarith
  have h3 : |r| < 2 ^ p + 1 := by exact_mod_cast h2
  rcases (Int.lt_add_one_iff.1 h3).lt_or_eq with h4 | h4
  · exact ⟨r, _, h4, rfl⟩
  have hs : (1 : ℤ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
  rcases abs_eq (by positivity) |>.1 h4 with h5 | h5
  · refine ⟨1, (p : ℤ) + (Int.log 2 |x| + 1 - (p : ℤ)), by simpa using hs, ?_⟩
    rw [h5, zpow_add₀ two_ne_zero, zpow_natCast, ulp]; push_cast; ring
  · refine ⟨-1, (p : ℤ) + (Int.log 2 |x| + 1 - (p : ℤ)), by simpa using hs, ?_⟩
    rw [h5, zpow_add₀ two_ne_zero, zpow_natCast, ulp]; push_cast; ring

end MSM
