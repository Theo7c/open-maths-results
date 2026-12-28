import MSM.Params

/-! Real-number bounds for the scalars `θ = 3 + t`, `θ₁ = -T` and for the second component of `d`. -/

namespace MSM

variable {p k : ℕ}

theorem Rel.e_le (R : Rel p k) : 4096 * eps p ≤ mm p k := by
  have := R.em; have := R.m16; have := R.mpos; nlinarith

theorem theta_bounds (R : Rel p k) :
    9 * mm p k < fl p (3 / (1 - 3 * mm p k)) - 3 ∧ fl p (3 / (1 - 3 * mm p k)) - 3 < 11.1 * mm p k := by
  have m16 := R.m16; have mp := R.mpos; have em := R.em; have ep := R.epos
  set m := mm p k
  have hd : 0 < 1 - 3 * m := by linarith
  have hQ : 3 / (1 - 3 * m) * (1 - 3 * m) = 3 := by field_simp
  have h1 : 3 / (1 - 3 * m) ≤ 48 / 13 := by rw [div_le_iff₀ hd]; linarith
  have h2 : 3 ≤ 3 / (1 - 3 * m) := by rw [le_div_iff₀ hd]; linarith
  have h3 := fl_err p (3 / (1 - 3 * m))
  rw [abs_of_nonneg (by linarith : 0 ≤ 3 / (1 - 3 * m))] at h3
  set Q := 3 / (1 - 3 * m)
  have h4 : Q = 3 + 3 * (m * Q) := by linear_combination hQ
  have h5 : m * 3 ≤ m * Q := mul_le_mul_of_nonneg_left h2 mp.le
  have h6 : m * (3 + 9 * m) ≤ m * Q := mul_le_mul_of_nonneg_left (by linarith) mp.le
  have h7 : m * Q ≤ m * (48 / 13) := mul_le_mul_of_nonneg_left h1 mp.le
  have h8 : eps p * Q ≤ eps p * (48 / 13) := mul_le_mul_of_nonneg_left h1 ep.le
  have h9 : 0 < m * m := mul_pos mp mp
  have h10 : m * m ≤ m * (1 / 16) := mul_le_mul_of_nonneg_left (by linarith) mp.le
  rw [abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]

theorem T_bounds (R : Rel p k) {t : ℝ} (h1 : 9 * mm p k < t) (h2 : t < 11.1 * mm p k) {T : ℝ}
    (hT : -T = fl p (-t / (1 - 3 * mm p k))) :
    9 * mm p k < T ∧ T < 13.7 * mm p k ∧ 26 * (mm p k * mm p k) < T - t ∧ T - t < 41.2 * (mm p k * mm p k) := by
  have m16 := R.m16; have mp := R.mpos; have em := R.em; have ep := R.epos; have e4 := R.e_le
  have h3 := fl_err p (-t / (1 - 3 * mm p k))
  rw [← hT] at h3
  set m := mm p k
  have hd : 0 < 1 - 3 * m := by linarith
  have hW : t / (1 - 3 * m) * (1 - 3 * m) = t := by field_simp
  have w1 : t / (1 - 3 * m) ≤ 16 / 13 * t := by rw [div_le_iff₀ hd]; nlinarith
  have w2 : t ≤ t / (1 - 3 * m) := by rw [le_div_iff₀ hd]; nlinarith
  rw [neg_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ t / (1 - 3 * m))] at h3
  set W := t / (1 - 3 * m)
  have h4 : W = t + 3 * (m * W) := by linear_combination hW
  have w3 : W ≤ 13.6616 * m := by linarith
  have h5 : m * (9 * m) ≤ m * W := mul_le_mul_of_nonneg_left (by linarith) mp.le
  have h7 : m * W ≤ m * (13.6616 * m) := mul_le_mul_of_nonneg_left w3 mp.le
  have h8 : eps p * W ≤ m * m / 256 * 1 := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have h9 : 0 < m * m := mul_pos mp mp
  have h10 : m * m ≤ m * (1 / 16) := mul_le_mul_of_nonneg_left (by linarith) mp.le
  rw [abs_le] at h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h3.1, h3.2]

/-- `d₂ = -q` with `q = δt + g`. -/
theorem q_bounds (R : Rel p k) {θ : ℝ} (h1 : 9 * mm p k < θ - 3) (h2 : θ - 3 < 11.1 * mm p k) :
    0 < fl p (δ p k * θ) - 3 * δ p k ∧ fl p (δ p k * θ) - 3 * δ p k < 7 * (mm p k * sg p k) := by
  have m16 := R.m16; have mp := R.mpos; have ep := R.epos; have e4 := R.e_le; have sp := R.spos
  have h3 := fl_err p (δ p k * θ)
  rw [δ_eq] at *
  set m := mm p k
  set s := sg p k
  have a1 : s * (9 * m) < s * (θ - 3) := mul_lt_mul_of_pos_left h1 sp
  have a2 : s * (θ - 3) < s * (11.1 * m) := mul_lt_mul_of_pos_left h2 sp
  have a3 : s * m ≤ s * (1 / 16) := mul_le_mul_of_nonneg_left (by linarith) sp.le
  have a4 : 0 < s * m := mul_pos sp mp
  have a5 : 0 < 5 / 8 * s * θ := by nlinarith
  rw [abs_of_pos a5, abs_le] at h3
  have a6 : eps p * (5 / 8 * s * θ) ≤ m / 4096 * (4 * s) :=
    mul_le_mul (by linarith) (by linarith) a5.le (by positivity)
  constructor <;> linarith [h3.1, h3.2]

end MSM
