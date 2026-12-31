import BDIM.Main

/-! # The numerical constant of the written proof: `α = 0.52` gives `0.0126 n` -/

namespace BDIM

/-- The lower-bound formula of Theorem 7.1 at `α = 0.52`, divided by `n`. -/
noncomputable def c52 : ℝ :=
  (Real.logb 2 3 - 1 - 13 / 25) / Real.logb 2 (2 / ((4 : ℝ) ^ (13 / 25 : ℝ) - 2))

/-- Every Boolean realizer of `B_n` has size at least `0.0126 n`. -/
def NumericBound : Prop :=
  ∀ n d : ℕ, HasBooleanRealizer (Lat n) d → (126 / 10000 : ℝ) * n ≤ d

/-- `bdim (B_n) ≥ 0.0126 n`. -/
def NumericBdim : Prop := ∀ n : ℕ, (126 / 10000 : ℝ) * n ≤ bdim (Lat n)

/-- "About 0.0126": the formula's value at `α = 0.52` lies strictly between `0.0126` and
`0.01261`. -/
def Rounding : Prop := (126 / 10000 : ℝ) < c52 ∧ c52 < 1261 / 100000

lemma logb_two_le {x : ℝ} {p q : ℕ} (hq : 0 < q) (hx : 0 < x) (h : x ^ q ≤ 2 ^ p) :
    Real.logb 2 x ≤ p / q := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hx q) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  rw [le_div_iff₀ (by exact_mod_cast hq), mul_comm]
  exact this

lemma le_logb_two {x : ℝ} {p q : ℕ} (hq : 0 < q) (h : (2 : ℝ) ^ p ≤ x ^ q) :
    (p : ℝ) / q ≤ Real.logb 2 x := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : (0 : ℝ) < 2 ^ p) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  rw [div_le_iff₀ (by exact_mod_cast hq), mul_comm (Real.logb 2 x)]
  exact this

/-- `κ` at `α = 0.52` is `1 / (2^(1/25) - 1)`, which lies between `1/0.028114` and `1/0.028113`. -/
lemma kap52 : (1000000 / 28114 : ℝ) ≤ 2 / ((4 : ℝ) ^ (13 / 25 : ℝ) - 2) ∧
    2 / ((4 : ℝ) ^ (13 / 25 : ℝ) - 2) ≤ 1000000 / 28113 := by
  set r : ℝ := (2 : ℝ) ^ (1 / 25 : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr25 : r ^ 25 = 2 := by
    rw [hr, one_div]
    exact Real.rpow_inv_natCast_pow (x := 2) (by norm_num) (n := 25) (by norm_num)
  have h4 : (4 : ℝ) ^ (13 / 25 : ℝ) = 2 * r := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (13 / 25) = 1 + 1 / 25 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have lo : (1028113 / 1000000 : ℝ) < r := by
    refine lt_of_pow_lt_pow_left₀ 25 hr0 ?_
    rw [hr25]; norm_num
  have hi : r < (1028114 / 1000000 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 25 (by norm_num) ?_
    rw [hr25]; norm_num
  rw [h4]
  have hpos : 0 < 2 * r - 2 := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

theorem rounding : Rounding := by
  obtain ⟨klo, khi⟩ := kap52
  set k : ℝ := 2 / ((4 : ℝ) ^ (13 / 25 : ℝ) - 2) with hk
  have k0 : 0 < k := lt_of_lt_of_le (by norm_num) klo
  have n1 : (2 : ℕ) ^ 1054 ≤ 3 ^ 665 := by decide +kernel
  have n2 : (3 : ℕ) ^ 971 ≤ 2 ^ 1539 := by decide +kernel
  have n3 : (1000000 : ℕ) ^ 1000 ≤ 2 ^ 5153 * 28113 ^ 1000 := by decide +kernel
  have n4 : 2 ^ 5152 * (28114 : ℕ) ^ 1000 ≤ 1000000 ^ 1000 := by decide +kernel
  have L1 : (1054 : ℝ) / 665 ≤ Real.logb 2 3 := by
    exact_mod_cast le_logb_two (x := 3) (p := 1054) (q := 665) (by norm_num) (by exact_mod_cast n1)
  have L2 : Real.logb 2 3 ≤ (1539 : ℝ) / 971 := by
    exact_mod_cast logb_two_le (x := 3) (p := 1539) (q := 971) (by norm_num) (by norm_num)
      (by exact_mod_cast n2)
  have K1 : Real.logb 2 k ≤ (5153 : ℝ) / 1000 := by
    have h' : (1000000 / 28113 : ℝ) ^ 1000 ≤ 2 ^ 5153 := by
      rw [div_pow, div_le_iff₀ (pow_pos (by norm_num) _)]
      exact_mod_cast n3
    have h : k ^ 1000 ≤ 2 ^ 5153 := (pow_le_pow_left₀ k0.le khi 1000).trans h'
    exact_mod_cast logb_two_le (p := 5153) (q := 1000) (by norm_num) k0 h
  have K2 : (5152 : ℝ) / 1000 ≤ Real.logb 2 k := by
    have h' : (2 : ℝ) ^ 5152 ≤ (1000000 / 28114 : ℝ) ^ 1000 := by
      rw [div_pow, le_div_iff₀ (pow_pos (by norm_num) _)]
      exact_mod_cast n4
    have h : (2 : ℝ) ^ 5152 ≤ k ^ 1000 := h'.trans (pow_le_pow_left₀ (by norm_num) klo 1000)
    exact_mod_cast le_logb_two (p := 5152) (q := 1000) (by norm_num) h
  have kp : 0 < Real.logb 2 k := lt_of_lt_of_le (by norm_num) K2
  unfold Rounding c52
  rw [← hk]
  constructor
  · rw [lt_div_iff₀ kp]; linarith
  · rw [div_lt_iff₀ kp]; linarith

theorem numericBound : NumericBound := by
  intro n d h
  have hα : (13 / 25 : ℝ) < Real.logb 2 3 - 1 := lt_trans (by norm_num) alpha_ok
  have key := lowerBound n d (13 / 25) (by norm_num) hα h
  rw [mul_div_assoc] at key
  change (n : ℝ) * c52 ≤ d at key
  refine le_trans ?_ key
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left rounding.1.le (Nat.cast_nonneg n)

theorem numericBdim : NumericBdim := fun n => numericBound n _ (bdim_attained n)

/-! ### Non-vacuity: the hypotheses can be met and the bound has content -/

/-- `B_80` has realizers, and its Boolean dimension is between 2 and 80. -/
example : HasBooleanRealizer (Lat 80) (bdim (Lat 80)) ∧ 2 ≤ bdim (Lat 80) ∧ bdim (Lat 80) ≤ 80 := by
  refine ⟨bdim_attained 80, ?_, Nat.sInf_le (upperBound 80)⟩
  have h := numericBdim 80
  by_contra hc
  have : (bdim (Lat 80) : ℝ) ≤ 1 := by exact_mod_cast (by omega : bdim (Lat 80) ≤ 1)
  norm_num at h
  linarith

end BDIM

#print axioms BDIM.rounding
#print axioms BDIM.numericBound
#print axioms BDIM.numericBdim
