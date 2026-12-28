import BDIM.Refine
import BDIM.Upper

/-! # Theorem 7.1 and the order of magnitude of `bdim (B_n)` -/

namespace BDIM

open Finset

/-- **Theorem 7.1.** -/
theorem lowerBound : LowerBound := by
  rintro n d α hα hα' ⟨L, φ, h⟩
  have hk := eight_lt_kap hα hα'
  have hk0 : 0 < kap α := by linarith
  have key := refine_bound (fun A B : Finset (Fin n) => A ⊆ B) (K := 2 ^ n) hα
    (lt_one_of_lt hα').le (by linarith) d L φ univ univ
    (fun A _ B _ => h A B)
    (fun U _ V _ hR => by exact_mod_cast rect_le n U V hR)
  rw [cnt_subset] at key
  have hc : (#(univ : Finset (Finset (Fin n))) : ℝ) = 2 ^ n := by simp
  rw [hc] at key
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) key
  have l2 : Real.logb 2 ((2 : ℝ) ^ n) = n := by rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_mul (by positivity) (by positivity), l2, Real.logb_pow, Real.logb_pow] at hl
  have hpos : 0 < Real.logb 2 (kap α) := Real.logb_pos (by norm_num) (by linarith)
  change (n : ℝ) * (Real.logb 2 3 - 1 - α) / Real.logb 2 (kap α) ≤ d
  rw [div_le_iff₀ hpos]
  linarith

lemma alpha_ok : (11 / 20 : ℝ) < Real.logb 2 3 - 1 := by
  have h : (31 : ℝ) / 20 < Real.logb 2 3 := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ 31) < Real.logb 2 ((3 : ℝ) ^ 20) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    push_cast at h1
    linarith
  linarith

/-- The minimum in the definition of `bdim (B_n)` is attained. -/
theorem bdim_attained (n : ℕ) : HasBooleanRealizer (Lat n) (bdim (Lat n)) :=
  Nat.sInf_mem (s := {d | HasBooleanRealizer (Lat n) d}) ⟨n, upperBound n⟩

/-- **`bdim (B_n) = Θ(n)`.** -/
theorem orderOfMagnitude : OrderOfMagnitude := by
  refine ⟨bdim_attained, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    have : bdim (Lat n) ≤ n := Nat.sInf_le (upperBound n)
    simpa using this
  · have hk := eight_lt_kap (α := 11 / 20) (by norm_num) alpha_ok
    have hpos : 0 < Real.logb 2 (kap (11 / 20)) := Real.logb_pos (by norm_num) (by linarith)
    have hc : 0 < Real.logb 2 3 - 1 - 11 / 20 := by linarith [alpha_ok]
    refine Asymptotics.IsBigO.of_bound
      (Real.logb 2 (kap (11 / 20)) / (Real.logb 2 3 - 1 - 11 / 20))
      (Filter.Eventually.of_forall fun n => ?_)
    have h : (n : ℝ) * (Real.logb 2 3 - 1 - 11 / 20) / Real.logb 2 (kap (11 / 20))
        ≤ bdim (Lat n) := lowerBound n _ (11 / 20) (by norm_num) alpha_ok (bdim_attained n)
    rw [Real.norm_natCast, Real.norm_natCast, div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [div_le_iff₀ hpos] at h
    linarith

end BDIM

#print axioms BDIM.lowerBound
#print axioms BDIM.upperBound
#print axioms BDIM.orderOfMagnitude
