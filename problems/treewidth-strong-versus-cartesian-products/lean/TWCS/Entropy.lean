import Mathlib

/-!
# Lemma 2: the matching bound

Finite entropy only, for unnormalised weights. A weight of maximum entropy with four given pair marginals
exists by compactness; comparing it with two resampled weights gives the inequality of Lemma 1 directly.
-/

open Finset Real

namespace TWCS

local notation "η" => Real.negMulLog

section two
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Subadditivity of entropy, unnormalised. -/
theorem ent_sub (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) :
    ∑ a, ∑ b, η (p a b) + η (∑ a, ∑ b, p a b) ≤ ∑ a, η (∑ b, p a b) + ∑ b, η (∑ a, p a b) := by
  set r : A → ℝ := fun a => ∑ b, p a b with hr
  set c : B → ℝ := fun b => ∑ a, p a b with hc
  set t : ℝ := ∑ a, ∑ b, p a b with ht
  have hr0 : ∀ a, 0 ≤ r a := fun a => sum_nonneg fun b _ => hp a b
  have hc0 : ∀ b, 0 ≤ c b := fun b => sum_nonneg fun a _ => hp a b
  have ht0 : 0 ≤ t := sum_nonneg fun a _ => hr0 a
  have hrt : ∑ a, r a = t := rfl
  have hct : ∑ b, c b = t := by rw [ht, sum_comm]
  have hpr : ∀ a b, p a b ≤ r a := fun a b =>
    single_le_sum (f := fun b => p a b) (fun b _ => hp a b) (mem_univ b)
  have hpc : ∀ a b, p a b ≤ c b := fun a b =>
    single_le_sum (f := fun a => p a b) (fun a _ => hp a b) (mem_univ a)
  have hra : ∀ a, r a ≤ t := fun a => single_le_sum (f := r) (fun a _ => hr0 a) (mem_univ a)
  have key : ∀ a b, η (p a b) ≤
      r a * c b / t - p a b - (p a b * log (r a) + p a b * log (c b) - p a b * log t) := by
    intro a b
    rcases (hp a b).eq_or_lt with h | h
    · rw [← h]; simp; have := hr0 a; have := hc0 b; positivity
    · have h1 : 0 < r a := h.trans_le (hpr a b)
      have h2 : 0 < c b := h.trans_le (hpc a b)
      have h3 : 0 < t := h1.trans_le (hra a)
      have h4 := Real.log_le_sub_one_of_pos (x := r a * c b / t / p a b) (by positivity)
      rw [Real.log_div (by positivity) h.ne', Real.log_div (by positivity) h3.ne',
        Real.log_mul h1.ne' h2.ne'] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 h.le
      have h6 : p a b * (r a * c b / t / p a b - 1) = r a * c b / t - p a b := by field_simp
      rw [h6] at h5
      simp only [Real.negMulLog]
      linarith
  have s1 : ∑ a, ∑ b, r a * c b / t = t := by
    rcases ht0.eq_or_lt with h | h
    · simp [← h]
    · simp_rw [← sum_div, ← mul_sum, ← sum_mul, hrt, hct]; field_simp
  have s2 : ∑ a, ∑ b, p a b * log (r a) = -∑ a, η (r a) := by
    simp_rw [← sum_mul, Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]; rfl
  have s3 : ∑ a, ∑ b, p a b * log (c b) = -∑ b, η (c b) := by
    rw [sum_comm]
    simp_rw [← sum_mul, Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]; rfl
  have s4 : ∑ a, ∑ b, p a b * log t = -η t := by
    simp_rw [← sum_mul, Real.negMulLog, neg_mul, neg_neg]; rfl
  have := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => key a b
  simp only [sum_sub_distrib, sum_add_distrib, s1, s2, s3, s4] at this
  have e : ∑ a, ∑ b, p a b = t := rfl
  rw [e] at this
  linarith

/-- Entropy of an independent coupling, unnormalised. -/
theorem ent_indep (r : A → ℝ) (c : B → ℝ) (t : ℝ) (hr : ∀ a, 0 ≤ r a) (hc : ∀ b, 0 ≤ c b) (hrt : ∑ a, r a = t)
    (hct : ∑ b, c b = t) :
    ∑ a, ∑ b, η (r a * c b / t) = ∑ a, η (r a) + ∑ b, η (c b) - η t := by
  by_cases ht : t = 0
  · subst ht
    have h1 : ∀ a, r a = 0 := fun a => (sum_eq_zero_iff_of_nonneg fun a _ => hr a).1 hrt a (mem_univ a)
    have h2 : ∀ b, c b = 0 := fun b => (sum_eq_zero_iff_of_nonneg fun b _ => hc b).1 hct b (mem_univ b)
    simp [h1, h2]
  · have key : ∀ a b, η (r a * c b / t) =
        η (r a) * (c b / t) + r a / t * η (c b) + r a * (c b / t) * log t := by
      intro a b
      by_cases h1 : r a = 0
      · simp [h1]
      by_cases h2 : c b = 0
      · simp [h2]
      simp only [Real.negMulLog]
      rw [Real.log_div (mul_ne_zero h1 h2) ht, Real.log_mul h1 h2]
      field_simp
      ring
    simp_rw [key, sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_mul, ← sum_div, hrt, hct]
    simp only [Real.negMulLog]
    field_simp
    ring

end two

end TWCS
