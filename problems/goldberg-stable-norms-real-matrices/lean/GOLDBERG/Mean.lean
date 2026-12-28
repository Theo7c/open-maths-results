import GOLDBERG.Defs

/-! # Means over the circle: Parseval for short sums, and a product estimate -/

open Complex MeasureTheory
open scoped Real ComplexConjugate

namespace GOLDBERG

theorem integral_exp_int (m : ℤ) :
    (∫ θ in (0 : ℝ)..2 * π, exp (m * I * θ)) = if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : (m : ℂ) * I * ((2 * π : ℝ) : ℂ) = m * (2 * π * I) := by push_cast; ring
    rw [this, exp_int_mul_two_pi_mul_I]; simp

/-- Parseval for a finite sum. -/
theorem parseval (M : ℕ) (c : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..2 * π, ‖∑ j ∈ Finset.range M, c j * exp (-(j * I * θ))‖ ^ 2)
      = 2 * π * ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 := by
  have e : ∀ θ : ℝ, ((‖∑ j ∈ Finset.range M, c j * exp (-(j * I * θ))‖ ^ 2 : ℝ) : ℂ)
      = ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        c j * conj (c k) * exp (((k - j : ℤ) : ℂ) * I * θ) := by
    intro θ
    rw [ofReal_pow, ← mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have : conj (exp (-(k * I * θ))) = exp (k * I * θ) := by
      rw [← exp_conj]; simp
    rw [map_mul, this]
    have : exp (((k - j : ℤ) : ℂ) * I * θ) = exp (-(j * I * θ)) * exp (k * I * θ) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have : ((∫ θ in (0 : ℝ)..2 * π, ‖∑ j ∈ Finset.range M, c j * exp (-(j * I * θ))‖ ^ 2 : ℝ) : ℂ)
      = ((2 * π * ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · have e3 : ((2 * π * ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 : ℝ) : ℂ)
          = ∑ j ∈ Finset.range M, 2 * (π : ℂ) * (‖c j‖ : ℂ) ^ 2 := by
        push_cast; rw [Finset.mul_sum]
      rw [e3]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_const_mul, integral_exp_int]
        rw [Finset.sum_eq_single j]
        · rw [ite_eq_left (sub_self _), mul_conj']; ring
        · intro k _ hk
          rw [ite_eq_right (by omega), mul_zero]
        · exact fun h => absurd hj h
      · intro k _
        apply Continuous.intervalIntegrable; fun_prop
    · intro j _
      apply Continuous.intervalIntegrable; fun_prop
  exact_mod_cast this

theorem prod_bound {ι : Type*} (s : Finset ι) (K : ι → ℂ) (h : ∀ i ∈ s, ‖K i‖ ≤ 1) :
    ‖∏ i ∈ s, (1 - K i)‖ ≤ 2 ^ s.card ∧
    ‖1 - ∏ i ∈ s, (1 - K i)‖ ≤ 2 ^ s.card * ∑ i ∈ s, ‖K i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hK := h i (Finset.mem_insert_self _ _)
    have hS : 0 ≤ ∑ i ∈ s, ‖K i‖ := by positivity
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    set P := ∏ i ∈ s, (1 - K i)
    set p : ℝ := 2 ^ s.card
    have hp : 0 ≤ p := by positivity
    constructor
    · rw [norm_mul]
      have : ‖1 - K i‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      calc _ ≤ 2 * p := by gcongr
        _ = _ := by ring
    · have e : 1 - (1 - K i) * P = (1 - P) + K i * P := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : ‖K i‖ * ‖P‖ ≤ ‖K i‖ * p := by gcongr
      nlinarith [mul_nonneg hp hS, mul_nonneg hp (norm_nonneg (K i))]

end GOLDBERG
