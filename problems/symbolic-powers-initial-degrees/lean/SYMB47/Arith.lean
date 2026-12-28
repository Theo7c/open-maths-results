import Mathlib

/-! The counting step of the lower bound, and the ceiling. -/

namespace SYMB47

theorem floor_step {q e a j : ℕ} (hq : 1 ≤ q) :
    e * ((a + e * j) / (e * q)) ≤ a + e * (j / q) := by
  have h1 : e * q * ((a + e * j) / (e * q)) ≤ a + e * j := Nat.mul_div_le _ _
  have h2 : j + 1 ≤ q * (j / q + 1) := Nat.lt_mul_div_succ j hq
  generalize (a + e * j) / (e * q) = M at *
  generalize j / q = t at *
  rcases le_or_gt M t with h | h
  · exact (Nat.mul_le_mul_left e h).trans (Nat.le_add_left _ _)
  · obtain ⟨u, rfl⟩ : ∃ u, M = t + 1 + u := ⟨M - (t + 1), by omega⟩
    have h3 : j + (u + 1) ≤ q * (t + 1 + u) := by nlinarith
    have h4 := Nat.mul_le_mul_left e h3
    nlinarith

theorem count {r q e n m j : ℕ} (a : Fin r → ℕ) (hr : 1 ≤ r) (hq : 1 ≤ q) (he : q ≤ e)
    (hm : 1 ≤ m) (hn : (m - 1) * r + 1 ≤ n) (h : n ≤ ∑ l, (a l + e * j) / (e * q)) :
    q * m ≤ j + ∑ l, a l := by
  have h1 : e * n ≤ ∑ l, a l + r * (e * (j / q)) := by
    refine (Nat.mul_le_mul_left e h).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ => floor_step hq).trans ?_
    rw [Finset.sum_add_distrib]; simp
  have h2 : q * (j / q) ≤ j := Nat.mul_div_le _ _
  set t := j / q
  rcases le_or_gt m t with h3 | h3
  · have := Nat.mul_le_mul_left q h3
    omega
  · obtain ⟨v, rfl⟩ : ∃ v, m = t + 1 + v := ⟨m - (t + 1), by omega⟩
    rw [show t + 1 + v - 1 = t + v by omega] at hn
    have h4 := Nat.mul_le_mul_left e hn
    have h5 : e * v * 1 ≤ e * v * r := Nat.mul_le_mul_left _ hr
    have h6 : q * v ≤ e * v := Nat.mul_le_mul_right _ he
    nlinarith

theorem ceil_eq {r n m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (h1 : (m - 1) * r + 1 ≤ n)
    (h2 : n ≤ m * r) : ⌈(n / r : ℚ)⌉₊ = m := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  rw [Nat.ceil_eq_iff (by omega)]
  constructor
  · rw [lt_div_iff₀ hr']; exact_mod_cast h1
  · rw [div_le_iff₀ hr']; exact_mod_cast h2

theorem exists_ceil {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ∃ m, 1 ≤ m ∧ (m - 1) * r + 1 ≤ n ∧ n ≤ m * r := by
  refine ⟨(n - 1) / r + 1, Nat.le_add_left 1 _, ?_, ?_⟩
  · have := Nat.div_mul_le_self (n - 1) r
    simp only [Nat.add_sub_cancel]; omega
  · have := Nat.lt_div_mul_add (a := n - 1) hr
    rw [add_mul]; omega

end SYMB47
