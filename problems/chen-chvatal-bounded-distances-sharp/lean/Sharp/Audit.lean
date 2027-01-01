import Sharp.Main
import CCExt.NonVacuous

/-! Each statement expands the metric lines and the distance set, with no
assumptions about universality, integrality, or aspect ratio. -/

universe u

namespace Sharp.Audit

/-- The line count is a count of point sets, irrespective of generator choices. -/
theorem explicit_bound (k : ℕ) (hk : 1 ≤ k) (V : Type u) [MetricSpace V] [Fintype V]
    (hn : 2 ≤ Fintype.card V)
    (h : {d : ℝ | ∃ a b : V, a ≠ b ∧ d = dist a b}.ncard ≤ k) :
    (Fintype.card V : ℝ)^(4/3:ℝ) / (180^(4/3:ℝ) * (k:ℝ)^(7/3:ℝ)) ≤
    ({L : Set V | ∃ a b : V, a ≠ b ∧ L = {x | x = a ∨ x = b ∨
      (dist a b + dist b x = dist a x ∨ dist b x + dist x a = dist b a ∨
        dist x a + dist a b = dist x b)}}.ncard : ℝ) :=
  Sharp.main k hk V hn h

/-- The constant can be chosen before the space, its size, or its distance values. -/
theorem conjecture_1_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [MetricSpace V] [Fintype V],
      2 ≤ Fintype.card V →
      {d : ℝ | ∃ a b : V, a ≠ b ∧ d = dist a b}.ncard ≤ k →
      c * (Fintype.card V : ℝ)^(4/3:ℝ) ≤
      ({L : Set V | ∃ a b : V, a ≠ b ∧ L = {x | x = a ∨ x = b ∨
        (dist a b + dist b x = dist a x ∨ dist b x + dist x a = dist b a ∨
          dist x a + dist a b = dist x b)}}.ncard : ℝ) :=
  Sharp.fixed_distances k hk

/-- The earlier example attains exactly k distances for every size n > k. -/
theorem examples (k n : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    ∃ (V : Type) (_ : MetricSpace V) (_ : Fintype V),
      Fintype.card V = n ∧ {d : ℝ | ∃ a b : V, a ≠ b ∧ d = dist a b}.ncard = k :=
  CCExt.nonvacuous k n hk hn

#print axioms Sharp.polynomial
#print axioms Sharp.main
#print axioms Sharp.fixed_distances
#print axioms Sharp.threshold
#print axioms explicit_bound
#print axioms conjecture_1_3
#print axioms examples

end Sharp.Audit
