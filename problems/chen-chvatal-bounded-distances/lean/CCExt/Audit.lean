import CCExt.Main
import CCExt.NonVacuous

/-! # Audit: the theorem with every project definition written out, and the axioms used -/

universe u

example : ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ (V : Type u) [MetricSpace V] [Fintype V],
    n₀ ≤ Fintype.card V →
    {d : ℝ | ∃ a b : V, a ≠ b ∧ d = dist a b}.ncard ≤ k →
    (Fintype.card V : ℝ) ^ (1 + 1 / (20 * 9 ^ k) : ℝ) ≤
      ({L : Set V | ∃ a b : V, a ≠ b ∧ L = {x | x = a ∨ x = b ∨
        (dist a b + dist b x = dist a x ∨ dist b x + dist x a = dist b a ∨
          dist x a + dist a b = dist x b)}}.ncard : ℝ) :=
  CCExt.main

#print axioms CCExt.main
#print axioms CCExt.exists_gamma
#print axioms CCExt.chen_chvatal_large
#print axioms CCExt.nonvacuous
