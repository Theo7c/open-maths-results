import NoDiam.Main

/-! # Audit: the theorems with every project definition written out, and the axioms used -/

universe u

/-- The main theorem. -/
example : ∀ k : ℕ, 1 ≤ k → ∀ (V : Type u) [MetricSpace V] [Fintype V],
    2 * k * 3 ^ k ≤ Fintype.card V →
    {d : ℝ | ∃ a b : V, a ≠ b ∧ d = dist a b}.ncard ≤ k →
    (Fintype.card V : ℝ) ^ (12 / 11 : ℝ) /
        (67 * (k : ℝ) ^ (2 / 11 : ℝ) * (3 : ℝ) ^ (12 * (k : ℝ) / 11)) ≤
      max ({L : Set V | ∃ a b : V, a ≠ b ∧ L = {x | x = a ∨ x = b ∨
        (dist a b + dist b x = dist a x ∨ dist b x + dist x a = dist b a ∨
          dist x a + dist a b = dist x b)}}.ncard : ℝ) ((k : ℝ) ^ 2) :=
  NoDiam.main

/-- Consequence (a). -/
example : ∀ k : ℕ, 1 ≤ k →
    0 < 1 / (67 * (k : ℝ) ^ (2 / 11 : ℝ) * (3 : ℝ) ^ (12 * (k : ℝ) / 11)) ∧
    ∃ n₀ : ℕ, ∀ (V : Type u) [MetricSpace V] [Fintype V],
    n₀ ≤ Fintype.card V →
    {d : ℝ | ∃ a b : V, a ≠ b ∧ d = dist a b}.ncard ≤ k →
    1 / (67 * (k : ℝ) ^ (2 / 11 : ℝ) * (3 : ℝ) ^ (12 * (k : ℝ) / 11)) *
        (Fintype.card V : ℝ) ^ (12 / 11 : ℝ) ≤
      ({L : Set V | ∃ a b : V, a ≠ b ∧ L = {x | x = a ∨ x = b ∨
        (dist a b + dist b x = dist a x ∨ dist b x + dist x a = dist b a ∨
          dist x a + dist a b = dist x b)}}.ncard : ℝ) :=
  NoDiam.consequence_a

/-- Consequence (b). -/
example : ∀ k : ℕ, 1 ≤ k → ∀ (V : Type u) [MetricSpace V] [Fintype V],
    67 ^ 11 * k ^ 2 * 3 ^ (12 * k) ≤ Fintype.card V →
    {d : ℝ | ∃ a b : V, a ≠ b ∧ d = dist a b}.ncard ≤ k →
    Fintype.card V < {L : Set V | ∃ a b : V, a ≠ b ∧ L = {x | x = a ∨ x = b ∨
        (dist a b + dist b x = dist a x ∨ dist b x + dist x a = dist b a ∨
          dist x a + dist a b = dist x b)}}.ncard :=
  NoDiam.consequence_b

#print axioms NoDiam.main
#print axioms NoDiam.consequence_a
#print axioms NoDiam.consequence_b
#print axioms NoDiam.nonvacuity
