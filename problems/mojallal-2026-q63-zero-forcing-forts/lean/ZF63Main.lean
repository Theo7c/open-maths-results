/- Main theorem: Question 6.3 of arXiv:2612.08785v1 has a negative answer. -/
import ZF63FortNumber
import ZF63Fractional

namespace ZF63

/-! ## Main theorem -/

attribute [local instance] Lean.Grind.Semiring.natCast

/-- There is a finite simple graph with `Z* = Z` (over every linearly ordered field, so in
particular over ℚ and ℝ) and `2 ft < Z`. -/
theorem question_6_3_counterexample :
    ∃ (n : Nat) (G : Graph n) (z f : Nat), IsZ G z ∧ IsFortNumber G f ∧
      (∀ (K : Type u) [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
        [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K], IsZStar K G (z : K)) ∧
      2 * f < z := by
  refine ⟨43, H, 3, 1, z_H, ft_H, ?_, by decide⟩
  intro K _ _ _ _ _ _
  have : ((3 : Nat) : K) = 3 := by grind
  rw [this]; exact zstar_H

/-- Question 6.3 of arXiv:2612.08785v1 has answer NO. -/
theorem question_6_3_answer_no :
    ¬ ∀ (n : Nat) (G : Graph n) (z f : Nat), IsZ G z → IsFortNumber G f →
      IsZStar Rat G (z : Rat) → z ≤ 2 * f := by
  intro h
  obtain ⟨n, G, z, f, hz, hf, hs, hlt⟩ := question_6_3_counterexample.{0}
  have := h n G z f hz hf (hs Rat)
  omega

end ZF63

#print axioms ZF63.question_6_3_counterexample
#print axioms ZF63.question_6_3_answer_no
