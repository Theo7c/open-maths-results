import ROBIN.Negative
import ROBIN.Theorem2

/-! Final statements. The `Prop`s are in `Defs.lean`. -/
namespace RobinDisc

theorem robin_section11 : Section11 := section11
theorem robin_theorem1 : Theorem1 := theorem1
theorem robin_theorem2 : Theorem2 := theorem2

/-- The conjecture fails at every `α` in `(-∞,0) ∪ (0,α*)`, `α* = 2π j'²`. -/
theorem conjecture_false_below {j α : ℝ} (hj : IsFirstPosZero (deriv J1) j) (h0 : α ≠ 0)
    (h1 : α < 2 * Real.pi * j ^ 2) : ¬ DiscMinimises α := by
  rcases h0.lt_or_gt with h | h
  · intro H
    obtain ⟨-, hd, hl⟩ := theorem1 α h
    exact absurd (H _ hd) (not_le.2 hl)
  · obtain ⟨k, hk, H⟩ := theorem2
    have e : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · exact absurd hj.2.1 (hk.2.2 j hj.1 h)
      · exact h
      · exact absurd hk.2.1 (hj.2.2 k hk.1 h)
    subst e
    exact (H α h).2.2 h1

end RobinDisc

#print axioms RobinDisc.robin_section11
#print axioms RobinDisc.robin_theorem1
#print axioms RobinDisc.robin_theorem2
#print axioms RobinDisc.conjecture_false_below
#print axioms RobinDisc.alphaStar_bounds
#print axioms RobinDisc.FE_eq_F
