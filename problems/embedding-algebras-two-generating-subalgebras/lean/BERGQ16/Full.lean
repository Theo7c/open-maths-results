import BERGQ16.Main
import BERGQ16.WMain

/-! # Question 16: both halves joined -/
namespace BERGQ16
universe u

/-- The two halves use the same notion of a good algebra. -/
theorem good_iff (k A : Type u) [Field k] [Ring A] [Algebra k A] : Good k A ↔ W.Good k A := Iff.rfl

/-- **Bergman's Question 16, answer yes** for every nonzero `A₀`. No hypothesis is left over. -/
theorem question16 : Statement.{u} :=
  statement_of_good fun k A₁ A₂ A₀ _ _ _ _ _ _ _ _ g r h =>
    W.theoremW k A₁ A₂ A₀ ((good_iff k A₁).1 g) r h

end BERGQ16
#print axioms BERGQ16.question16
#print axioms BERGQ16.W.theoremW
