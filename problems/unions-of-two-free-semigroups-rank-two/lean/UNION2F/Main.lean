import UNION2F.LemmaA
import UNION2F.Divisors

/-! # Question 5.2 of arXiv:1205.6169v2: (a) yes, (b) no -/

namespace UNION2F

universe u

/-- Theorem 2: every disjoint union of two free semigroups of rank 2 is residually finite. -/
theorem residuallyFinite (S : Type u) [Semigroup S] (h : IsUnionOfTwoFree S) :
    ResiduallyFinite S := by
  obtain ⟨F, G, ℓ, hd⟩ := h.dec
  by_cases N : NoFix F G
  · exact residuallyFinite_of_noFix hd N
  · unfold NoFix at N
    push Not at N
    obtain ⟨x, hx, y, hy, hN⟩ := N
    by_cases h1 : x * y = x
    · exact residuallyFinite_of_fix hd hx hy h1
    by_cases h2 : y * x = x
    · exact .of_op (residuallyFinite_of_fix hd.op (x := MulOpposite.op x) (y := MulOpposite.op y)
        hx hy (by rw [← MulOpposite.op_mul, h2]))
    by_cases h3 : y * x = y
    · exact residuallyFinite_of_fix hd.swap hy hx h3
    · exact .of_op (residuallyFinite_of_fix hd.swap.op (x := MulOpposite.op y)
        (y := MulOpposite.op x) hy hx (by rw [← MulOpposite.op_mul, hN h1 h2 h3]))

/-- Theorem 1: the explicit example. -/
theorem example_properties :
    IsUnionOfTwoFree Ex ∧ ¬ FinitelyPresented Ex ∧ ResiduallyFinite Ex :=
  ⟨Ex.isUnion, Ex.not_fp, residuallyFinite Ex Ex.isUnion⟩

theorem partA : PartA := ⟨Ex, inferInstance, Ex.isUnion, Ex.not_fp⟩

theorem partB : PartB.{u} := fun ⟨S, _, h, hn⟩ => hn (residuallyFinite S h)

end UNION2F

#print axioms UNION2F.partA
#print axioms UNION2F.partB
#print axioms UNION2F.residuallyFinite
#print axioms UNION2F.example_properties
#print axioms UNION2F.Ex.ρ_ker
#print axioms UNION2F.FinitelyPresented.change
