import CRIT.LowDim
import CRIT.ExOneTwo
import CRIT.ExThree
import CRIT.ExFour
import CRIT.ExFive
import CRIT.ExSixB

/-! The bounds in the low-dimensional cases are sharp; axioms of all the main theorems. -/

universe u

namespace TRACE216

/-- The bound `d ≤ 1` for generically Gorenstein rings cannot be raised, for either part: there are
domains (so generically Gorenstein) of dimension two, over any field, where the part fails. -/
theorem sharp (k : Type u) [Field k] :
    (ringKrullDim (E3.R k) = (2 : ℕ) ∧ IsCM (E3.R k) ∧ IsCanonical (E3.R k) 2 (E3.W k) ∧
      (∀ p : PrimeSpectrum (E3.R k), p.asIdeal.height = 0 → IsGor (Localization.AtPrime p.asIdeal)) ∧
      ¬ ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module (E3.R k) M),
        Module.Finite (E3.R k) M ∧ traceIdeal (E3.R k) (E3.W k) = annExt (E3.R k) M (E3.R k) (2 + 1)) ∧
    (ringKrullDim (E4.R k) = (2 : ℕ) ∧ IsCM (E4.R k) ∧ IsCanonical (E4.R k) 2 (E4.W k) ∧
      (∀ p : PrimeSpectrum (E4.R k), p.asIdeal.height = 0 → IsGor (Localization.AtPrime p.asIdeal)) ∧
      ∃ h : ℕ, codimNG (E4.R k) = h ∧ ∀ (T : Type u) [AddCommGroup T] [Module (E4.R k) T],
        IsTranspose (E4.R k) (E4.W k) T →
        traceIdeal (E4.R k) (E4.W k) ≠ annExt (E4.R k) T (E4.R k) (h + 1)) := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := E3.main k
  obtain ⟨b1, b2, b3, b4, -, b5⟩ := E4.main k
  exact ⟨⟨a2, a3, a4, genGor_of_domain, a5⟩, ⟨b2, b3, b4, genGor_of_domain, b5⟩⟩

end TRACE216

open TRACE216
#check @theoremA
#check @theoremB
#check @corollaryB1
#check @corollaryB1_radical
#check @theoremC
#check @E1.main
#check @E2.main
#check @E3.main
#check @E4.main
#check @E5.main
#check @E6.main
#print axioms fullStatement
#print axioms theoremA
#print axioms theoremB
#print axioms theoremB_all
#print axioms corollaryB1
#print axioms corollaryB1_radical
#print axioms theoremC
#print axioms lowDim_zero
#print axioms lowDim_one
#print axioms lowDim_two
#print axioms sharp
#print axioms exists_transpose
#print axioms E1.main
#print axioms E2.main
#print axioms E3.main
#print axioms E4.main
#print axioms E5.main
#print axioms E6.main
