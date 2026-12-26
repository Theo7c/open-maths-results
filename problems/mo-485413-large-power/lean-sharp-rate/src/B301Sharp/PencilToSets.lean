/- Bridge D4, part 2: from the pencil of `W` to the events of Theorem 1. The right-hand sides are,
word for word, the conditions defining `GoodSet d` and `NonrealSet d` in SharpTarget.lean (with
`cpoly v` written out); that file is not imported because it still contains the open targets. -/
import B301Sharp.TwoCluster
import B301Sharp.CharpolyWish

open Matrix Finset B301 Polynomial
open OMA.S_mo_485413_large_power

namespace B301Sharp

variable {d : ℕ}

/-- The characteristic polynomial of `A` over `ℂ` is the pencil polynomial of `W`. -/
theorem cpoly_eq_pencilPoly (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) :
    (matA v).charpoly.map (algebraMap ℝ ℂ) = pencilPoly (wish x) := by
  unfold pencilPoly
  rw [charpoly_matA_wish x c v hx]

/-- `Good_d` read off from `W`. -/
theorem good_iff (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) :
    GoodPoly (pencilPoly (wish x)) ↔
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ((matA v).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity (r : ℂ) = 1 ∧
        ∀ z : ℂ, ((matA v).charpoly.map (algebraMap ℝ ℂ)).IsRoot z → z ≠ (r : ℂ) → ‖z‖ < r := by
  rw [← cpoly_eq_pencilPoly x c v hx]
  exact Iff.rfl

/-- `N_d` read off from `W`. -/
theorem nonreal_iff (x : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (v : Fin d → UnitSphere d)
    (hx : HasDirections x c v) :
    NonrealPoly (pencilPoly (wish x)) ↔
      ∃ z₀ : ℂ, z₀.im ≠ 0 ∧
        ((matA v).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity z₀ = 1 ∧
        ∀ z : ℂ, ((matA v).charpoly.map (algebraMap ℝ ℂ)).IsRoot z → z ≠ z₀ →
          z ≠ (starRingEnd ℂ) z₀ → ‖z‖ < ‖z₀‖ := by
  rw [← cpoly_eq_pencilPoly x c v hx]
  exact Iff.rfl

end B301Sharp

#print axioms B301Sharp.cpoly_eq_pencilPoly
#print axioms B301Sharp.good_iff
#print axioms B301Sharp.nonreal_iff
