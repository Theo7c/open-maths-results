/- The theorem, with no open input: the three limits, the closed form and the two-sided bound.
It joins `B301Fin.Final` (conditional on `MainLower`, `MainUpper`) with `F4Final` (proves both). -/
import B301Fin.Final
import B301Sharp.F4Final

open MeasureTheory Filter Topology
open OMA.S_mo_485413_large_power B301Angle

namespace B301Sharp

/-- **Theorem 1.** -/
theorem theorem_one :
    Tendsto (fun d : ℕ => (d : ℝ) * (law d (NonrealSet d)).toReal) atTop (𝓝 B301Fin.cStar) ∧
    Tendsto (fun d : ℕ => (d : ℝ) * (1 - (law d (GoodSet d)).toReal)) atTop (𝓝 B301Fin.cStar) ∧
    Tendsto (fun d : ℕ => (d : ℝ) * (B301Fin.failLimsup d).toReal) atTop
      (𝓝 (B301Fin.cStar / 2)) :=
  B301Fin.conditional_limits mainLower mainUpper

/-- **The limit of `d F(d)`.** -/
theorem sharp_limit :
    Tendsto (fun d : ℕ => (d : ℝ) * (limsup (fun s : ℕ => failProb d s) atTop).toReal) atTop
      (𝓝 (1 / 4 - 2 / 9 * √(Real.pi * Real.exp 1 / 2) * erfc (1 / √2))) :=
  B301Fin.conditional_sharp_limit mainLower mainUpper

/-- **The Corollary.** -/
theorem two_sided :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ d : ℕ, 3 ≤ d →
      c / d ≤ (limsup (fun s : ℕ => failProb d s) atTop).toReal ∧
        (limsup (fun s : ℕ => failProb d s) atTop).toReal ≤ C / d :=
  B301Fin.conditional_two_sided mainLower mainUpper

end B301Sharp

#check @B301Sharp.sharp_limit
#check @B301Sharp.two_sided
#print axioms B301Sharp.theorem_one
#print axioms B301Sharp.sharp_limit
#print axioms B301Sharp.two_sided
