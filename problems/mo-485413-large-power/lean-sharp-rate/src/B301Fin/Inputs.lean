/- Closing half of F4, part 3. THE TWO OPEN INPUTS, as named propositions. Nothing in this file proves them.
See `TARGET.md` for the meaning of every constant. `kapM (d - 2)` is `E κ_d`. -/
import B301Lim.Limit
import B301Angle.Cover

open MeasureTheory Filter Topology
open OMA.S_mo_485413_large_power B301Angle

namespace B301Fin

/-- OPEN INPUT 1 (main term, lower bound for `P(N_d)`). `C` is absolute; the threshold for `d` may
depend on `ε`. -/
def MainLower : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ᶠ d : ℕ in atTop,
    4 / 3 * (B301Lim.kapM (d - 2)).toReal - C * ε ≤ (d : ℝ) * (law d (NonrealSet d)).toReal

/-- OPEN INPUT 2 (main term, upper bound for `1 - P(Good_d)`). `C` is absolute; the threshold for `d`
may depend on `ε`. -/
def MainUpper : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ᶠ d : ℕ in atTop,
    (d : ℝ) * (1 - (law d (GoodSet d)).toReal) ≤ 4 / 3 * (B301Lim.kapM (d - 2)).toReal + C * ε

end B301Fin
