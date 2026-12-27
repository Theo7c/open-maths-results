/- Restates the main theorem in full and checks that `B301.uniform_power_rate` proves exactly this. -/
import UniformRate

open MeasureTheory OMA.S_mo_485413_large_power

theorem Verify.uniform_power_rate : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    law d {v | ∃ s : ℕ, 2 ≤ s ∧ (matA v ^ s).trace < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}
      ≤ ENNReal.ofReal (C / d) :=
  B301.uniform_power_rate

#print UnitSphere
#print law
#print proj
#print matA
#print axioms Verify.uniform_power_rate
