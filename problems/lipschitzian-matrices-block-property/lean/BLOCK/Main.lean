import BLOCK.PropB
import BLOCK.InsA
import BLOCK.InsB
import BLOCK.Example
/-! Final theorems. -/
namespace BLOCK
open Matrix

/-- The Corollary (all its conditions except (B*)), with no published theorem assumed. -/
theorem equivalences : Equivalences := by
  intro n A
  tfae_have 1 → 4 := B0_of_lipschitzian A
  tfae_have 4 → 1 := lipschitzian_of_B0 A
  tfae_have 4 → 3 := B_of_B0 A
  tfae_have 3 → 4 := B0_of_B A
  tfae_have 4 → 2 := fun h => ⟨h.1, ins_of_B0 A h⟩
  tfae_have 2 → 4 := fun h => B0_of_ins A h.1 h.2
  tfae_finish

theorem example35 : Example35 := ⟨B_of_B0 _ ex35_B0, lipschitzian_of_B0 _ ex35_B0⟩

/-- A nondegenerate matrix that is not Lipschitzian: the conditions are not always true. -/
theorem not_lipschitzian_example : Nondegenerate !![(-1 : ℝ), 1; 0, -1] ∧
    ¬ Lipschitzian !![(-1 : ℝ), 1; 0, -1] := by
  constructor
  · intro γ
    have : γ = ∅ ∨ γ = {0} ∨ γ = {1} ∨ γ = {0, 1} := by revert γ; decide
    rw [← det_Dr]
    rcases this with rfl | rfl | rfl | rfl <;> simp [det_fin_two, Dr]
  · intro h
    have := (B0_of_lipschitzian _ h).nonpos (i := 0) (j := 1) (by simp) (by simp)
    norm_num at this

#print axioms bImpliesB0
#print axioms mainTheorem
#print axioms equivalences
#print axioms example35
#print axioms not_lipschitzian_example
end BLOCK
