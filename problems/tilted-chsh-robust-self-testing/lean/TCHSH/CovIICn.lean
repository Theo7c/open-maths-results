import TCHSH.BoxG
import TCHSH.RunIICn
import TCHSH.BIICn0
/-! Region IICn: the bounded formula is positive on every box outside the listed patches. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covIICn {a y g : ℝ} (ha : a ∈ Set.Icc (0) (3)) (hy : y ∈ Set.Icc (0) (69 / 128)) (hg : g ∈ Set.Icc (0) (45 / 64)) :
    0 < chartIICn a y g := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runIICn a y g
  rcases le_total a (3 / 2) with h0 | h0
  · rcases le_total g (45 / 128) with h1 | h1
    · exact boxG Eval.bIICn_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · exact boxG Eval.bIICn_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · rcases le_total g (45 / 128) with h1 | h1
    · exact boxG Eval.bIICn_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · exact boxG Eval.bIICn_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covIICn
