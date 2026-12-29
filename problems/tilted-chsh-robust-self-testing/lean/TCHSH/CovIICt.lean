import TCHSH.BoxG
import TCHSH.RunIICt
import TCHSH.BIICt0
/-! Region IICt: the bounded formula is positive on every box outside the listed patches. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covIICt {a y g : ℝ} (ha : a ∈ Set.Icc (0) (3217 / 4096)) (hy : y ∈ Set.Icc (0) (69 / 128)) (hg : g ∈ Set.Icc (0) (45 / 64)) :
    0 < chartIICt a y g := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runIICt a y g
  exact boxG Eval.bIICt_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covIICt
