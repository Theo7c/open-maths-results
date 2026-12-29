import TCHSH.BoxG
import TCHSH.RunIIBt
import TCHSH.BIIBt0
/-! Region IIBt: the bounded formula is positive on every box outside the listed patches. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covIIBt {a y g : ℝ} (ha : a ∈ Set.Icc (0) (3217 / 4096)) (hy : y ∈ Set.Icc (0) (7 / 8)) (hg : g ∈ Set.Icc (0) (1 / 2)) :
    0 < chartIIBt a y g := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runIIBt a y g
  exact boxG Eval.bIIBt_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covIIBt
