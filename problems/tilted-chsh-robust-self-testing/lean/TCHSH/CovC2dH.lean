import TCHSH.BoxG
import TCHSH.RunC2dH
import TCHSH.BC2dHx0
/-! Corner check C2dH on the whole corner. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covC2dH {a y g : ℝ} (ha : a ∈ Set.Icc (0) (307 / 1024)) (hy : y ∈ Set.Icc (0) (3217 / 2048)) (hg : g ∈ Set.Icc (77 / 64) (3217 / 2048)) : 0 < (bl2 a y g).dH := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runC2dH a y g
  exact boxG Eval.bC2dH_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covC2dH
