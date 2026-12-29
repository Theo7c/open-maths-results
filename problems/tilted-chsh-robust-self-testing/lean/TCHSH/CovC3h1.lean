import TCHSH.BoxG
import TCHSH.RunC3h1
import TCHSH.BC3h1x0
/-! Corner check C3h1 on the whole corner. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covC3h1 {a y g : ℝ} (ha : a ∈ Set.Icc (0) (307 / 1024)) (hy : y ∈ Set.Icc (0) (3217 / 2048)) (hg : g ∈ Set.Icc (77 / 64) (3217 / 2048)) : 0 < (bl3 a y g).h1 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runC3h1 a y g
  exact boxG Eval.bC3h1_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covC3h1
