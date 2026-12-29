import TCHSH.BoxG
import TCHSH.RunC3E11
import TCHSH.BC3E11x0
import TCHSH.BC3E11x1
/-! Corner check C3E11 on the whole corner. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covC3E11 {a y g : ℝ} (ha : a ∈ Set.Icc (0) (307 / 1024)) (hy : y ∈ Set.Icc (0) (3217 / 2048)) (hg : g ∈ Set.Icc (77 / 64) (3217 / 2048)) : 0 < (bl3 a y g).E11 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runC3E11 a y g
  rcases le_total y (3217 / 4096) with h0 | h0
  · rcases le_total a (307 / 2048) with h1 | h1
    · rcases le_total g (5681 / 4096) with h2 | h2
      · exact boxG Eval.bC3E11_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact boxG Eval.bC3E11_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total g (5681 / 4096) with h2 | h2
      · exact boxG Eval.bC3E11_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact boxG Eval.bC3E11_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · rcases le_total a (307 / 2048) with h1 | h1
    · rcases le_total g (5681 / 4096) with h2 | h2
      · exact boxG Eval.bC3E11_4 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact boxG Eval.bC3E11_5 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total g (5681 / 4096) with h2 | h2
      · exact boxG Eval.bC3E11_6 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact boxG Eval.bC3E11_7 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covC3E11
