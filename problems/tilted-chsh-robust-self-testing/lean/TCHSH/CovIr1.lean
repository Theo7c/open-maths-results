import TCHSH.BoxG
import TCHSH.RunIr
import TCHSH.BIr1x0
import TCHSH.BIr1x1
/-! Region Ir1: the bounded formula is positive on every box outside the listed patches. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covIr1 {a y g : ℝ} (ha : a ∈ Set.Icc (0) (377 / 512)) (hy : y ∈ Set.Icc (0) (25 / 256)) (hg : g ∈ Set.Icc (1 / 2) (3217 / 2048)) :
    0 < chartIr a y g := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runIr a y g
  rcases le_total g (4241 / 4096) with h0 | h0
  · rcases le_total a (377 / 1024) with h1 | h1
    · exact boxG Eval.bIr1_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · exact boxG Eval.bIr1_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · rcases le_total a (377 / 1024) with h1 | h1
    · rcases le_total g (10675 / 8192) with h2 | h2
      · exact boxG Eval.bIr1_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact boxG Eval.bIr1_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total g (10675 / 8192) with h2 | h2
      · exact boxG Eval.bIr1_4 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total a (1131 / 2048) with h3 | h3
        · exact boxG Eval.bIr1_5 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact boxG Eval.bIr1_6 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covIr1
