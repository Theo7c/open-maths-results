import TCHSH.BoxG
import TCHSH.RunC3dE
import TCHSH.BC3dEx0
import TCHSH.BC3dEx1
import TCHSH.BC3dEx2
import TCHSH.BC3dEx3
import TCHSH.BC3dEx4
import TCHSH.BC3dEx5
import TCHSH.BC3dEx6
import TCHSH.BC3dEx7
/-! Corner check C3dE on the whole corner. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covC3dE {a y g : ℝ} (ha : a ∈ Set.Icc (0) (307 / 1024)) (hy : y ∈ Set.Icc (0) (3217 / 2048)) (hg : g ∈ Set.Icc (77 / 64) (3217 / 2048)) : 0 < (bl3 a y g).dE := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runC3dE a y g
  rcases le_total y (3217 / 4096) with h0 | h0
  · rcases le_total a (307 / 2048) with h1 | h1
    · rcases le_total g (5681 / 4096) with h2 | h2
      · rcases le_total y (3217 / 8192) with h3 | h3
        · exact boxG Eval.bC3dE_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact boxG Eval.bC3dE_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (3217 / 8192) with h3 | h3
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_4 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_5 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_6 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_7 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_8 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_9 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total g (5681 / 4096) with h2 | h2
      · rcases le_total y (3217 / 8192) with h3 | h3
        · exact boxG Eval.bC3dE_10 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (921 / 4096) with h4 | h4
          · exact boxG Eval.bC3dE_11 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · exact boxG Eval.bC3dE_12 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (3217 / 8192) with h3 | h3
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_13 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_14 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_15 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_16 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_17 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_18 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_19 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_20 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · rcases le_total a (307 / 2048) with h1 | h1
    · rcases le_total g (5681 / 4096) with h2 | h2
      · rcases le_total y (9651 / 8192) with h3 | h3
        · exact boxG Eval.bC3dE_21 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact boxG Eval.bC3dE_22 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (9651 / 8192) with h3 | h3
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_23 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_24 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_25 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_26 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_27 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_28 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_29 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_30 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total g (5681 / 4096) with h2 | h2
      · rcases le_total y (9651 / 8192) with h3 | h3
        · rcases le_total a (921 / 4096) with h4 | h4
          · exact boxG Eval.bC3dE_31 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · exact boxG Eval.bC3dE_32 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (921 / 4096) with h4 | h4
          · exact boxG Eval.bC3dE_33 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · exact boxG Eval.bC3dE_34 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (9651 / 8192) with h3 | h3
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_35 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_36 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_37 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_38 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_39 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_40 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC3dE_41 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC3dE_42 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covC3dE
