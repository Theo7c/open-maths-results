import TCHSH.BoxG
import TCHSH.RunC2dE
import TCHSH.BC2dEx0
import TCHSH.BC2dEx1
import TCHSH.BC2dEx2
import TCHSH.BC2dEx3
import TCHSH.BC2dEx4
import TCHSH.BC2dEx5
import TCHSH.BC2dEx6
import TCHSH.BC2dEx7
import TCHSH.BC2dEx8
import TCHSH.BC2dEx9
import TCHSH.BC2dEx10
/-! Corner check C2dE on the whole corner. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covC2dE {a y g : ℝ} (ha : a ∈ Set.Icc (0) (307 / 1024)) (hy : y ∈ Set.Icc (0) (3217 / 2048)) (hg : g ∈ Set.Icc (77 / 64) (3217 / 2048)) : 0 < (bl2 a y g).dE := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runC2dE a y g
  rcases le_total y (3217 / 4096) with h0 | h0
  · rcases le_total a (307 / 2048) with h1 | h1
    · rcases le_total g (5681 / 4096) with h2 | h2
      · rcases le_total y (3217 / 8192) with h3 | h3
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_4 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_5 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_6 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_7 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (3217 / 8192) with h3 | h3
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_8 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_9 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_10 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_11 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_12 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_13 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_14 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_15 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total g (5681 / 4096) with h2 | h2
      · rcases le_total y (3217 / 8192) with h3 | h3
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_16 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_17 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_18 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_19 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_20 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_21 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_22 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_23 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (3217 / 8192) with h3 | h3
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_24 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_25 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_26 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_27 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_28 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_29 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_30 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_31 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · rcases le_total a (307 / 2048) with h1 | h1
    · rcases le_total g (5681 / 4096) with h2 | h2
      · rcases le_total y (9651 / 8192) with h3 | h3
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_32 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_33 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_34 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_35 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_36 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_37 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_38 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_39 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (9651 / 8192) with h3 | h3
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_40 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_41 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_42 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_43 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (307 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_44 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_45 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_46 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_47 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total g (5681 / 4096) with h2 | h2
      · rcases le_total y (9651 / 8192) with h3 | h3
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_48 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_49 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_50 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_51 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_52 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_53 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (10609 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_54 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_55 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (9651 / 8192) with h3 | h3
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_56 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_57 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_58 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_59 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (921 / 4096) with h4 | h4
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_60 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_61 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (12115 / 8192) with h5 | h5
            · exact boxG Eval.bC2dE_62 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact boxG Eval.bC2dE_63 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covC2dE
