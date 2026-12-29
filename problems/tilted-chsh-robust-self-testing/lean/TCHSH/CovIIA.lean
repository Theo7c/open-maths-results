import TCHSH.BoxG
import TCHSH.RunIIA
import TCHSH.BIIA0
import TCHSH.BIIA1
import TCHSH.BIIA2
import TCHSH.BIIA3
import TCHSH.BIIA4
import TCHSH.BIIA5
import TCHSH.BIIA6
import TCHSH.BIIA7
import TCHSH.BIIA8
import TCHSH.BIIA9
import TCHSH.BIIA10
/-! Region IIA: the bounded formula is positive on every box outside the listed patches. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covIIA {a y g : ℝ} (ha : a ∈ Set.Icc (0) (3217 / 4096)) (hy : y ∈ Set.Icc (0) (1)) (hg : g ∈ Set.Icc (1 / 2) (3217 / 2048)) :
    0 < chartIIA a y g ∨
    (a ∈ Set.Icc (0) (3217 / 4096) ∧ y ∈ Set.Icc (249 / 256) (1) ∧ g ∈ Set.Icc (1 / 2) (21 / 32)) ∨
    (a ∈ Set.Icc (0) (3217 / 4096) ∧ y ∈ Set.Icc (247 / 256) (1) ∧ g ∈ Set.Icc (21 / 32) (13 / 16)) ∨
    (a ∈ Set.Icc (0) (3217 / 4096) ∧ y ∈ Set.Icc (61 / 64) (1) ∧ g ∈ Set.Icc (13 / 16) (1)) ∨
    (a ∈ Set.Icc (0) (3217 / 4096) ∧ y ∈ Set.Icc (15 / 16) (1) ∧ g ∈ Set.Icc (1) (77 / 64)) ∨
    (a ∈ Set.Icc (0) (3217 / 4096) ∧ y ∈ Set.Icc (59 / 64) (1) ∧ g ∈ Set.Icc (77 / 64) (3217 / 2048)) ∨
    (a ∈ Set.Icc (0) (17 / 1024) ∧ y ∈ Set.Icc (0) (29 / 128) ∧ g ∈ Set.Icc (1 / 2) (21 / 32)) ∨
    (a ∈ Set.Icc (0) (27 / 1024) ∧ y ∈ Set.Icc (0) (29 / 128) ∧ g ∈ Set.Icc (21 / 32) (13 / 16)) ∨
    (a ∈ Set.Icc (0) (19 / 512) ∧ y ∈ Set.Icc (0) (29 / 128) ∧ g ∈ Set.Icc (13 / 16) (1)) ∨
    (a ∈ Set.Icc (0) (51 / 1024) ∧ y ∈ Set.Icc (0) (29 / 128) ∧ g ∈ Set.Icc (1) (77 / 64)) ∨
    (a ∈ Set.Icc (0) (27 / 128) ∧ y ∈ Set.Icc (0) (31 / 128) ∧ g ∈ Set.Icc (77 / 64) (3217 / 2048)) := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runIIA a y g
  rcases le_total g (21 / 32) with h0 | h0
  · rcases le_total y (249 / 256) with h1 | h1
    · rcases le_total y (29 / 128) with h2 | h2
      · rcases le_total a (17 / 1024) with h3 | h3
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rcases le_total a (3285 / 8192) with h4 | h4
          · rcases le_total a (3421 / 16384) with h5 | h5
            · rcases le_total y (29 / 256) with h6 | h6
              · exact Or.inl <| boxG Eval.bIIA_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bIIA_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bIIA_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · exact Or.inl <| boxG Eval.bIIA_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total a (3217 / 8192) with h3 | h3
        · rcases le_total y (307 / 512) with h4 | h4
          · rcases le_total a (3217 / 16384) with h5 | h5
            · exact Or.inl <| boxG Eval.bIIA_4 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bIIA_5 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · exact Or.inl <| boxG Eval.bIIA_6 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total y (307 / 512) with h4 | h4
          · exact Or.inl <| boxG Eval.bIIA_7 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total a (9651 / 16384) with h5 | h5
            · exact Or.inl <| boxG Eval.bIIA_8 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total y (805 / 1024) with h6 | h6
              · exact Or.inl <| boxG Eval.bIIA_9 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bIIA_10 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · exact Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rcases le_total g (13 / 16) with h1 | h1
    · rcases le_total y (247 / 256) with h2 | h2
      · rcases le_total y (29 / 128) with h3 | h3
        · rcases le_total a (27 / 1024) with h4 | h4
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          · rcases le_total a (3325 / 8192) with h5 | h5
            · rcases le_total a (3541 / 16384) with h6 | h6
              · exact Or.inl <| boxG Eval.bIIA_11 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bIIA_12 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bIIA_13 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total a (3217 / 8192) with h4 | h4
          · rcases le_total y (305 / 512) with h5 | h5
            · rcases le_total a (3217 / 16384) with h6 | h6
              · exact Or.inl <| boxG Eval.bIIA_14 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bIIA_15 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bIIA_16 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (305 / 512) with h5 | h5
            · exact Or.inl <| boxG Eval.bIIA_17 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total a (9651 / 16384) with h6 | h6
              · exact Or.inl <| boxG Eval.bIIA_18 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · rcases le_total y (799 / 1024) with h7 | h7
                · exact Or.inl <| boxG Eval.bIIA_19 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bIIA_20 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact Or.inr <| Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rcases le_total g (1) with h2 | h2
      · rcases le_total y (61 / 64) with h3 | h3
        · rcases le_total y (29 / 128) with h4 | h4
          · rcases le_total a (19 / 512) with h5 | h5
            · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
            · rcases le_total a (3369 / 8192) with h6 | h6
              · rcases le_total a (3673 / 16384) with h7 | h7
                · exact Or.inl <| boxG Eval.bIIA_21 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bIIA_22 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bIIA_23 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total a (3217 / 8192) with h5 | h5
            · rcases le_total y (151 / 256) with h6 | h6
              · exact Or.inl <| boxG Eval.bIIA_24 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bIIA_25 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total y (151 / 256) with h6 | h6
              · exact Or.inl <| boxG Eval.bIIA_26 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · rcases le_total a (9651 / 16384) with h7 | h7
                · exact Or.inl <| boxG Eval.bIIA_27 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bIIA_28 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rcases le_total g (77 / 64) with h3 | h3
        · rcases le_total y (15 / 16) with h4 | h4
          · rcases le_total y (29 / 128) with h5 | h5
            · rcases le_total a (51 / 1024) with h6 | h6
              · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
              · rcases le_total a (3421 / 8192) with h7 | h7
                · exact Or.inl <| boxG Eval.bIIA_29 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bIIA_30 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total a (3217 / 8192) with h6 | h6
              · rcases le_total y (149 / 256) with h7 | h7
                · exact Or.inl <| boxG Eval.bIIA_31 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bIIA_32 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · rcases le_total y (149 / 256) with h7 | h7
                · exact Or.inl <| boxG Eval.bIIA_33 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · rcases le_total a (9651 / 16384) with h8 | h8
                  · exact Or.inl <| boxG Eval.bIIA_34 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                  · exact Or.inl <| boxG Eval.bIIA_35 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rcases le_total y (59 / 64) with h4 | h4
          · rcases le_total a (27 / 128) with h5 | h5
            · rcases le_total y (31 / 128) with h6 | h6
              · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
              · rcases le_total y (149 / 256) with h7 | h7
                · rcases le_total y (211 / 512) with h8 | h8
                  · rcases le_total g (5681 / 4096) with h9 | h9
                    · exact Or.inl <| boxG Eval.bIIA_36 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · exact Or.inl <| boxG Eval.bIIA_37 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                  · rcases le_total g (5681 / 4096) with h9 | h9
                    · exact Or.inl <| boxG Eval.bIIA_38 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · exact Or.inl <| boxG Eval.bIIA_39 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · rcases le_total y (385 / 512) with h8 | h8
                  · exact Or.inl <| boxG Eval.bIIA_40 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                  · exact Or.inl <| boxG Eval.bIIA_41 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total y (59 / 128) with h6 | h6
              · rcases le_total a (4081 / 8192) with h7 | h7
                · rcases le_total y (59 / 256) with h8 | h8
                  · rcases le_total a (5809 / 16384) with h9 | h9
                    · rcases le_total g (5681 / 4096) with h10 | h10
                      · exact Or.inl <| boxG Eval.bIIA_42 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                      · exact Or.inl <| boxG Eval.bIIA_43 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · rcases le_total g (5681 / 4096) with h10 | h10
                      · exact Or.inl <| boxG Eval.bIIA_44 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                      · exact Or.inl <| boxG Eval.bIIA_45 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                  · rcases le_total a (5809 / 16384) with h9 | h9
                    · rcases le_total g (5681 / 4096) with h10 | h10
                      · exact Or.inl <| boxG Eval.bIIA_46 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                      · exact Or.inl <| boxG Eval.bIIA_47 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · rcases le_total g (5681 / 4096) with h10 | h10
                      · exact Or.inl <| boxG Eval.bIIA_48 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                      · exact Or.inl <| boxG Eval.bIIA_49 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · rcases le_total y (59 / 256) with h8 | h8
                  · rcases le_total a (10515 / 16384) with h9 | h9
                    · exact Or.inl <| boxG Eval.bIIA_50 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · exact Or.inl <| boxG Eval.bIIA_51 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                  · rcases le_total a (10515 / 16384) with h9 | h9
                    · exact Or.inl <| boxG Eval.bIIA_52 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · exact Or.inl <| boxG Eval.bIIA_53 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · rcases le_total a (4081 / 8192) with h7 | h7
                · rcases le_total y (177 / 256) with h8 | h8
                  · rcases le_total a (5809 / 16384) with h9 | h9
                    · exact Or.inl <| boxG Eval.bIIA_54 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · exact Or.inl <| boxG Eval.bIIA_55 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                  · exact Or.inl <| boxG Eval.bIIA_56 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · rcases le_total y (177 / 256) with h8 | h8
                  · rcases le_total a (10515 / 16384) with h9 | h9
                    · exact Or.inl <| boxG Eval.bIIA_57 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · exact Or.inl <| boxG Eval.bIIA_58 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                  · rcases le_total a (10515 / 16384) with h9 | h9
                    · rcases le_total g (5681 / 4096) with h10 | h10
                      · exact Or.inl <| boxG Eval.bIIA_59 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                      · exact Or.inl <| boxG Eval.bIIA_60 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                    · rcases le_total g (5681 / 4096) with h10 | h10
                      · exact Or.inl <| boxG Eval.bIIA_61 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                      · exact Or.inl <| boxG Eval.bIIA_62 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
end TCHSH
#print axioms TCHSH.covIIA
