import TCHSH.BoxG
import TCHSH.RunI
import TCHSH.BI0
import TCHSH.BI1
import TCHSH.BI2
import TCHSH.BI3
import TCHSH.BI4
import TCHSH.BI5
import TCHSH.BI6
import TCHSH.BI7
import TCHSH.BI8
import TCHSH.BI9
/-! Region I: the bounded formula is positive on every box outside the listed patches. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covI {a y g : ℝ} (ha : a ∈ Set.Icc (0) (3217 / 4096)) (hy : y ∈ Set.Icc (0) (1)) (hg : g ∈ Set.Icc (0) (3217 / 2048)) :
    0 < chartI a y g ∨
    (a ∈ Set.Icc (11 / 16) (3217 / 4096) ∧ y ∈ Set.Icc (29 / 32) (1) ∧ g ∈ Set.Icc (0) (3217 / 2048)) ∨
    (a ∈ Set.Icc (0) (27 / 128) ∧ y ∈ Set.Icc (0) (33 / 128) ∧ g ∈ Set.Icc (77 / 64) (3217 / 2048)) := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runI a y g
  rcases le_total a (11 / 16) with h0 | h0
  · rcases le_total a (27 / 128) with h1 | h1
    · rcases le_total y (33 / 128) with h2 | h2
      · rcases le_total g (77 / 64) with h3 | h3
        · rcases le_total g (77 / 128) with h4 | h4
          · rcases le_total g (77 / 256) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (231 / 256) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact Or.inr <| Or.inr <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rcases le_total g (3217 / 4096) with h3 | h3
        · rcases le_total y (161 / 256) with h4 | h4
          · rcases le_total g (3217 / 8192) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_4 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_5 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (3217 / 8192) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_6 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_7 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total y (161 / 256) with h4 | h4
          · rcases le_total g (9651 / 8192) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_8 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total y (227 / 512) with h6 | h6
              · rcases le_total g (22519 / 16384) with h7 | h7
                · exact Or.inl <| boxG Eval.bI_9 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bI_10 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · rcases le_total g (22519 / 16384) with h7 | h7
                · exact Or.inl <| boxG Eval.bI_11 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bI_12 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total g (9651 / 8192) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_13 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total y (417 / 512) with h6 | h6
              · exact Or.inl <| boxG Eval.bI_14 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bI_15 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total g (3217 / 4096) with h2 | h2
      · rcases le_total y (1 / 2) with h3 | h3
        · rcases le_total g (3217 / 8192) with h4 | h4
          · rcases le_total y (1 / 4) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_16 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_17 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (1 / 4) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_18 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_19 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total g (3217 / 8192) with h4 | h4
          · rcases le_total y (3 / 4) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_20 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_21 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (3 / 4) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_22 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_23 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (1 / 2) with h3 | h3
        · rcases le_total g (9651 / 8192) with h4 | h4
          · rcases le_total y (1 / 4) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_24 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_25 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (1 / 4) with h5 | h5
            · rcases le_total a (115 / 256) with h6 | h6
              · rcases le_total g (22519 / 16384) with h7 | h7
                · exact Or.inl <| boxG Eval.bI_26 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · rcases le_total y (1 / 8) with h8 | h8
                  · exact Or.inl <| boxG Eval.bI_27 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                  · exact Or.inl <| boxG Eval.bI_28 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · rcases le_total g (22519 / 16384) with h7 | h7
                · exact Or.inl <| boxG Eval.bI_29 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bI_30 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total a (115 / 256) with h6 | h6
              · rcases le_total g (22519 / 16384) with h7 | h7
                · exact Or.inl <| boxG Eval.bI_31 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bI_32 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bI_33 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total g (9651 / 8192) with h4 | h4
          · rcases le_total y (3 / 4) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_34 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_35 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (3 / 4) with h5 | h5
            · rcases le_total a (115 / 256) with h6 | h6
              · exact Or.inl <| boxG Eval.bI_36 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bI_37 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total a (115 / 256) with h6 | h6
              · exact Or.inl <| boxG Eval.bI_38 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · rcases le_total g (22519 / 16384) with h7 | h7
                · exact Or.inl <| boxG Eval.bI_39 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
                · exact Or.inl <| boxG Eval.bI_40 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · rcases le_total y (29 / 32) with h1 | h1
    · rcases le_total g (3217 / 4096) with h2 | h2
      · rcases le_total y (29 / 64) with h3 | h3
        · rcases le_total g (3217 / 8192) with h4 | h4
          · rcases le_total y (29 / 128) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_41 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_42 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (29 / 128) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_43 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_44 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total g (3217 / 8192) with h4 | h4
          · rcases le_total y (87 / 128) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_45 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_46 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (87 / 128) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_47 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_48 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total y (29 / 64) with h3 | h3
        · rcases le_total g (9651 / 8192) with h4 | h4
          · rcases le_total y (29 / 128) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_49 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_50 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (29 / 128) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_51 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_52 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · rcases le_total g (9651 / 8192) with h4 | h4
          · rcases le_total y (87 / 128) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_53 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · exact Or.inl <| boxG Eval.bI_54 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
          · rcases le_total y (87 / 128) with h5 | h5
            · exact Or.inl <| boxG Eval.bI_55 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
            · rcases le_total g (22519 / 16384) with h6 | h6
              · exact Or.inl <| boxG Eval.bI_56 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
              · exact Or.inl <| boxG Eval.bI_57 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · exact Or.inr <| Or.inl <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
end TCHSH
#print axioms TCHSH.covI
