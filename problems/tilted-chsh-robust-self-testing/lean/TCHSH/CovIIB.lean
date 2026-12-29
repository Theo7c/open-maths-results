import TCHSH.BoxG
import TCHSH.RunIIB
import TCHSH.BIIB0
import TCHSH.BIIB1
/-! Region IIB: the bounded formula is positive on every box outside the listed patches. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covIIB {a y g : ℝ} (ha : a ∈ Set.Icc (0) (3)) (hy : y ∈ Set.Icc (0) (7 / 8)) (hg : g ∈ Set.Icc (0) (1 / 2)) :
    0 < chartIIB a y g ∨
    (a ∈ Set.Icc (0) (37 / 128) ∧ y ∈ Set.Icc (0) (37 / 128) ∧ g ∈ Set.Icc (0) (1 / 2)) := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runIIB a y g
  rcases le_total y (37 / 128) with h0 | h0
  · rcases le_total a (37 / 128) with h1 | h1
    · exact Or.inr <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rcases le_total a (421 / 256) with h2 | h2
      · rcases le_total g (1 / 4) with h3 | h3
        · exact Or.inl <| boxG Eval.bIIB_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact Or.inl <| boxG Eval.bIIB_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total g (1 / 4) with h3 | h3
        · exact Or.inl <| boxG Eval.bIIB_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact Or.inl <| boxG Eval.bIIB_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
  · rcases le_total a (3 / 2) with h1 | h1
    · rcases le_total y (149 / 256) with h2 | h2
      · rcases le_total g (1 / 4) with h3 | h3
        · exact Or.inl <| boxG Eval.bIIB_4 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact Or.inl <| boxG Eval.bIIB_5 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total g (1 / 4) with h3 | h3
        · exact Or.inl <| boxG Eval.bIIB_6 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact Or.inl <| boxG Eval.bIIB_7 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total y (149 / 256) with h2 | h2
      · rcases le_total g (1 / 4) with h3 | h3
        · exact Or.inl <| boxG Eval.bIIB_8 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact Or.inl <| boxG Eval.bIIB_9 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · rcases le_total g (1 / 4) with h3 | h3
        · exact Or.inl <| boxG Eval.bIIB_10 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
        · exact Or.inl <| boxG Eval.bIIB_11 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covIIB
