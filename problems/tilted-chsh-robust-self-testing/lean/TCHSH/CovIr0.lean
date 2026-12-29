import TCHSH.BoxG
import TCHSH.RunIr
import TCHSH.BIr0x0
/-! Region Ir0: the bounded formula is positive on every box outside the listed patches. Generated file. -/
noncomputable section
namespace TCHSH
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem covIr0 {a y g : ℝ} (ha : a ∈ Set.Icc (0) (3217 / 4096)) (hy : y ∈ Set.Icc (0) (1)) (hg : g ∈ Set.Icc (0) (1 / 2)) :
    0 < chartIr a y g ∨
    (a ∈ Set.Icc (377 / 512) (3217 / 4096) ∧ y ∈ Set.Icc (0) (25 / 256) ∧ g ∈ Set.Icc (0) (1 / 2)) := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨y0, y1⟩ := hy; obtain ⟨g0, g1⟩ := hg
  have R := runIr a y g
  rcases le_total y (25 / 256) with h0 | h0
  · rcases le_total a (377 / 512) with h1 | h1
    · rcases le_total a (377 / 1024) with h2 | h2
      · exact Or.inl <| boxG Eval.bIr0_0 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact Or.inl <| boxG Eval.bIr0_1 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · exact Or.inr <| ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rcases le_total a (3217 / 8192) with h1 | h1
    · rcases le_total y (281 / 512) with h2 | h2
      · exact Or.inl <| boxG Eval.bIr0_2 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact Or.inl <| boxG Eval.bIr0_3 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
    · rcases le_total y (281 / 512) with h2 | h2
      · exact Or.inl <| boxG Eval.bIr0_4 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
      · exact Or.inl <| boxG Eval.bIr0_5 (by decide) (by decide) (by decide) (by box) (by box) (by box) R
end TCHSH
#print axioms TCHSH.covIr0
