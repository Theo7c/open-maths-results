import BLOCK.PropB
/-! Example 3.5 of the 1998 paper has property (B0). -/
namespace BLOCK
open Matrix

/-- A certificate for (B0): the pivot transforms written out. -/
lemma B0_of_table {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : ∀ γ : Finset ι, ∃ M : Matrix ι ι ℝ, (Dr γ A).det ≠ 0 ∧ M * Dr γ A = Dr γᶜ A ∧
      ∀ i j, M i i < 0 → M j j < 0 → M i j ≤ 0) : B0 A := by
  have hn : Nondegenerate A := fun γ => by
    obtain ⟨M, h1, -, -⟩ := h γ; rwa [det_Dr] at h1
  refine ⟨hn, fun γ => ?_⟩
  obtain ⟨M, -, h2, h3⟩ := h γ
  rw [← ppt_unique A M γ (hn γ) h2]; exact h3

lemma cases8 (P : Finset (Fin 3) → Prop) (h0 : P ∅) (h1 : P {0}) (h2 : P {1}) (h3 : P {2})
    (h4 : P {0, 1}) (h5 : P {0, 2}) (h6 : P {1, 2}) (h7 : P {0, 1, 2}) : ∀ γ, P γ := by
  intro γ
  have : γ = ∅ ∨ γ = {0} ∨ γ = {1} ∨ γ = {2} ∨ γ = {0, 1} ∨ γ = {0, 2} ∨ γ = {1, 2} ∨
      γ = {0, 1, 2} := by revert γ; decide
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem ex35_B0 : B0 ex35 := by
  apply B0_of_table
  refine cases8 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨!![(-1), (-2), (-2); (-2), (-1), (1); (1), (0), (1)], ?_, ?_, ?_⟩
    · rw [det_fin_three]; simp [Dr, ex35, Matrix.one_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dr, ex35, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨!![(-1), (-2), (-2); (2), (3), (5); (-1), (-2), (-1)], ?_, ?_, ?_⟩
    · rw [det_fin_three]; simp [Dr, ex35, Matrix.one_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dr, ex35, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨!![(3), (2), (-4); (-2), (-1), (1); (1), (0), (1)], ?_, ?_, ?_⟩
    · rw [det_fin_three]; simp [Dr, ex35, Matrix.one_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dr, ex35, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨!![(1), (-2), (-2); (-3), (-1), (1); (-1), (0), (1)], ?_, ?_, ?_⟩
    · rw [det_fin_three]; simp [Dr, ex35, Matrix.one_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dr, ex35, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨!![(1/3), (-2/3), (4/3); (-2/3), (1/3), (-5/3); (1/3), (-2/3), (7/3)], ?_, ?_, ?_⟩
    · rw [det_fin_three]; simp [Dr, ex35, Matrix.one_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dr, ex35, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨!![(1), (2), (2); (-3), (-7), (-5); (-1), (-2), (-1)], ?_, ?_, ?_⟩
    · rw [det_fin_three]; simp [Dr, ex35, Matrix.one_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dr, ex35, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨!![(7), (2), (-4); (-3), (-1), (1); (-1), (0), (1)], ?_, ?_, ?_⟩
    · rw [det_fin_three]; simp [Dr, ex35, Matrix.one_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dr, ex35, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨!![(1/7), (-2/7), (4/7); (-3/7), (-1/7), (-5/7); (-1/7), (2/7), (3/7)], ?_, ?_, ?_⟩
    · rw [det_fin_three]; simp [Dr, ex35, Matrix.one_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dr, ex35, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
end BLOCK
