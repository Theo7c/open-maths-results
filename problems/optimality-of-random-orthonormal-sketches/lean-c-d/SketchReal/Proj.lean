import SketchReal.Haar

/-! Copied from `SKETCH/Common` (Theo7c/open-maths-results, Apache 2.0): projections, isometries. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter
open scoped ENNReal Topology

namespace SketchReal
set_option linter.unusedSectionVars false

section matrices
variable {𝕜 : Type} [RCLike 𝕜] {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

/-- Orthogonal projection onto the range of `E` (zero if the Gram matrix is singular). -/
noncomputable def prj (E : Matrix ι κ 𝕜) : Matrix ι ι 𝕜 := E * (Eᴴ * E)⁻¹ * Eᴴ

theorem gram_inv_star (E : Matrix ι κ 𝕜) : ((Eᴴ * E)⁻¹)ᴴ = (Eᴴ * E)⁻¹ := by
  rw [conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose]

theorem gram_inv_mid (E : Matrix ι κ 𝕜) :
    (Eᴴ * E)⁻¹ * (Eᴴ * E) * (Eᴴ * E)⁻¹ = (Eᴴ * E)⁻¹ := by
  by_cases h : IsUnit (Eᴴ * E).det
  · rw [nonsing_inv_mul _ h, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit _ h]; simp

theorem prj_star (E : Matrix ι κ 𝕜) : (prj E)ᴴ = prj E := by
  rw [prj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gram_inv_star,
    Matrix.mul_assoc]

theorem prj_sq (E : Matrix ι κ 𝕜) : prj E * prj E = prj E := by
  calc _ = E * ((Eᴴ * E)⁻¹ * (Eᴴ * E) * (Eᴴ * E)⁻¹) * Eᴴ := by simp only [prj, Matrix.mul_assoc]
    _ = _ := by rw [gram_inv_mid, prj]

/-- The reflection `1 - 2 Π`. -/
noncomputable def refl (E : Matrix ι κ 𝕜) : unitaryGroup ι 𝕜 :=
  ⟨1 - (prj E + prj E), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_add,
      prj_star, conjTranspose_one]
    have h := prj_sq E
    noncomm_ring
    simp only [h]
    abel⟩

/-- `tr(M (N* N)⁻¹ M*)` does not change under a common change of columns. -/
theorem quot_inv (M : Matrix ι κ 𝕜) (N : Matrix ρ κ 𝕜) (T : Matrix κ κ 𝕜) (hT : IsUnit T.det) :
    (M * T) * ((N * T)ᴴ * (N * T))⁻¹ * (M * T)ᴴ = M * (Nᴴ * N)⁻¹ * Mᴴ := by
  have hT' : IsUnit (Tᴴ).det := by rw [det_conjTranspose]; exact hT.star
  have e : (N * T)ᴴ * (N * T) = Tᴴ * ((Nᴴ * N) * T) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  calc _ = M * (T * T⁻¹) * (Nᴴ * N)⁻¹ * ((Tᴴ)⁻¹ * Tᴴ) * Mᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hT, nonsing_inv_mul _ hT', Matrix.mul_one, Matrix.mul_one]

/-- `‖E (E* E)⁻¹ M*‖² = tr(M (E* E)⁻¹ M*)`. -/
theorem frob_quot (E : Matrix ι κ 𝕜) (M : Matrix ρ κ 𝕜) :
    frobSq (E * (Eᴴ * E)⁻¹ * Mᴴ) = RCLike.re (M * (Eᴴ * E)⁻¹ * Mᴴ).trace := by
  have h := frobSq_eq (E * (Eᴴ * E)⁻¹ * Mᴴ)
  have e : (E * (Eᴴ * E)⁻¹ * Mᴴ)ᴴ * (E * (Eᴴ * E)⁻¹ * Mᴴ) = M * (Eᴴ * E)⁻¹ * Mᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, gram_inv_star, conjTranspose_conjTranspose]
    calc _ = M * ((Eᴴ * E)⁻¹ * (Eᴴ * E) * (Eᴴ * E)⁻¹) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram_inv_mid]
  rw [e] at h
  rw [← h, RCLike.ofReal_re]

/-- An isometric embedding. -/
theorem exists_iso (h : Fintype.card κ ≤ Fintype.card ι) : ∃ J : Matrix ι κ 𝕜, Jᴴ * J = 1 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨(1 : Matrix ι ι 𝕜).submatrix id f, ?_⟩
  ext a b
  simp [mul_apply, one_apply, f.injective.eq_iff]
end matrices

/-- Rank of a product with one-sided inverses. -/
theorem rank_sandwich {𝕜 : Type} [RCLike 𝕜] {a b r : ℕ} {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (hr : Fintype.card ρ = r)
    (M : Matrix (Fin a) ρ 𝕜) (N : Matrix ρ (Fin b) 𝕜) (P : Matrix ρ (Fin a) 𝕜)
    (Q : Matrix (Fin b) ρ 𝕜) (h : P * (M * N) * Q = 1) : (M * N).rank = r := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (hr ▸ M.rank_le_card_width)
  · have h1 : (1 : Matrix ρ ρ 𝕜).rank = r := by rw [rank_one, hr]
    rw [← h1, ← h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end SketchReal
