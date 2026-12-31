import SketchReal.Nys
import SketchReal.Scalar
import Mathlib.Data.Fin.Tuple.Sort

/-! Diagonalisation of `H`, and the error in terms of eigenvalues and Gaussian coordinates. -/

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace SketchReal

variable {𝕜 : Type} [RCLike 𝕜] {n k q m : ℕ}

/-- A positive definite `H` in an eigenbasis indexed by the top `q` and the `m` tail places. -/
theorem exists_diag (hn : q + m = n) (hm : 0 < m) (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) :
    ∃ (U : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜) (l : Fin q ⊕ Fin m → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * diagonal (fun i => (l i : 𝕜)) * Uᴴ ∧
      Spec l (⟨0, hm⟩ : Fin m) ⟨m - 1, by omega⟩ := by
  let e := hH.isHermitian.eigenvalues
  let σ := Tuple.sort fun i => -e i
  have hσ : Monotone ((fun i => -e i) ∘ σ) := Tuple.monotone_sort _
  let τ : Fin q ⊕ Fin m ≃ Fin n := (finSumFinEquiv.trans (finCongr hn)).trans σ
  let V : Matrix (Fin n) (Fin n) 𝕜 := hH.isHermitian.eigenvectorUnitary.1
  have hV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hH.isHermitian.eigenvectorUnitary.2
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have hs : H = V * diagonal (fun i => (e i : 𝕜)) * Vᴴ := hH.isHermitian.spectral_theorem
  have hmono : ∀ i j : Fin n, i ≤ j → e (σ j) ≤ e (σ i) := fun i j h => by
    have := hσ h
    simpa using this
  refine ⟨V.submatrix id τ, fun i => e (τ i), ?_, ?_, ?_, fun i => hH.eigenvalues_pos _,
    fun i => ?_, fun j => ?_, fun j => ?_⟩
  · ext a b
    have h : (Vᴴ * V) (τ a) (τ b) = (1 : Matrix (Fin n) (Fin n) 𝕜) (τ a) (τ b) := by rw [hV]
    simp only [mul_apply, one_apply, τ.injective.eq_iff] at h ⊢
    exact h
  · rw [← hV']
    ext i j
    simp only [mul_apply, submatrix_apply, conjTranspose_apply, id]
    exact Equiv.sum_comp τ fun k => V i k * star (V j k)
  · conv_lhs => rw [hs]
    ext i j
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, submatrix_apply, conjTranspose_apply, id]
    exact (Equiv.sum_comp τ fun k => V i k * (e k : 𝕜) * star (V j k)).symm
  · refine hmono _ _ ?_
    rw [Fin.le_def]; simp
  · refine hmono _ _ ?_
    rw [Fin.le_def]; simp
  · refine hmono _ _ ?_
    rw [Fin.le_def]; simp; omega

/-- Quadratic forms in the eigenbasis. -/
theorem quad (U : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜) (d : Fin q ⊕ Fin m → ℝ) (z : Fin n → 𝕜) :
    star z ⬝ᵥ ((U * diagonal (fun i => (d i : 𝕜)) * Uᴴ) *ᵥ z) =
      ((∑ i, d i * ‖(Uᴴ *ᵥ z) i‖ ^ 2 : ℝ) : 𝕜) := by
  have h : star z ᵥ* U = star (Uᴴ *ᵥ z) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, RCLike.star_def, ← RCLike.conj_mul]
  ring

theorem diag_prod (U : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜) (hU : Uᴴ * U = 1)
    (d e : Fin q ⊕ Fin m → ℝ) :
    (U * diagonal (fun i => (d i : 𝕜)) * Uᴴ) * (U * diagonal (fun i => (e i : 𝕜)) * Uᴴ) =
      U * diagonal (fun i => ((d i * e i : ℝ) : 𝕜)) * Uᴴ := by
  calc _ = U * (diagonal (fun i => (d i : 𝕜)) * (Uᴴ * U) * diagonal (fun i => (e i : 𝕜))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]; congr 3; funext i; push_cast; rfl

theorem err_le (c : ℝ) (U : Matrix (Fin (k + 1)) (Fin q ⊕ Fin m) 𝕜) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (l : Fin q ⊕ Fin m → ℝ) (hl : ∀ i, 0 < l i)
    (hH : (U * diagonal (fun i => (l i : 𝕜)) * Uᴴ).PosDef)
    (z : Fin (k + 1) → 𝕜) (h0 : z 0 ≠ 0) :
    nuclearNorm (U * diagonal (fun i => (l i : 𝕜)) * Uᴴ -
      alg c (Om z) (U * diagonal (fun i => (l i : 𝕜)) * Uᴴ * Om z)) ≤
    eN c l (fun i => ‖(Uᴴ *ᵥ z) i‖ ^ 2) := by
  set H := U * diagonal (fun i => (l i : 𝕜)) * Uᴴ with hHd
  set p : Fin q ⊕ Fin m → ℝ := fun i => ‖(Uᴴ *ᵥ z) i‖ ^ 2 with hp
  have h1 : U * diagonal (fun _ : Fin q ⊕ Fin m => ((1 : ℝ) : 𝕜)) * Uᴴ =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) := by
    have : diagonal (fun _ : Fin q ⊕ Fin m => ((1 : ℝ) : 𝕜)) = 1 := by simp
    rw [this, Matrix.mul_one, hU']
  have hinv : H⁻¹ = U * diagonal (fun i => (((l i)⁻¹ : ℝ) : 𝕜)) * Uᴴ := by
    apply inv_eq_right_inv
    rw [hHd, diag_prod U hU, ← h1]
    congr 3; funext i; rw [mul_inv_cancel₀ (hl i).ne']
  have hh : star z ⬝ᵥ (H⁻¹ *ᵥ z) = (hN l p : 𝕜) := by
    rw [hinv, quad]; congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [hp]; ring
  have hh2 : star z ⬝ᵥ ((H⁻¹ * H⁻¹) *ᵥ z) = ((∑ i, p i / l i ^ 2 : ℝ) : 𝕜) := by
    rw [hinv, diag_prod U hU, quad]; congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [hp]; ring
  have htr : H⁻¹.trace = ((∑ i, 1 / l i : ℝ) : 𝕜) := by
    rw [hinv, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]
    push_cast; exact Finset.sum_congr rfl fun i _ => by simp
  have hS1 : star z ⬝ᵥ z = ((∑ i, p i : ℝ) : 𝕜) := by
    have h := quad U (fun _ => 1) z
    rw [h1, one_mulVec] at h
    rw [h]; congr 1; exact Finset.sum_congr rfl fun i _ => by simp only [hp]; ring
  have hS2 : ∑ i, ‖z i‖ ^ 2 = ∑ i, p i :=
    RCLike.ofReal_injective (K := 𝕜) (by rw [← self_dot, hS1])
  have hSp : 0 < ∑ i, p i := by
    rw [← hS2]
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨0, Finset.mem_univ _, by positivity⟩
  have hfin : H - alg c (Om z) (H * Om z) =
      (((hN l p)⁻¹ - c * gN l p / ∑ i, p i : ℝ) : 𝕜) • vecMulVec z (star z) := by
    rw [alg, ← sub_sub, nystrom_residual z h0 H hH, mid_trace z h0 H hH, mid_one z h0, hh, hh2,
      htr, hS1, smul_smul, ← sub_smul]
    congr 1; rw [gN]; push_cast; ring
  rw [hfin]
  refine (nuc_outer _ z).trans (le_of_eq ?_)
  rw [hS2, eN, sN]
  nth_rw 2 [← abs_of_pos hSp]
  rw [← abs_mul]
  congr 1
  field_simp

end SketchReal
