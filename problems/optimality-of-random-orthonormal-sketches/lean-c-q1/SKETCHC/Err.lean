import SKETCHC.Nys
import Mathlib.Data.Fin.Tuple.Sort

/-! Diagonalisation of `H`, and the error in terms of eigenvalues and Gaussian coordinates. -/

open Matrix
open scoped ComplexOrder ComplexConjugate

namespace SKETCHC

/-- A positive definite `H` in an eigenbasis with decreasing eigenvalues. -/
theorem exists_diag (H : M3) (hH : H.PosDef) : ∃ (U : M3) (l : Fin 3 → ℝ), Uᴴ * U = 1 ∧
    H = U * diagonal (fun i => (l i : ℂ)) * Uᴴ ∧ (∀ i, 0 < l i) ∧ l 1 ≤ l 0 ∧ l 2 ≤ l 1 := by
  let e := hH.isHermitian.eigenvalues
  let σ := Tuple.sort fun i => -e i
  have hσ : Monotone ((fun i => -e i) ∘ σ) := Tuple.monotone_sort _
  let V : M3 := hH.isHermitian.eigenvectorUnitary.1
  have hV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hH.isHermitian.eigenvectorUnitary.2
  have hs : H = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := hH.isHermitian.spectral_theorem
  refine ⟨V.submatrix id σ, fun i => e (σ i), ?_, ?_, fun i => hH.eigenvalues_pos _, ?_, ?_⟩
  · ext a b
    have h : (Vᴴ * V) (σ a) (σ b) = (1 : M3) (σ a) (σ b) := by rw [hV]
    simp only [mul_apply, one_apply, σ.injective.eq_iff] at h ⊢
    exact h
  · conv_lhs => rw [hs]
    ext i j
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, submatrix_apply, conjTranspose_apply, id]
    exact (Equiv.sum_comp σ fun k => V i k * (e k : ℂ) * star (V j k)).symm
  · have := hσ (show (0 : Fin 3) ≤ 1 by decide)
    simpa using this
  · have := hσ (show (1 : Fin 3) ≤ 2 by decide)
    simpa using this

/-- Quadratic forms in the eigenbasis. -/
theorem quad (U : M3) (d : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    star z ⬝ᵥ ((U * diagonal (fun i => (d i : ℂ)) * Uᴴ) *ᵥ z) =
      ((∑ i, d i * ‖(Uᴴ *ᵥ z) i‖ ^ 2 : ℝ) : ℂ) := by
  have h : star z ᵥ* U = star (Uᴴ *ᵥ z) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, RCLike.star_def, ← Complex.conj_mul']
  ring

theorem err_le (c : ℝ) (U : M3) (hU : Uᴴ * U = 1) (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    (z : Fin 3 → ℂ) (h0 : z 0 ≠ 0) (hp : ∀ i, 0 < ‖(Uᴴ *ᵥ z) i‖ ^ 2) :
    nuclearNorm (U * diagonal (fun i => (l i : ℂ)) * Uᴴ -
      alg c (Om z) (U * diagonal (fun i => (l i : ℂ)) * Uᴴ * Om z)) ≤
    eN c (l 0) (l 1) (l 2) (‖(Uᴴ *ᵥ z) 0‖ ^ 2) (‖(Uᴴ *ᵥ z) 1‖ ^ 2) (‖(Uᴴ *ᵥ z) 2‖ ^ 2) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  set H : M3 := U * diagonal (fun i => (l i : ℂ)) * Uᴴ with hHd
  set p0 := ‖(Uᴴ *ᵥ z) 0‖ ^ 2 with e0
  set p1 := ‖(Uᴴ *ᵥ z) 1‖ ^ 2 with e1
  set p2 := ‖(Uᴴ *ᵥ z) 2‖ ^ 2 with e2
  have q0 : 0 < p0 := hp 0
  have q1 : 0 < p1 := hp 1
  have q2 : 0 < p2 := hp 2
  have l0 := hl 0
  have l1 := hl 1
  have l2 := hl 2
  have lne : ∀ i, (l i : ℂ) ≠ 0 := fun i => by exact_mod_cast (hl i).ne'
  have hHs : Hᴴ = H := by
    have : (diagonal (fun i => (l i : ℂ)))ᴴ = diagonal (fun i => (l i : ℂ)) := by
      rw [diagonal_conjTranspose]; congr 1; funext i; simp
    rw [hHd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, this,
      Matrix.mul_assoc]
  have hdU : U.det * Uᴴ.det = 1 := by rw [← det_mul, hU', det_one]
  have hdet : H.det = ((l 0 * l 1 * l 2 : ℝ) : ℂ) := by
    rw [hHd, det_mul, det_mul, det_diagonal, Fin.prod_univ_three]
    push_cast
    linear_combination ((l 0 : ℂ) * l 1 * l 2) * hdU
  have hd : IsUnit H.det := by
    rw [hdet, isUnit_iff_ne_zero]; exact_mod_cast (by positivity : 0 < l 0 * l 1 * l 2).ne'
  have htr : H.trace = ((l 0 + l 1 + l 2 : ℝ) : ℂ) := by
    rw [hHd, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal,
      Fin.sum_univ_three]
    push_cast; rfl
  have hinv : H⁻¹ = U * diagonal (fun i => (((l i)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    apply inv_eq_right_inv
    have hD : diagonal (fun i => (l i : ℂ)) * diagonal (fun i => (((l i)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; push_cast; exact mul_inv_cancel₀ (lne i)
    calc _ = U * (diagonal (fun i => (l i : ℂ)) * (Uᴴ * U) *
          diagonal (fun i => (((l i)⁻¹ : ℝ) : ℂ))) * Uᴴ := by simp only [hHd, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hD, Matrix.mul_one, hU']
  set T := p0 / l 0 + p1 / l 1 + p2 / l 2 with hT
  have hTp : 0 < T := by positivity
  have hh : star z ⬝ᵥ (H⁻¹ *ᵥ z) = (T : ℂ) := by
    rw [hinv, quad, Fin.sum_univ_three]; congr 1; rw [hT]; ring
  have hhH : star z ⬝ᵥ (H *ᵥ z) = ((p0 * l 0 + p1 * l 1 + p2 * l 2 : ℝ) : ℂ) := by
    rw [hHd, quad, Fin.sum_univ_three]; congr 1; ring
  have hS1 : star z ⬝ᵥ z = ((p0 + p1 + p2 : ℝ) : ℂ) := by
    have h := quad U (fun _ => 1) z
    have h1 : diagonal (fun _ : Fin 3 => ((1 : ℝ) : ℂ)) = 1 := by simp
    rw [h1, Matrix.mul_one, hU', one_mulVec, Fin.sum_univ_three] at h
    rw [h]; congr 1; ring
  have hS2 : ∑ i, ‖z i‖ ^ 2 = p0 + p1 + p2 := by
    apply Complex.ofReal_injective
    rw [← hS1, dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  have hSp : 0 < p0 + p1 + p2 := by positivity
  have hadj : adjugate H = H.det • H⁻¹ := by
    rw [inv_def, smul_smul, Ring.mul_inverse_cancel _ hd, one_smul]
  have hc : conj (z 0) * z 0 ≠ 0 := mul_ne_zero (by simpa using h0) h0
  have hg : gD (Om z) (H * Om z) = ((gN (l 0) (l 1) (l 2) p0 p1 p2 : ℝ) : ℂ) := by
    rw [gD, det_K, tr_K, mul_div_mul_left _ _ hc, hadj, smul_mulVec, dotProduct_smul, hh, hhH, hS1,
      hdet, htr, smul_eq_mul, gN, ← hT]
    push_cast; rfl
  have hres := nystrom_residual z h0 H hHs hd (by rw [hh]; exact_mod_cast hTp.ne')
  have hfin : H - alg c (Om z) (H * Om z) =
      ((T⁻¹ - c * gN (l 0) (l 1) (l 2) p0 p1 p2 / (p0 + p1 + p2) : ℝ) : ℂ) •
        vecMulVec z (star z) := by
    rw [alg, zOf_Om, ← sub_sub, hres, hh, hg, hS1, ← sub_smul]
    congr 1; push_cast; rfl
  rw [hfin]
  refine (nuc_outer _ z).trans (le_of_eq ?_)
  rw [hS2, eN, sN, ← hT, ← abs_of_pos hSp, ← abs_mul, abs_of_pos hSp]
  congr 1
  field_simp

end SKETCHC
