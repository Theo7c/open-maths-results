import SketchReal.Gauss2

/-! Nuclear norm of a real multiple of `z z*`, and compression to a projection.
Generalised from the complex `3 × 3` case in `SKETCHC/Nuc`. -/

open Matrix WithLp Module
open scoped ComplexOrder RealInnerProductSpace

namespace SketchReal

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem self_dot (z : Fin n → 𝕜) : star z ⬝ᵥ z = ((∑ i, ‖z i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast; rfl

theorem outer_sq (z : Fin n → 𝕜) : vecMulVec z (star z) * vecMulVec z (star z) =
    ((∑ i, ‖z i‖ ^ 2 : ℝ) : 𝕜) • vecMulVec z (star z) := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, ← self_dot, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem outer_star (z : Fin n → 𝕜) : (vecMulVec z (star z))ᴴ = vecMulVec z (star z) := by
  ext i j; simp [vecMulVec_apply, mul_comm]

theorem outer_trace (z : Fin n → 𝕜) :
    (vecMulVec z (star z)).trace = ((∑ i, ‖z i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [trace, diag, vecMulVec_apply, Pi.star_apply, RCLike.star_def, RCLike.mul_conj]
  push_cast; rfl

theorem nuc_outer (t : ℝ) (z : Fin n → 𝕜) :
    nuclearNorm ((t : 𝕜) • vecMulVec z (star z)) ≤ |t| * ∑ i, ‖z i‖ ^ 2 := by
  set S := ∑ i, ‖z i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set M : Matrix (Fin n) (Fin n) 𝕜 := (t : 𝕜) • vecMulVec z (star z) with hM
  have hG : Mᴴ * M = ((t ^ 2 * S : ℝ) : 𝕜) • vecMulVec z (star z) := by
    rw [hM, conjTranspose_smul, outer_star, smul_mul_smul_comm, outer_sq, smul_smul]
    congr 1; rw [← hS, RCLike.star_def, RCLike.conj_ofReal]; push_cast; ring
  have hH := isHermitian_conjTranspose_mul_self M
  have hnn := (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  set α := t ^ 2 * S * S with hα
  have hα0 : 0 ≤ α := by positivity
  have hGG : (Mᴴ * M) * (Mᴴ * M) = (α : 𝕜) • (Mᴴ * M) := by
    rw [hG, smul_mul_smul_comm, outer_sq, smul_smul, smul_smul]
    congr 1; rw [← hS, hα]; push_cast; ring
  have hm : ∀ i, hH.eigenvalues i * hH.eigenvalues i = α * hH.eigenvalues i := by
    intro i
    have h1 := hH.mulVec_eigenvectorBasis i
    have h2 := congrArg (fun X : Matrix (Fin n) (Fin n) 𝕜 => X *ᵥ ⇑(hH.eigenvectorBasis i)) hGG
    simp only [← mulVec_mulVec, smul_mulVec, h1, mulVec_smul] at h2
    have h0 : (hH.eigenvectorBasis i) ≠ 0 := hH.eigenvectorBasis.orthonormal.ne_zero i
    obtain ⟨k, hk⟩ : ∃ k, (hH.eigenvectorBasis i) k ≠ 0 := by
      by_contra hc; push Not at hc; exact h0 (by ext k; simpa using hc k)
    have h3 := congrFun h2 k
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul, ← mul_assoc] at h3
    refine RCLike.ofReal_injective (K := 𝕜) ?_
    push_cast
    exact mul_right_cancel₀ hk h3
  have htr : ∑ i, hH.eigenvalues i = α := by
    have h := hH.trace_eq_sum_eigenvalues
    have h' : (Mᴴ * M).trace = (α : 𝕜) := by
      rw [hG, trace_smul, outer_trace, ← hS, hα, smul_eq_mul]; push_cast; ring
    apply RCLike.ofReal_injective (K := 𝕜)
    push_cast
    exact h.symm.trans h'
  have hs : ∀ i, √(hH.eigenvalues i) * √α = hH.eigenvalues i := by
    intro i
    rcases eq_or_ne (hH.eigenvalues i) 0 with h | h
    · simp [h]
    · rw [← mul_right_cancel₀ h (hm i), Real.mul_self_sqrt (hnn i)]
  have hr : √α = |t| * S := by
    rw [hα, show t ^ 2 * S * S = (|t| * S) ^ 2 by rw [mul_pow, sq_abs]; ring,
      Real.sqrt_sq (by positivity)]
  rw [← hr]
  change ∑ i, √(hH.eigenvalues i) ≤ √α
  rcases hα0.eq_or_lt with h | h
  · have : ∀ i, hH.eigenvalues i = 0 := fun i => by
      have := hm i; rw [← h, zero_mul] at this; exact mul_self_eq_zero.1 this
    simp [this]
  · have hp := Real.sqrt_pos.2 h
    refine le_of_mul_le_mul_right ?_ hp
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => hs i, htr, Real.mul_self_sqrt hα0]

/-- Compressing to a projection does not exceed the nuclear norm. -/
theorem compress_le (M Q : Matrix (Fin n) (Fin n) 𝕜) (hQ : Qᴴ = Q) (hQ2 : Q * Q = Q) :
    RCLike.re (Q * M).trace ≤ nuclearNorm M := by
  have hH := isHermitian_conjTranspose_mul_self M
  let v := hH.eigenvectorBasis
  have hv : ∀ i, ‖v i‖ = 1 := v.orthonormal.1
  let V : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => v j i
  have hV : Vᴴ * V = 1 := by
    ext a b
    have := (orthonormal_iff_ite.1 v.orthonormal) a b
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [one_apply, ← this, mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by simp [V, mul_comm]
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have htr : RCLike.re (Q * M).trace = ∑ i, ⟪v i, app (Q * M) (v i)⟫ := by
    have : (Q * M).trace = (Vᴴ * (Q * M) * V).trace := by
      rw [trace_mul_comm (Vᴴ * (Q * M)) V, ← Matrix.mul_assoc V, hV', Matrix.one_mul]
    rw [this, trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_eq, app_apply, diag, Matrix.mul_assoc, mul_apply, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      simp [V, mul_apply, mulVec, dotProduct, mul_comm]
  rw [htr]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖app M (v i)‖ = √(hH.eigenvalues i) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq
      ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i) (norm_nonneg _), ← sq,
      ← real_inner_self_eq_norm_sq, inner_app, app_app]
    have : app (Mᴴ * M) (v i) = hH.eigenvalues i • v i := by
      rw [app_apply]
      have := hH.mulVec_eigenvectorBasis i
      ext k; exact congrFun this k
    rw [this, inner_smul_right, real_inner_self_eq_norm_sq, hv]; simp
  have h2 : ‖app Q (v i)‖ ≤ 1 := by
    have h3 : ‖app Q (v i)‖ ^ 2 = ⟪v i, app Q (v i)⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_app, app_app, hQ, hQ2]
    have h4 := real_inner_le_norm (v i) (app Q (v i))
    rw [hv, one_mul, ← h3] at h4
    nlinarith [norm_nonneg (app Q (v i))]
  calc _ = ⟪app Q (v i), app M (v i)⟫ := by rw [inner_app, app_app, hQ]
    _ ≤ ‖app Q (v i)‖ * ‖app M (v i)‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖app M (v i)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = _ := by rw [one_mul, h1]

end SketchReal
