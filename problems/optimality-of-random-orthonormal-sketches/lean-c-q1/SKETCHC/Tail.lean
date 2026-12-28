import SKETCHC.Nuc

/-! Lower bound for the best rank-one error. -/

open Matrix WithLp Module
open scoped ComplexOrder RealInnerProductSpace

namespace SKETCHC

/-- A matrix of rank at most one is killed on the left by a projection of trace two. -/
theorem exists_kill (B : M3) (hB : B.rank ≤ 1) :
    ∃ Q : M3, Qᴴ = Q ∧ Q * Q = Q ∧ Q * B = 0 ∧ Q.trace = 2 := by
  let S := LinearMap.range (toEuclideanLin B)
  have h1 : finrank ℂ S ≤ 1 := by
    have : B.rank = finrank ℂ S := by
      let b := (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis
      have e : toEuclideanLin B = toLin b b B := by rw [toEuclideanLin_eq_toLin_orthonormal]
      rw [rank_eq_finrank_range_toLin B b b, ← e]
    omega
  have h2 := S.finrank_add_finrank_orthogonal
  have h3 : 2 ≤ finrank ℂ Sᗮ := by rw [finrank_euclideanSpace] at h2; simp at h2; omega
  let b := stdOrthonormalBasis ℂ Sᗮ
  let C : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of fun i j => (b (Fin.castLE h3 j) : EuclideanSpace ℂ (Fin 3)) i
  have hb := (b.orthonormal.comp_linearIsometry Sᗮ.subtypeₗᵢ).comp _ (Fin.castLE_injective h3)
  have hC : Cᴴ * C = 1 := by
    ext a c
    have := (orthonormal_iff_ite.1 hb) a c
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [one_apply, ← this, mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by simp [C, mul_comm]
  have hCB : Cᴴ * B = 0 := by
    ext a j
    have := (Submodule.mem_orthogonal S _).1 (b (Fin.castLE h3 a)).2
      (toEuclideanLin B (EuclideanSpace.single j 1)) ⟨_, rfl⟩
    rw [← inner_conj_symm, map_eq_zero, EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [mul_apply, dotProduct, C, mul_comm] using this
  refine ⟨C * Cᴴ, by simp, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hCB, Matrix.mul_zero]
  · rw [trace_mul_comm, hC]; simp

/-- Best rank-one error of a diagonalised Hermitian matrix. -/
theorem tail_ge (U : M3) (hU : Uᴴ * U = 1) (l : Fin 3 → ℝ) (h01 : l 1 ≤ l 0) (h12 : l 2 ≤ l 1) :
    l 1 + l 2 ≤ tailNuc 1 (U * diagonal (fun i => (l i : ℂ)) * Uᴴ) := by
  have : Nonempty {B : M3 // B.rank ≤ 1} := ⟨⟨0, by simp⟩⟩
  refine le_ciInf fun ⟨B, hB⟩ => ?_
  obtain ⟨Q, hQ, hQ2, hQB, hQt⟩ := exists_kill B hB
  refine le_trans ?_ (compress_le _ Q hQ hQ2)
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  set P : M3 := Uᴴ * Q * U with hP
  have hPs : Pᴴ = P := by simp [hP, conjTranspose_mul, hQ, Matrix.mul_assoc]
  have hPP : P * P = P := by
    calc _ = Uᴴ * (Q * (U * Uᴴ) * Q) * U := by simp only [hP, Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.mul_one, hQ2]
  have hPt : P.trace = 2 := by
    rw [hP, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one, hQt]
  let q : Fin 3 → ℝ := fun i => ∑ j, ‖P i j‖ ^ 2
  have hq : ∀ i, P i i = (q i : ℂ) := by
    intro i
    conv_lhs => rw [← hPP]
    simp only [q]
    push_cast
    rw [mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : P j i = star (P i j) := by conv_lhs => rw [← hPs, conjTranspose_apply]
    rw [this, RCLike.star_def, Complex.mul_conj']
  have hq1 : ∀ i, q i ≤ 1 := by
    intro i
    have h1 : ‖P i i‖ ^ 2 ≤ q i :=
      Finset.single_le_sum (f := fun j => ‖P i j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    nlinarith
  have hqs : q 0 + q 1 + q 2 = 2 := by
    rw [trace, Fin.sum_univ_three] at hPt
    simp only [diag, hq] at hPt
    exact_mod_cast hPt
  have key : (Q * (U * diagonal (fun i => (l i : ℂ)) * Uᴴ - B)).trace.re =
      l 0 * q 0 + l 1 * q 1 + l 2 * q 2 := by
    rw [Matrix.mul_sub, hQB, sub_zero]
    have : (Q * (U * diagonal (fun i => (l i : ℂ)) * Uᴴ)).trace =
        (P * diagonal (fun i => (l i : ℂ))).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm, hP]; simp only [Matrix.mul_assoc]
    rw [this, trace, Fin.sum_univ_three]
    simp only [diag, mul_diagonal, hq, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re]
    ring
  rw [key]
  have e0 : 0 ≤ q 0 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have e2 := hq1 2
  have e1 : q 1 = 2 - q 0 - q 2 := by linarith
  rw [e1]
  nlinarith [mul_nonneg (sub_nonneg.2 h01) e0,
    mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 e2)]

end SKETCHC
