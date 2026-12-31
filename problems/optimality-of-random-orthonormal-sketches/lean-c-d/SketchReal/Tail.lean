import SketchReal.Nuc
import SketchReal.Scalar

/-! Lower bound for the best rank-`q` error, for every `q`. -/

open Matrix WithLp Module
open scoped ComplexOrder RealInnerProductSpace

namespace SketchReal

variable {𝕜 : Type} [RCLike 𝕜] {n q m : ℕ}

/-- A matrix of rank at most `q` is killed on the left by a projection of trace `m = n - q`. -/
theorem exists_kill (hn : q + m = n) (B : Matrix (Fin n) (Fin n) 𝕜) (hB : B.rank ≤ q) :
    ∃ Q : Matrix (Fin n) (Fin n) 𝕜, Qᴴ = Q ∧ Q * Q = Q ∧ Q * B = 0 ∧ Q.trace = m := by
  let S := LinearMap.range (toEuclideanLin B)
  have h1 : finrank 𝕜 S ≤ q := by
    have : B.rank = finrank 𝕜 S := by
      let b := (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
      have e : toEuclideanLin B = toLin b b B := by rw [toEuclideanLin_eq_toLin_orthonormal]
      rw [rank_eq_finrank_range_toLin B b b, ← e]
    omega
  have h2 := S.finrank_add_finrank_orthogonal
  have h3 : m ≤ finrank 𝕜 Sᗮ := by rw [finrank_euclideanSpace] at h2; simp at h2; omega
  let b := stdOrthonormalBasis 𝕜 Sᗮ
  let C : Matrix (Fin n) (Fin m) 𝕜 :=
    Matrix.of fun i j => (b (Fin.castLE h3 j) : EuclideanSpace 𝕜 (Fin n)) i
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

/-- Best rank-`q` error of a diagonalised Hermitian matrix. -/
theorem tail_ge (hn : q + m = n) (U : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜)
    (hU' : U * Uᴴ = 1) {l : Fin q ⊕ Fin m → ℝ} {a b : Fin m} (hl : Spec l a b) :
    ∑ j, l (.inr j) ≤ tailNuc q (U * diagonal (fun i => (l i : 𝕜)) * Uᴴ) := by
  have : Nonempty {B : Matrix (Fin n) (Fin n) 𝕜 // B.rank ≤ q} := ⟨⟨0, by simp⟩⟩
  refine le_ciInf fun ⟨B, hB⟩ => ?_
  obtain ⟨Q, hQ, hQ2, hQB, hQt⟩ := exists_kill hn B hB
  refine le_trans ?_ (compress_le _ Q hQ hQ2)
  set P : Matrix (Fin q ⊕ Fin m) (Fin q ⊕ Fin m) 𝕜 := Uᴴ * Q * U with hP
  have hPs : Pᴴ = P := by simp [hP, conjTranspose_mul, hQ, Matrix.mul_assoc]
  have hPP : P * P = P := by
    calc _ = Uᴴ * (Q * (U * Uᴴ) * Q) * U := by simp only [hP, Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.mul_one, hQ2]
  have hPt : P.trace = m := by
    rw [hP, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one, hQt]
  let r : Fin q ⊕ Fin m → ℝ := fun i => ∑ j, ‖P i j‖ ^ 2
  have hr : ∀ i, P i i = (r i : 𝕜) := by
    intro i
    conv_lhs => rw [← hPP]
    simp only [r]
    push_cast
    rw [mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : P j i = star (P i j) := by conv_lhs => rw [← hPs, conjTranspose_apply]
    rw [this, RCLike.star_def, RCLike.mul_conj]
  have r0 : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => sq_nonneg _
  have r1 : ∀ i, r i ≤ 1 := by
    intro i
    have h1 : ‖P i i‖ ^ 2 ≤ r i :=
      Finset.single_le_sum (f := fun j => ‖P i j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hr, RCLike.norm_ofReal, sq_abs] at h1
    nlinarith [r0 i]
  have hrs : ∑ i, r i = m := by
    rw [trace] at hPt
    simp only [diag, hr] at hPt
    exact_mod_cast hPt
  have key : RCLike.re (Q * (U * diagonal (fun i => (l i : 𝕜)) * Uᴴ - B)).trace =
      ∑ i, l i * r i := by
    rw [Matrix.mul_sub, hQB, sub_zero]
    have : (Q * (U * diagonal (fun i => (l i : 𝕜)) * Uᴴ)).trace =
        (P * diagonal (fun i => (l i : 𝕜))).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm, hP]; simp only [Matrix.mul_assoc]
    rw [this, trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag, mul_diagonal, hr, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm]
  rw [key, Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type] at hrs
  have h1 : l (.inr a) * ∑ i : Fin q, r (.inl i) ≤ ∑ i : Fin q, l (.inl i) * r (.inl i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl.top i) (r0 _)
  have h2 : ∑ j : Fin m, l (.inr j) * (1 - r (.inr j)) ≤
      l (.inr a) * ∑ j : Fin m, (1 - r (.inr j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hl.le j) (by linarith [r1 (.inr j)])
  have h3 : ∑ j : Fin m, (1 - r (.inr j)) = ∑ i : Fin q, r (.inl i) := by
    rw [Finset.sum_sub_distrib]; simp; linarith
  have h4 : ∑ j : Fin m, l (.inr j) * (1 - r (.inr j)) =
      ∑ j, l (.inr j) - ∑ j : Fin m, l (.inr j) * r (.inr j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h4] at h2
  linarith

end SketchReal
