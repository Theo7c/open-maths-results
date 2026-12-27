/-
Rotation to the eigenbasis of `B Bᵀ`: `projProduct X` becomes `cay B' L` with `B' B'ᵀ = diag g`, and the
symmetric comparison matrix becomes `diag (cayS g)`. Traces, Frobenius norms and `TrBd` do not change.
-/
import SevenCore
import SectionSix
import PowerCompare

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

theorem exists_frame {X : Mat} (hd : 0 < d) (h : EventE1 41 X) :
    ∃ (B L : Mat) (e : Fin d ≃ Fin d), Adm B L 47 ∧
      B * Bᵀ = diagonal (fun i => gEig ((1 / √d : ℝ) • X) (e i)) ∧
      (∀ s : ℕ, (cay B L ^ s).trace = (projProduct X ^ s).trace) ∧
      (∀ s : ℕ, frobSq (cay B L ^ s) = frobSq (projProduct X ^ s)) ∧
      ∀ (n : ℕ) (η : ℝ), 0 ≤ η →
        TrBd (projProduct X ^ n - symA ((1 / √d : ℝ) • X)ᵀ ^ n) η →
        TrBd (cay B L ^ n - diagonal fun i => cayS (gEig ((1 / √d : ℝ) • X) (e i)) ^ n) η := by
  set B₀ := (1 / √d : ℝ) • X with hB₀
  obtain ⟨e, he⟩ := exists_relabel B₀
  set U : Mat := ((isHermitian_gram B₀ᵀ).eigenvectorUnitary : Mat) with hU
  have hUU : Uᵀ * U = 1 := eigU_mul' B₀ᵀ
  have hUU' : U * Uᵀ = 1 := eigU_mul B₀ᵀ
  have hUn : ‖U‖ ≤ 1 := norm_le_one_of_dot fun x => le_of_eq (by
    rw [dot_mulVec_transpose, mulVec_mulVec, hUU, one_mulVec])
  have hUn' : ‖Uᵀ‖ ≤ 1 := by rwa [norm_transpose']
  have hA := adm_middle h
  rw [← hB₀] at hA
  have hproj := projProduct_cay hd h
  rw [← hB₀] at hproj
  set L := middle B₀ with hL
  have hgram : gram (Uᵀ * B₀) = gram B₀ := by
    rw [gram, gram, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hUU', Matrix.one_mul]
  have hc : cay (Uᵀ * B₀) L = Uᵀ * projProduct X * U := by
    rw [hproj, cay, cay, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hUU]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hpow : ∀ m : ℕ, cay (Uᵀ * B₀) L ^ m = Uᵀ * projProduct X ^ m * U := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hUU]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ, hc]
      calc _ = Uᵀ * projProduct X ^ m * (U * Uᵀ) * projProduct X * U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hspec : ∀ f : ℝ → ℝ, Uᵀ * specFn B₀ᵀ f * U = diagonal fun i => f (gEig B₀ (e i)) := by
    intro f
    rw [specFn]
    simp only [he]
    calc _ = (Uᵀ * U) * diagonal (fun i => f (gEig B₀ (e i))) * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have htr : ∀ M : Mat, (Uᵀ * M * U).trace = M.trace := fun M => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  refine ⟨Uᵀ * B₀, L, e, ⟨hA.unit, fun p => by rw [hgram]; exact hA.form p, hA.norm⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := hspec fun g => g
    rw [specFn_id, gram, transpose_transpose] at h1
    rw [← h1, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  · intro s; rw [hpow, htr]
  · intro s
    rw [hpow, frobSq_eq_trace, frobSq_eq_trace, transpose_mul, transpose_mul, transpose_transpose]
    rw [← htr ((projProduct X ^ s)ᵀ * projProduct X ^ s)]
    congr 1
    calc _ = Uᵀ * (projProduct X ^ s)ᵀ * (U * Uᵀ) * projProduct X ^ s * U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · intro n η hη hT
    have h1 : cay (Uᵀ * B₀) L ^ n - diagonal (fun i => cayS (gEig B₀ (e i)) ^ n)
        = Uᵀ * (projProduct X ^ n - symA B₀ᵀ ^ n) * U := by
      rw [hpow, symA_eq_specFn, specFn_pow, Matrix.mul_sub, Matrix.sub_mul, hspec]
    rw [h1]
    refine ((hT.mul_left hη _).mul_right (by positivity) _).mono ?_
    calc _ ≤ 1 * (1 * η) := mul_le_mul hUn (mul_le_mul_of_nonneg_right hUn' hη) (by positivity)
          zero_le_one
      _ = η := by ring

end B301

#print axioms B301.exists_frame
