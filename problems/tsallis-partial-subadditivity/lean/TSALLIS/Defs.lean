import Mathlib

/-! TSALLIS: Besenyei and Petz, "Partial subadditivity of entropies", LAA 439 (2013) 3297-3305,
inequality (8), for every real `q > 1`. Definitions and final statement; no proofs of the claim here. -/

open Matrix Kronecker
open scoped ComplexOrder

namespace TSALLIS

section
variable {n m : Type*}

/-- Reduced density matrix on the first factor (sum over the second factor). -/
def ptr2 [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i i' => ∑ j, ρ (i, j) (i', j)

/-- Reduced density matrix on the second factor (sum over the first factor). -/
def ptr1 [Fintype n] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix m m ℂ :=
  fun j j' => ∑ i, ρ (i, j) (i, j')

/-- `log_q A = (A^(q-1) - 1)/(q-1)`, the power taken by functional calculus. -/
noncomputable def logq {k : Type*} [Fintype k] [DecidableEq k] (q : ℝ) (A : Matrix k k ℂ) :
    Matrix k k ℂ :=
  (q - 1)⁻¹ • (cfc (fun x : ℝ => x ^ (q - 1)) A - 1)

end

/-- Inequality (8) for every real `q > 1`, all finite dimensions, every density matrix `ρ` and every
`T ≥ 0` on the first factor. In `ComplexOrder`, `0 ≤ z` says that `z` is real and nonnegative. -/
def PartialSubadditivity : Prop :=
  ∀ (n m : ℕ) (q : ℝ), 1 < q →
    ∀ ρ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ, ρ.PosSemidef → ρ.trace = 1 →
    ∀ T : Matrix (Fin n) (Fin n) ℂ, T.PosSemidef →
      0 ≤ ((T ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ *
        (logq q ρ - logq q (ptr2 ρ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
          - (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ logq q (ptr1 ρ))).trace

/-! Sanity checks -/

section
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Partial traces of a product. -/
example (A : Matrix n n ℂ) (B : Matrix m m ℂ) : ptr2 (A ⊗ₖ B) = B.trace • A := by
  ext i i'; simp [ptr2, trace, Finset.sum_mul, mul_comm, Finset.mul_sum]

example (A : Matrix n n ℂ) (B : Matrix m m ℂ) : ptr1 (A ⊗ₖ B) = A.trace • B := by
  ext i i'; simp [ptr1, trace, Finset.sum_mul]

/-- The reductions keep the trace. -/
example (ρ : Matrix (n × m) (n × m) ℂ) : (ptr2 ρ).trace = ρ.trace := by
  simp [ptr2, trace, Fintype.sum_prod_type]

/-- For `q = 2`, `log_2 A = A - 1`. -/
example (A : Matrix n n ℂ) (hA : A.IsHermitian) : logq 2 A = A - 1 := by
  have h : cfc (fun x : ℝ => x ^ ((2 : ℝ) - 1)) A = A := by
    norm_num; exact cfc_id' ℝ A hA
  rw [logq, h]; norm_num

/-- The logarithm of the identity is zero. -/
example (q : ℝ) : logq q (1 : Matrix n n ℂ) = 0 := by
  have h : cfc (fun x : ℝ => x ^ (q - 1)) (1 : Matrix n n ℂ) = 1 := by
    simpa using cfc_algebraMap (A := Matrix n n ℂ) (1 : ℝ) (fun x : ℝ => x ^ (q - 1))
  rw [logq, h]; simp

/-- The hypotheses can hold together (two qubits, a pure state). -/
example : ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 := by
  refine ⟨diagonal fun i => if i = (0, 0) then 1 else 0, ?_, ?_⟩
  · rw [posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
  · simp [trace_diagonal]
end

end TSALLIS
