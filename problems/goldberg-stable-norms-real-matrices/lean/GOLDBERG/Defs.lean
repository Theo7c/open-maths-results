import Mathlib

/-!
# Goldberg's conjecture: a norm on real `n × n` matrices is stable iff it is spectrally dominant

Definitions and final statements. `‖A‖` is the Euclidean operator norm
(`Matrix.Norms.L2Operator`); `rho` is the usual spectral radius (over the complex eigenvalues).
-/

open scoped Matrix.Norms.L2Operator

namespace GOLDBERG

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The same matrix with complex entries. -/
noncomputable abbrev toC {n : ℕ} (A : Mat n) : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal

/-- Spectral radius: the largest modulus of a complex eigenvalue. -/
noncomputable def rho {n : ℕ} (A : Mat n) : ℝ := (spectralRadius ℂ (toC A)).toReal

/-- `N` is a norm on the real vector space of `n × n` matrices (no submultiplicativity). -/
structure IsNorm {n : ℕ} (N : Mat n → ℝ) : Prop where
  add_le : ∀ A B, N (A + B) ≤ N A + N B
  smul : ∀ (c : ℝ) A, N (c • A) = |c| * N A
  eq_zero : ∀ A, N A = 0 → A = 0

/-- `N(A^k) ≤ σ N(A)^k` for all `A` and `k ≥ 1`, for one `σ`. -/
def Stable {n : ℕ} (N : Mat n → ℝ) : Prop :=
  ∃ σ : ℝ, ∀ (A : Mat n) (k : ℕ), 1 ≤ k → N (A ^ k) ≤ σ * N A ^ k

/-- `N(A) ≥ ρ(A)` for all `A`. -/
def SpectrallyDominant {n : ℕ} (N : Mat n → ℝ) : Prop := ∀ A : Mat n, rho A ≤ N A

/-- **Theorem 1** (Goldberg's conjecture). -/
def Theorem1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ N : Mat n → ℝ, IsNorm N → (Stable N ↔ SpectrallyDominant N)

/-- **Theorem 2.** -/
def Theorem2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ S : Set (Mat n), Convex ℝ S →
    (∀ E : Mat n, ‖E‖ ≤ δ → E ∈ S) → (∀ A ∈ S, rho A ≤ 1) →
    ∀ A ∈ S, ∀ k : ℕ, ‖A ^ k‖ ≤ C * (δ ^ 3)⁻¹

/-- Theorem 2 with the better exponent 2 (not in the paper). -/
def Theorem2Sharper : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ S : Set (Mat n), Convex ℝ S →
    (∀ E : Mat n, ‖E‖ ≤ δ → E ∈ S) → (∀ A ∈ S, rho A ≤ 1) →
    ∀ A ∈ S, ∀ k : ℕ, ‖A ^ k‖ ≤ C * (δ ^ 2)⁻¹

/-! ### Checks on the definitions -/

/-- `rho` is attained at a complex eigenvalue. -/
theorem exists_rho {n : ℕ} (hn : 1 ≤ n) (A : Mat n) :
    ∃ l ∈ spectrum ℂ (toC A), ‖l‖ = rho A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨l, hl, h⟩ := spectrum.exists_nnnorm_eq_spectralRadius (toC A)
  exact ⟨l, hl, by rw [rho, ← h]; simp⟩

/-- `rho` bounds every complex eigenvalue. -/
theorem norm_le_rho {n : ℕ} (hn : 1 ≤ n) (A : Mat n) {l : ℂ} (hl : l ∈ spectrum ℂ (toC A)) :
    ‖l‖ ≤ rho A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨m, hm, h⟩ := spectrum.exists_nnnorm_eq_spectralRadius (toC A)
  have h1 : (‖l‖₊ : ENNReal) ≤ spectralRadius ℂ (toC A) := by
    rw [_root_.spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (toC A)) => (‖k‖₊ : ENNReal)) l hl
  rw [rho, ← h]
  rw [← h] at h1
  simpa using NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 h1)

/-- The rotation by a right angle has no real eigenvalue, but its spectral radius is 1. -/
example : rho !![0, -1; 1, 0] = 1 := by
  obtain ⟨l, hl, h⟩ := exists_rho (n := 2) (by norm_num) !![0, -1; 1, 0]
  rw [← h]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_fin_two] at hl
  simp [Matrix.trace_fin_two, Matrix.det_fin_two] at hl
  have h2 : ‖l‖ ^ 2 = 1 := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left hl]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2

/-- The operator norm is a norm in the sense used here, and it is stable. -/
example {n : ℕ} : IsNorm (fun A : Mat n => ‖A‖) ∧ Stable (fun A : Mat n => ‖A‖) :=
  ⟨⟨norm_add_le, fun c A => by simp [norm_smul], fun _ h => norm_eq_zero.1 h⟩,
    1, fun A k hk => by simpa using norm_pow_le' A hk⟩

/-- Half the operator norm is a norm but is not spectrally dominant (identity matrix). -/
example : ¬ SpectrallyDominant (fun A : Mat 1 => ‖A‖ / 2) := by
  intro h
  have h1 := h 1
  have h2 : (1 : ℂ) ∈ spectrum ℂ (toC (1 : Mat 1)) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]; simp [toC, Matrix.charpoly]
  have h3 := norm_le_rho le_rfl _ h2
  have h4 : ‖(1 : Mat 1)‖ = 1 := norm_one
  simp only [h4, norm_one] at h1 h3
  linarith

end GOLDBERG
