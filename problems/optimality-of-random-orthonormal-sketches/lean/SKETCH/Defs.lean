import Mathlib

/-! Epperly–Webber, arXiv:2605.19096v2, Conjecture 7.1: definitions and statements. -/

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

namespace SKETCH

universe u

/-- `α = 1` for `ℝ` and `α = 0` for `ℂ`. -/
noncomputable def alpha (𝕜 : Type) [RCLike 𝕜] : ℕ := 2 - Module.finrank ℝ 𝕜

/-- Squared Frobenius norm. -/
def frobSq {𝕜 : Type} [RCLike 𝕜] {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

/-- The least-squares optimum `min_X ‖B - A X‖²`, which is `‖B - A A⁺ B‖²`. -/
noncomputable def lsq {𝕜 : Type} [RCLike 𝕜] {n d p : ℕ}
    (A : Matrix (Fin n) (Fin d) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜) : ℝ :=
  ⨅ X : Matrix (Fin d) (Fin p) 𝕜, frobSq (B - A * X)

/-- Squared Frobenius error of the best approximation of rank at most `q`. -/
noncomputable def tailSq {𝕜 : Type} [RCLike 𝕜] {m n : ℕ} (q : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ⨅ B : {B : Matrix (Fin m) (Fin n) 𝕜 // B.rank ≤ q}, frobSq (A - B.1)

/-- Nuclear norm: the sum of the square roots of the eigenvalues of `M* M`. -/
noncomputable def nuclearNorm {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- Nuclear-norm error of the best approximation of rank at most `q`. -/
noncomputable def tailNuc {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (q : ℕ)
    (H : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  ⨅ B : {B : Matrix (Fin n) (Fin n) 𝕜 // B.rank ≤ q}, nuclearNorm (H - B.1)

/-- Conjecture 7.1(a). The probability space `Θ` carries the embedding `Ω`; the algorithm may
use the whole sample point `θ`, so it knows `Ω θ` and may use any further randomness.
`∀ X, A * X ≠ B` says `B ≠ A A⁺ B`. -/
def SketchAndSolveOptimal (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (n l r d p : ℕ), l ≤ n → r + alpha 𝕜 < l → r ≤ d → 0 < p →
  ∀ (Θ : Type u) [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜), Measurable Ω → (∀ᵐ θ ∂P, (Ω θ).rank = l) →
  ∀ ALG : Θ → Matrix (Fin l) (Fin d) 𝕜 → Matrix (Fin l) (Fin p) 𝕜 → Matrix (Fin d) (Fin p) 𝕜,
    Measurable (fun x : Θ × Matrix (Fin l) (Fin d) 𝕜 × Matrix (Fin l) (Fin p) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) →
  ENNReal.ofReal (1 + ((n - l : ℝ) / (n - r)) * (r / (l - r - alpha 𝕜))) ≤
    ⨆ (A : Matrix (Fin n) (Fin d) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜)
      (_ : A.rank = r) (_ : ∀ X : Matrix (Fin d) (Fin p) 𝕜, A * X ≠ B),
      (∫⁻ θ, ENNReal.ofReal
        (frobSq (B - A * ALG θ ((Ω θ)ᴴ * A) ((Ω θ)ᴴ * B))) ∂P) / ENNReal.ofReal (lsq A B)

/-- Conjecture 7.1(b). `A` is `d × n`, as in the source. -/
def RandomizedSVDOptimal (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (n l r q d : ℕ), q + alpha 𝕜 < l → l ≤ r → r ≤ n → r ≤ d →
  ∀ (Θ : Type u) [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜), Measurable Ω → (∀ᵐ θ ∂P, (Ω θ).rank = l) →
  ∀ ALG : Θ → Matrix (Fin d) (Fin l) 𝕜 → Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin d) (Fin n) 𝕜,
    Measurable (fun x : Θ × Matrix (Fin d) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) →
  ENNReal.ofReal (((r - l : ℝ) / (r - q)) * (1 + q / (l - q - alpha 𝕜))) ≤
    ⨆ (A : Matrix (Fin d) (Fin n) 𝕜) (_ : A.rank = r),
      (∫⁻ θ, ENNReal.ofReal
        (frobSq (A - ALG θ (A * Ω θ) (Aᴴ * A * Ω θ))) ∂P) / ENNReal.ofReal (tailSq q A)

/-- Conjecture 7.1(c), which is false. -/
def NystromOptimal (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (n l r q : ℕ), q + alpha 𝕜 < l → l ≤ r → r ≤ n →
  ∀ (Θ : Type u) [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜), Measurable Ω → (∀ᵐ θ ∂P, (Ω θ).rank = l) →
  ∀ ALG : Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin n) 𝕜,
    Measurable (fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 => ALG x.1 x.2) →
  ENNReal.ofReal (((r - l : ℝ) / (r - q)) * (1 + q / (l - q - alpha 𝕜))) ≤
    ⨆ (H : Matrix (Fin n) (Fin n) 𝕜) (_ : H.PosSemidef) (_ : H.rank = r),
      (∫⁻ θ, ENNReal.ofReal (nuclearNorm (H - ALG (Ω θ) (H * Ω θ))) ∂P) /
        ENNReal.ofReal (tailNuc q H)

theorem alpha_real : alpha ℝ = 1 := by simp [alpha]
theorem alpha_complex : alpha ℂ = 0 := by simp [alpha]

/-! Sanity checks. -/

example : frobSq (!![3, 4] : Matrix (Fin 1) (Fin 2) ℝ) = 25 := by
  norm_num [frobSq, Fin.sum_univ_two]

section
variable {𝕜 : Type} [RCLike 𝕜]

theorem frobSq_nonneg {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n 𝕜) :
    0 ≤ frobSq M := by unfold frobSq; positivity

theorem lsq_le {n d p : ℕ} (A : Matrix (Fin n) (Fin d) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜)
    (X : Matrix (Fin d) (Fin p) 𝕜) :
    lsq A B ≤ frobSq (B - A * X) :=
  ciInf_le ⟨0, by rintro _ ⟨X, rfl⟩; exact frobSq_nonneg _⟩ X

theorem tailSq_le {m n q : ℕ} (A B : Matrix (Fin m) (Fin n) 𝕜) (h : B.rank ≤ q) :
    tailSq q A ≤ frobSq (A - B) :=
  ciInf_le (f := fun B : {B : Matrix (Fin m) (Fin n) 𝕜 // B.rank ≤ q} => frobSq (A - B.1))
    ⟨0, by rintro _ ⟨X, rfl⟩; exact frobSq_nonneg _⟩ ⟨B, h⟩

/-- An approximable matrix has zero tail. -/
example {m n q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (h : A.rank ≤ q) : tailSq q A = 0 :=
  le_antisymm ((tailSq_le A A h).trans (by simp [frobSq]))
    (Real.iInf_nonneg fun _ => frobSq_nonneg _)
end

end SKETCH
