import Mathlib

/-! Epperly–Webber, arXiv:2605.19096v2, Conjecture 7.1(c). The definitions are copied word for word
from the published packages `SKETCH` and `SKETCHC` (Theo7c, open-maths-results, Apache 2.0). -/

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

namespace SketchReal

universe u

/-- `α = 1` for `ℝ` and `α = 0` for `ℂ`. -/
noncomputable def alpha (𝕜 : Type) [RCLike 𝕜] : ℕ := 2 - Module.finrank ℝ 𝕜

/-- Nuclear norm: the sum of the square roots of the eigenvalues of `M* M`. -/
noncomputable def nuclearNorm {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- Nuclear-norm error of the best approximation of rank at most `q`. -/
noncomputable def tailNuc {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (q : ℕ)
    (H : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  ⨅ B : {B : Matrix (Fin n) (Fin n) 𝕜 // B.rank ≤ q}, nuclearNorm (H - B.1)

/-- Conjecture 7.1(c), all natural ranks, as in `SKETCH`. The field `𝕜` is `ℝ` or `ℂ`. -/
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

/-- Conjecture 7.1(c) for one choice of `n`, `ℓ`, `r`, `q`: every full-rank random embedding and every
measurable algorithm. -/
def NystromOptimalAt (𝕜 : Type) [RCLike 𝕜] (n l r q : ℕ) : Prop :=
  ∀ (Θ : Type u) [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜), Measurable Ω → (∀ᵐ θ ∂P, (Ω θ).rank = l) →
  ∀ ALG : Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin n) 𝕜,
    Measurable (fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 => ALG x.1 x.2) →
  ENNReal.ofReal (((r - l : ℝ) / (r - q)) * (1 + q / (l - q - alpha 𝕜))) ≤
    ⨆ (H : Matrix (Fin n) (Fin n) 𝕜) (_ : H.PosSemidef) (_ : H.rank = r),
      (∫⁻ θ, ENNReal.ofReal (nuclearNorm (H - ALG (Ω θ) (H * Ω θ))) ∂P) /
        ENNReal.ofReal (tailNuc q H)

/-- The conjecture is the statement for all allowed parameters. -/
theorem nystromOptimal_iff (𝕜 : Type) [RCLike 𝕜] : NystromOptimal.{u} 𝕜 ↔
    ∀ n l r q : ℕ, q + alpha 𝕜 < l → l ≤ r → r ≤ n → NystromOptimalAt.{u} 𝕜 n l r q := Iff.rfl

/-- Conjecture 7.1(c) read with positive integers only: `q ≥ 1`, hence `n, ℓ, r ≥ 1` too. -/
def NystromOptimalPos (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ n l r q : ℕ, 1 ≤ q → q + alpha 𝕜 < l → l ≤ r → r ≤ n → NystromOptimalAt.{u} 𝕜 n l r q

theorem alpha_real : alpha ℝ = 1 := by simp [alpha]
theorem alpha_complex : alpha ℂ = 0 := by simp [alpha]

end SketchReal
