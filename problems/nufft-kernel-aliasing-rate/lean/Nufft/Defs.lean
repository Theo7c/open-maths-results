import Mathlib
/-!
# Aliasing error of a non-uniform FFT kernel

Definitions for Conjecture 15 of A. H. Barnett, arXiv:2001.09405v2.
-/
open MeasureTheory
open scoped ENNReal

namespace Nufft

/-- The Fourier transform in the paper's convention: `ψ̂(ξ) = ∫ ψ(x) e^{iξx} dx`. -/
noncomputable def ft (ψ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, (ψ x : ℂ) * Complex.exp (Complex.I * ξ * x)

/-- The aliased sum `∑_{m ≠ 0} ψ̂(k+mn) e^{i(k+mn)x}`. -/
noncomputable def aliasSum (ψ : ℝ → ℝ) (n k x : ℝ) : ℂ :=
  ∑' m : {m : ℤ // m ≠ 0},
    ft ψ (k + (m : ℤ) * n) * Complex.exp (Complex.I * ((k + (m : ℤ) * n : ℝ) : ℂ) * x)

/-- The smallest wanted value, `min_{k ∈ A} |ψ̂(k)|`. -/
noncomputable def bandMin (A : Set ℝ) (ψ : ℝ → ℝ) : ℝ≥0∞ := ⨅ k ∈ A, ‖ft ψ k‖ₑ

/-- The error (18) of the paper, for frequencies `k` in the set `A`:
`max_{k ∈ A, x ∈ ℝ} |∑_{m ≠ 0} ψ̂(k+mn) e^{i(k+mn)x}| / min_{k ∈ A} |ψ̂(k)|`. -/
noncomputable def aliasErr (A : Set ℝ) (ψ : ℝ → ℝ) (n : ℝ) : ℝ≥0∞ :=
  (⨆ k ∈ A, ⨆ x : ℝ, ‖aliasSum ψ n k x‖ₑ) / bandMin A ψ

/-- All real frequencies with `|k| ≤ N/2`. -/
def realBand (N : ℝ) : Set ℝ := {k | |k| ≤ N / 2}

/-- The integer frequencies with `|k| ≤ N/2`. -/
def intBand (N : ℝ) : Set ℝ := {k | |k| ≤ N / 2 ∧ ∃ j : ℤ, k = j}

/-- The paper's class of kernels: `ψ ∈ L¹`, of bounded variation, supported in `[-L, L]`. -/
structure IsKernel (ψ : ℝ → ℝ) (L : ℝ) : Prop where
  integrable : Integrable ψ
  boundedVariation : BoundedVariationOn ψ Set.univ
  support : ∀ x, L < |x| → ψ x = 0

/-- For this kernel the error (18) is a genuine quotient: the aliased series converges
(absolutely) and the denominator is not zero. This rules out junk values such as `0 / 0`. -/
structure IsProper (A : Set ℝ) (ψ : ℝ → ℝ) (n : ℝ) : Prop where
  summable : ∀ k ∈ A, Summable fun m : {m : ℤ // m ≠ 0} => ‖ft ψ (k + (m : ℤ) * n)‖
  bandMin_pos : 0 < bandMin A ψ

/-- The exponential rates `c` that can be reached with `N` and `σ` fixed: for all large `w`
there is a kernel supported in `[-πw/n, πw/n]`, `n = σN`, with error at most `C e^{-cw}`. -/
def rates (A : Set ℝ) (N σ : ℝ) : Set ℝ :=
  {c | ∃ C w₀ : ℝ, ∀ w ≥ w₀, ∃ ψ : ℝ → ℝ, IsKernel ψ (Real.pi * w / (σ * N)) ∧
    IsProper A ψ (σ * N) ∧ aliasErr A ψ (σ * N) ≤ ENNReal.ofReal (C * Real.exp (-c * w))}

end Nufft
