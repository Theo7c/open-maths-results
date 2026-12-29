import Mathlib

/-! Tilted CHSH: the operator inequality behind Conjecture 1 of Coopmans, Kaniewski and Schaffner, arXiv:1902.00870.
Operators act on two qubits; `A ⊗ₖ B` is the Kronecker product, Alice first. -/

open Matrix Real
open scoped Kronecker ComplexOrder

noncomputable section
namespace TCHSH

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev M4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def X : M2 := !![0, 1; 1, 0]
def Y : M2 := !![0, -Complex.I; Complex.I, 0]
def Z : M2 := !![1, 0; 0, -1]

/-- the two observables at angle `x`: `cos x X + sin x Z` and `cos x X - sin x Z` -/
def obs0 (x : ℝ) : M2 := (cos x : ℂ) • X + (sin x : ℂ) • Z
def obs1 (x : ℝ) : M2 := (cos x : ℂ) • X - (sin x : ℂ) • Z

/-- the tilted CHSH operator `W_α(a,b)` -/
def W (α a b : ℝ) : M4 :=
  (α : ℂ) • (obs0 a ⊗ₖ (1 : M2)) + obs0 a ⊗ₖ (obs0 b + obs1 b) + obs1 a ⊗ₖ (obs0 b - obs1 b)

/-- largest quantum value `√(8+2α²)` -/
def q (α : ℝ) : ℝ := √(8 + 2 * α ^ 2)
/-- Bob's ideal angle -/
def bStar (α : ℝ) : ℝ := arcsin √((4 - α ^ 2) / 8)

/-- the target state `Φ_α`, as a density matrix -/
def Φ (α : ℝ) : M4 :=
  (1 / 4 : ℂ) • (1
    + (√(2 * α ^ 2 / (4 + α ^ 2)) : ℂ) • ((1 / √2 : ℂ) • ((X + Z) ⊗ₖ (1 : M2)) + (1 : M2) ⊗ₖ X)
    + (1 / √2 : ℂ) • ((X + Z) ⊗ₖ X)
    + (√((4 - α ^ 2) / (4 + α ^ 2)) : ℂ) • (Y ⊗ₖ Y + (1 / √2 : ℂ) • ((X - Z) ⊗ₖ Z)))

/-- strength of the dephasing channel -/
def g (x : ℝ) : ℝ := (1 + √2) * (sin x + cos x - 1)
/-- dephasing axis -/
def Γ (x : ℝ) : M2 := if x ≤ π / 4 then X else Z
/-- Bob's effective angle -/
def h (α x : ℝ) : ℝ :=
  if x ≤ bStar α then π / 4 * (x / bStar α) else π / 2 - π / 4 * ((π - 2 * x) / (π - 2 * bStar α))

/-- the channels on Alice's and on Bob's qubit -/
def ΛA (x : ℝ) (ρ : M4) : M4 :=
  ((1 + g x) / 2 : ℂ) • ρ + ((1 - g x) / 2 : ℂ) • ((Γ x ⊗ₖ (1 : M2)) * ρ * (Γ x ⊗ₖ (1 : M2)))
def ΛB (x : ℝ) (ρ : M4) : M4 :=
  ((1 + g x) / 2 : ℂ) • ρ + ((1 - g x) / 2 : ℂ) • (((1 : M2) ⊗ₖ Γ x) * ρ * ((1 : M2) ⊗ₖ Γ x))

def K (α a b : ℝ) : M4 := ΛA a (ΛB (h α b) (Φ α))

def s (α : ℝ) : ℝ :=
  (q α + 2 + α) * (3 * q α - √(4 - α ^ 2) - α * √2) / (4 * (2 - α) ^ 2 * q α)
def μ (α : ℝ) : ℝ := 1 - s α * q α

/-- **The target.** `K_α(a,b) ≥ s_α W_α(a,b) + μ_α` for all `α ∈ [0,2)` and all angles. -/
def OperatorInequality : Prop :=
  ∀ α a b : ℝ, 0 ≤ α → α < 2 → a ∈ Set.Icc 0 (π / 2) → b ∈ Set.Icc 0 (π / 2) →
    (K α a b - (s α : ℂ) • W α a b - (μ α : ℂ) • (1 : M4)).PosSemidef

end TCHSH
