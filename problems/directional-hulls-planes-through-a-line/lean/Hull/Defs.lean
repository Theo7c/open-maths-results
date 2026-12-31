/-
Copyright 2026 Theo7c. Released under the Apache License 2.0.
Written by an AI model (Claude, Anthropic).
-/
import Mathlib

/-!
# Three-plane directional hulls: definitions used in the statement
-/

namespace ThreePlanes

/-- `f` is convex along every line whose direction lies in `D`. -/
def DConvex (D : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x : Fin 3 → ℝ, ∀ v ∈ D, ConvexOn ℝ Set.univ (fun t : ℝ => f (x + t • v))

/-- The functional `D`-convex hull of a nonempty finite set `K`: the points `x` with
`f x ≤ max_K f` for every `D`-convex function `f`. -/
def hull (D : Set (Fin 3 → ℝ)) (K : Finset (Fin 3 → ℝ)) (hK : K.Nonempty) :
    Set (Fin 3 → ℝ) :=
  {x | ∀ f : (Fin 3 → ℝ) → ℝ, DConvex D f → f x ≤ K.sup' hK f}

/-- `S` is a finite union of sets, each given by finitely many polynomial equations `p = 0` and
strict inequalities `p > 0`, all polynomials having total degree at most `d`. -/
def SemialgebraicOfDegree (d : ℕ) (S : Set (Fin 3 → ℝ)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (p₀ p₁ : ι → Finset (MvPolynomial (Fin 3) ℝ)),
    (∀ i, ∀ p ∈ p₀ i, p.totalDegree ≤ d) ∧ (∀ i, ∀ p ∈ p₁ i, p.totalDegree ≤ d) ∧
    S = ⋃ i, {x | (∀ p ∈ p₀ i, MvPolynomial.eval x p = 0) ∧
      ∀ p ∈ p₁ i, 0 < MvPolynomial.eval x p}

end ThreePlanes
