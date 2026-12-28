import Mathlib
open MeasureTheory Set
open scoped Real ENNReal

/-! Constant Neumann data: definitions and target statements. The plane is `ℂ`. All test functions
are `C¹` on the plane; on a bounded Lipschitz domain their restrictions are dense in `H¹`. -/
namespace Neumann

noncomputable def area (Ω : Set ℂ) : ℝ := (volume Ω).toReal
noncomputable def perimeter (Ω : Set ℂ) : ℝ := (μH[1] (frontier Ω)).toReal
/-- `∫_Ω ∇u·∇v`. -/
noncomputable def dir (Ω : Set ℂ) (u v : ℂ → ℝ) : ℝ := ∫ z in Ω, inner ℝ (gradient u z) (gradient v z)
/-- `∫_Ω u v`. -/
noncomputable def mass (Ω : Set ℂ) (u v : ℂ → ℝ) : ℝ := ∫ z in Ω, u z * v z
/-- `∫_{∂Ω} u`, by arclength. -/
noncomputable def bdry (Ω : Set ℂ) (u : ℂ → ℝ) : ℝ := ∫ z in frontier Ω, u z ∂μH[1]

/-- First nonzero Neumann eigenvalue. -/
noncomputable def muTwo (Ω : Set ℂ) : ℝ :=
  sInf {q | ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ ∫ z in Ω, u z = 0 ∧ 0 < mass Ω u u ∧
    q = dir Ω u u / mass Ω u u}
/-- `m`: lowest nonzero eigenvalue among functions even under `σ`. -/
noncomputable def muEven (Ω : Set ℂ) (σ : ℂ → ℂ) : ℝ :=
  sInf {q | ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ z, u (σ z) = u z) ∧ ∫ z in Ω, u z = 0 ∧
    0 < mass Ω u u ∧ q = dir Ω u u / mass Ω u u}
/-- `κ₁`: the constraint is a zero boundary integral. -/
noncomputable def kappaOne (Ω : Set ℂ) : ℝ :=
  sInf {q | ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ bdry Ω u = 0 ∧ 0 < mass Ω u u ∧
    q = dir Ω u u / mass Ω u u}
/-- `g(c) = inf_{z even, ∫z=0} [∫|∇z|² - c∫z² + 2∫_{∂Ω} z]`, an extended real. -/
noncomputable def g (Ω : Set ℂ) (σ : ℂ → ℂ) (c : ℝ) : EReal :=
  ⨅ z ∈ {z : ℂ → ℝ | ContDiff ℝ 1 z ∧ (∀ x, z (σ x) = z x) ∧ ∫ x in Ω, z x = 0},
    ((dir Ω z z - c * mass Ω z z + 2 * bdry Ω z : ℝ) : EReal)
/-- `F(c) = P²/A + c g(c)`, formula (1) of the paper. -/
noncomputable def F (Ω : Set ℂ) (σ : ℂ → ℂ) (c : ℝ) : EReal :=
  ((perimeter Ω ^ 2 / area Ω : ℝ) : EReal) + (c : EReal) * g Ω σ c

/-- `u` solves `-Δu = cu` in `Ω`, `∂_ν u = -1` on `∂Ω`, weakly. -/
def IsSolution (Ω : Set ℂ) (c : ℝ) (u : ℂ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ∀ p : ℂ → ℝ, ContDiff ℝ 1 p → dir Ω u p - c * mass Ω u p = -bdry Ω p
/-- `u` is a Neumann eigenfunction for `c`, weakly. -/
def IsMode (Ω : Set ℂ) (c : ℝ) (u : ℂ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ 0 < mass Ω u u ∧ ∀ p : ℂ → ℝ, ContDiff ℝ 1 p → dir Ω u p = c * mass Ω u p

/-- Bounded nonempty open set with boundary of positive finite length (`toReal ∞ = 0`),
invariant under the linear isometric involution `σ` (for instance a reflection in a line). -/
structure Symm (Ω : Set ℂ) (σ : ℂ ≃ₗᵢ[ℝ] ℂ) : Prop where
  isOpen : IsOpen Ω
  bdd : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty
  perim : 0 < perimeter Ω
  invol : ∀ z, σ (σ z) = z
  inv : ∀ z, σ z ∈ Ω ↔ z ∈ Ω

/-- Lemma 1, formula (1). -/
def Lemma1 : Prop := ∀ Ω σ, Symm Ω σ → ∀ c u, 0 < c → c < muEven Ω σ → IsSolution Ω c u →
  ((c * bdry Ω u : ℝ) : EReal) = F Ω σ c
/-- Lemma 2. -/
def Lemma2 : Prop := ∀ Ω σ, Symm Ω σ → muTwo Ω < muEven Ω σ →
  (kappaOne Ω = muTwo Ω ↔ 0 ≤ F Ω σ (muTwo Ω))
/-- Lemma 3, for an even `L²`-normalised eigenfunction `φ`. -/
def Lemma3 : Prop := ∀ Ω σ, Symm Ω σ → ∀ c φ, 0 < c → c < muEven Ω σ →
  IsMode Ω (muEven Ω σ) φ → (∀ z, φ (σ z) = φ z) → mass Ω φ φ = 1 →
  F Ω σ c ≤ ((perimeter Ω ^ 2 / area Ω - c * bdry Ω φ ^ 2 / (muEven Ω σ - c) : ℝ) : EReal)

/-- The `2 × 1` rectangle `(-1,1) × (-1/2,1/2)`. -/
def R : Set ℂ := Ioo (-1) 1 ×ℂ Ioo (-(1/2)) (1/2)
/-- Reflection in the vertical axis, `x ↦ -x`. -/
noncomputable def flipX : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)

/-- The rectangle: `κ₁ = μ₂ = π²/4`, `F(μ₂) = 8 + 2π`, there is a mode, and all are even in `y`. -/
def Rectangle : Prop := muTwo R = π^2/4 ∧ kappaOne R = π^2/4 ∧
  F R flipX (muTwo R) = ((8 + 2*π : ℝ) : EReal) ∧
  IsMode R (muTwo R) (fun z => Real.sin (π/2 * z.re)) ∧
  ∀ u, IsMode R (muTwo R) u → ∀ z ∈ R, u (starRingEnd ℂ z) = u z

/-- Conjecture 2 of the source read literally, for convex domains with mirror line `y = 0`. -/
def Conjecture2 : Prop := ∀ Ω : Set ℂ, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → Ω.Nonempty →
  (∀ z, starRingEnd ℂ z ∈ Ω ↔ z ∈ Ω) → (∃ u, IsMode Ω (muTwo Ω) u) →
  (∀ u, IsMode Ω (muTwo Ω) u → ∀ z ∈ Ω, u (starRingEnd ℂ z) = u z) → kappaOne Ω < muTwo Ω

end Neumann
