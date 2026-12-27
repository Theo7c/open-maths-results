import Mathlib

/-!
# AIM 397: definitions (boundary draft, private)

NOT CERTIFIED.  Definitions only: no theorem, `sorry`, declared axiom or explicit use of choice.
Source: `../aim397-spec/SPEC.md`, draft 2, Sections 2 and 3.  Section numbers refer to it.
-/

open MeasureTheory Set

namespace AIM397

/-- Section 2.1.  A potential: a real function, a.e. measurable for Lebesgue measure on `(0,1)`
and essentially bounded there.  Values outside `(0,1)` are irrelevant. -/
def IsPotential (q : ℝ → ℝ) : Prop :=
  AEMeasurable q (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), |q t| ≤ M

/-- Section 2.4.  A potential in the strict sense: Borel measurable on `(0,1)` and bounded at
every point of `(0,1)`. -/
def IsStrictPotential (q : ℝ → ℝ) : Prop :=
  Measurable (fun t : Ioo (0 : ℝ) 1 => q t) ∧ ∃ M : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, |q t| ≤ M

/-- Section 2.4.  Equality of potentials: a.e. for Lebesgue measure restricted to `(0,1)`. -/
def PotentialEq (q₁ q₂ : ℝ → ℝ) : Prop :=
  q₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] q₂

/-- Section 2.1.  The integrand `(x - t)^(α - 1) (q(t) - lam) u(t)` of equation (V).
It is only ever used for `0 < t < x ≤ 1`, where `x - t > 0`. -/
noncomputable def volterraIntegrand (α : ℝ) (q : ℝ → ℝ) (lam : ℂ) (u : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (((x - t) ^ (α - 1) : ℝ) : ℂ) * ((q t : ℂ) - lam) * u t

/-- Section 2.1.  `u` is a solution of (V): it is continuous on `[0,1]` and, for every
`x ∈ [0,1]`,
`u(x) = x + (1/Γ(α)) ∫_{0 < t < x} (x - t)^(α - 1) (q(t) - lam) u(t) dt`. -/
def IsSolution (α : ℝ) (q : ℝ → ℝ) (lam : ℂ) (u : ℝ → ℂ) : Prop :=
  ContinuousOn u (Icc (0 : ℝ) 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      u x = (x : ℂ) +
        ((1 / Real.Gamma α : ℝ) : ℂ) * ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam u x t

/-- Section 2.2.  `D` is the characteristic function of `(α, q)`: for every complex `lam`, some
solution `u` of (V) has `u(1) = D(lam)`.  This is a relation; nothing is chosen. -/
def IsCharFun (α : ℝ) (q : ℝ → ℝ) (D : ℂ → ℂ) : Prop :=
  ∀ lam : ℂ, ∃ u : ℝ → ℂ, IsSolution α q lam u ∧ u 1 = D lam

/-- Section 2.3.  The zero multiset of `D`, encoded as its order of vanishing at every complex
point, with values in `{0, 1, 2, …, ∞}`.  Mathlib gives the value `0` at a point where `D` is not
analytic; Theorem B in `Challenge` excludes that case for characteristic functions. -/
noncomputable def ord (D : ℂ → ℂ) (lam : ℂ) : ℕ∞ :=
  analyticOrderAt D lam

/-- Section 3.  The target P397: for every `α ∈ (1,2)`, equality of all orders of vanishing on `ℂ`
forces equality of the potentials a.e. on `(0,1)`. -/
def Target397 : Prop :=
  ∀ α : ℝ, 1 < α → α < 2 →
    ∀ q₁ q₂ : ℝ → ℝ, IsPotential q₁ → IsPotential q₂ →
      ∀ D₁ D₂ : ℂ → ℂ, IsCharFun α q₁ D₁ → IsCharFun α q₂ D₂ →
        (∀ lam : ℂ, ord D₁ lam = ord D₂ lam) → PotentialEq q₁ q₂

/-- Section 3.  The exact negation of `Target397`, written out. -/
def NegTarget397 : Prop :=
  ∃ α : ℝ, 1 < α ∧ α < 2 ∧
    ∃ q₁ q₂ : ℝ → ℝ, IsPotential q₁ ∧ IsPotential q₂ ∧
      ∃ D₁ D₂ : ℂ → ℂ, IsCharFun α q₁ D₁ ∧ IsCharFun α q₂ D₂ ∧
        (∀ lam : ℂ, ord D₁ lam = ord D₂ lam) ∧ ¬ PotentialEq q₁ q₂

end AIM397
