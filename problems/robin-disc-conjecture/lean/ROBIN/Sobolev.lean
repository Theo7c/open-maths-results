import ROBIN.Main
open MeasureTheory Set Metric Filter
open scoped Real ENNReal ContDiff Topology

/-! The first Robin eigenvalue over the Sobolev space `H¹(Ω)`, with weak derivatives and traces.

* `IsWeakDeriv Ω u g`: `g` is the weak derivative of `u` on `Ω` (test functions: smooth, with compact
  support inside `Ω`). The derivative at a point is a linear functional on the plane; its norm is the
  Euclidean length of the gradient.
* `MemH1 Ω u`: `u` and its weak derivative are square integrable on `Ω`.
* `IsTrace Ω u τ`: `τ` is the boundary trace of `u`, that is, the `L²(∂Ω)` limit of the boundary values of
  smooth functions converging to `u` in `H¹(Ω)`. Existence, uniqueness and independence of the
  sequence are proved in `Equal.lean`; none of this is assumed. -/
namespace RobinDisc

def IsWeakDeriv (Ω : Set ℂ) (u : ℂ → ℝ) (g : ℂ → ℂ →L[ℝ] ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ v : ℂ,
    ∫ z in Ω, u z * fderiv ℝ φ z v = -∫ z in Ω, g z v * φ z

def MemH1 (Ω : Set ℂ) (u : ℂ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
    ∃ g : ℂ → ℂ →L[ℝ] ℝ, MemLp g 2 (volume.restrict Ω) ∧ IsWeakDeriv Ω u g

open Classical in
/-- The weak derivative of an `H¹` function (unique up to null sets, see `weakDeriv_ae_eq`). -/
noncomputable def weakDeriv (Ω : Set ℂ) (u : ℂ → ℝ) : ℂ → ℂ →L[ℝ] ℝ :=
  if h : MemH1 Ω u then h.2.choose else 0

/-- `φ n → u` in `H¹(Ω)`, for differentiable `φ n`. -/
def TendstoH1 (Ω : Set ℂ) (φ : ℕ → ℂ → ℝ) (u : ℂ → ℝ) : Prop :=
  Tendsto (fun n => eLpNorm (φ n - u) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
  Tendsto (fun n => eLpNorm (fderiv ℝ (φ n) - weakDeriv Ω u) 2 (volume.restrict Ω)) atTop (𝓝 0)

def IsTrace (Ω : Set ℂ) (u τ : ℂ → ℝ) : Prop :=
  MemLp τ 2 (μH[1].restrict (frontier Ω)) ∧ ∃ φ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧
    TendstoH1 Ω φ u ∧
    Tendsto (fun n => eLpNorm (φ n - τ) 2 (μH[1].restrict (frontier Ω))) atTop (𝓝 0)

open Classical in
/-- The trace (unique up to null sets, see `IsTrace.ae_eq`; it exists, see `exists_trace`). -/
noncomputable def trace (Ω : Set ℂ) (u : ℂ → ℝ) : ℂ → ℝ :=
  if h : ∃ τ, IsTrace Ω u τ then h.choose else 0

/-- `∫_Ω |∇u|² + β ∫_∂Ω u²` for `u ∈ H¹(Ω)`. -/
noncomputable def energyH (Ω : Set ℂ) (β : ℝ) (u : ℂ → ℝ) : ℝ :=
  (∫ z in Ω, ‖weakDeriv Ω u z‖ ^ 2) + β * ∫ z in frontier Ω, trace Ω u z ^ 2 ∂μH[1]

/-- Nonzero elements of `H¹(Ω)`. -/
def AdmH (Ω : Set ℂ) (u : ℂ → ℝ) : Prop := MemH1 Ω u ∧ 0 < ∫ z in Ω, u z ^ 2

/-- First Robin eigenvalue: infimum of the Rayleigh quotient over nonzero `u ∈ H¹(Ω)`. -/
noncomputable def lambda1 (Ω : Set ℂ) (β : ℝ) : EReal :=
  ⨅ u : {u : ℂ → ℝ // AdmH Ω u}, ((energyH Ω β u / ∫ z in Ω, u.1 z ^ 2 : ℝ) : EReal)

/-- `F(Ω;α) = A · λ₁(Ω; α/L)`. -/
noncomputable def FH (Ω : Set ℂ) (α : ℝ) : EReal := (area Ω : EReal) * lambda1 Ω (α / perimeter Ω)

end RobinDisc
