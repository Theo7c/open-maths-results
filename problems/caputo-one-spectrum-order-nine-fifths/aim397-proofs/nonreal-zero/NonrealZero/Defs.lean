import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# AIM 397, Section 2: definitions for the nonreal zero of `N_B` at `α = 9/5`

Source: `research/batch3/work/aim397-existence-proof-20261227.md`, conventions and Sections 1.2, 1.3,
2.1.  Definitions only.  The correspondence with the paper is tabulated in `README.md`.
-/

open MeasureTheory Set

namespace AIM397.NonrealZero

/-- The order `α = 9/5` (paper, conventions). -/
noncomputable def alpha : ℝ := 9 / 5

/-- `G = 2 cos(π/5)` (paper, conventions). -/
noncomputable def G : ℝ := 2 * Real.cos (Real.pi / 5)

/-- `c = sin(π/5)/π` (paper, conventions). -/
noncomputable def c : ℝ := Real.sin (Real.pi / 5) / Real.pi

/-- `d(r) = r^{2α} - G r^α + 1` (paper, 1.2), for real `r ≥ 0`. -/
noncomputable def d (r : ℝ) : ℝ := r ^ (2 * alpha) - G * r ^ alpha + 1

/-- `b(r) = r^{α-2}/d(r)` (paper, 1.2). -/
noncomputable def b (r : ℝ) : ℝ := r ^ (alpha - 2) / d r

/-- `N_B(s) = ∫_0^∞ b(r) (1+r)^{-s} dr` (paper, 1.3). -/
noncomputable def N_B (s : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (b r : ℂ) * (1 + (r : ℂ)) ^ (-s)

/-- `P_0 = 19/10 + (73/10) i` (paper, Proposition 2.1). -/
noncomputable def P0 : ℂ := 19 / 10 + 73 / 10 * Complex.I

/-- `ℓ = log(2 cos(π/18))` (paper, 2.1). -/
noncomputable def ell : ℝ := Real.log (2 * Real.cos (Real.pi / 18))

/-- `y_1 = ℓ - iπ/18` (paper, 2.1). -/
noncomputable def y1 : ℂ := (ell : ℂ) - ((Real.pi / 18 : ℝ) : ℂ) * Complex.I

/-- `M(P) = Γ(4/5) (P - 9/10)^{-4/5}` (paper, 2.1). -/
noncomputable def M (P : ℂ) : ℂ := (Real.Gamma (4 / 5) : ℂ) * (P - 9 / 10) ^ (-(4 / 5) : ℂ)

/-- `R(P) = (1/(αc)) e^{iπ/9} e^{-y_1 P}` (paper, 2.1). -/
noncomputable def R (P : ℂ) : ℂ :=
  ((1 / (alpha * c) : ℝ) : ℂ) * Complex.exp (((Real.pi / 9 : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-(y1 * P))

end AIM397.NonrealZero
