import AIM397.Foundations
import NonrealZero.Main

/-!
# AIM 397, Sections 1 and 3: definitions

Source: `research/batch3/work/aim397-existence-proof-20261227.md`, conventions, 1.1, 1.2, 1.3.
`alpha`, `G`, `c`, `d`, `b` and `N_B` are those of `NonrealZero.Defs`.  Definitions only.
-/

open MeasureTheory Set

namespace AIM397.Kernels

open AIM397.NonrealZero

/-- `β = α - 1 = 4/5` (paper, conventions). -/
noncomputable def beta : ℝ := alpha - 1

/-- `E_{a,b}(z) = ∑_{k ≥ 0} z^k / Γ(ak + b)` (paper, conventions). -/
noncomputable def ML (a b : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / ((Real.Gamma (a * k + b) : ℝ) : ℂ)

/-- `e(x) = x^{α-1} E_{α,α}(-λ x^α)` (paper, 1.1). -/
noncomputable def eK (α : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  ((x ^ (α - 1) : ℝ) : ℂ) * ML α α (-lam * ((x ^ α : ℝ) : ℂ))

/-- `w(x) = x E_{α,2}(-λ x^α)` (paper, 1.1). -/
noncomputable def wK (α : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * ML α 2 (-lam * ((x ^ α : ℝ) : ℂ))

/-- `a(r) = r^α / d(r)` (paper, 1.2). -/
noncomputable def a (r : ℝ) : ℝ := r ^ alpha / d r

/-- `A(x) = c ∫_0^∞ e^{-xr} a(r) dr` (paper, 1.2). -/
noncomputable def A (x : ℝ) : ℝ := c * ∫ r in Ioi (0 : ℝ), Real.exp (-(x * r)) * a r

/-- `B(x) = c ∫_0^∞ e^{-xr} b(r) dr` (paper, 1.2). -/
noncomputable def B (x : ℝ) : ℝ := c * ∫ r in Ioi (0 : ℝ), Real.exp (-(x * r)) * b r

/-- `N_A(s) = ∫_0^∞ a(r) (1+r)^{-s} dr` (paper, 1.3). -/
noncomputable def N_A (s : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (a r : ℂ) * (1 + (r : ℂ)) ^ (-s)

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(T_A f)(v) = ∫_0^∞ f(v/(1+r)) a(r) dr/(1+r)` (paper, 1.3). -/
noncomputable def T_A (f : ℝ → E) (v : ℝ) : E :=
  ∫ r in Ioi (0 : ℝ), (a r / (1 + r)) • f (v / (1 + r))

/-- `(T_B f)(v) = ∫_0^∞ f(v/(1+r)) b(r) dr/(1+r)` (paper, 1.3). -/
noncomputable def T_B (f : ℝ → E) (v : ℝ) : E :=
  ∫ r in Ioi (0 : ℝ), (b r / (1 + r)) • f (v / (1 + r))

end Dilation

/-- `H_0(y) = e^y r^{-1/5} / d(r)`, `r = e^y - 1` (paper, (1.4)). -/
noncomputable def H0 (y : ℝ) : ℝ :=
  Real.exp y * (Real.exp y - 1) ^ (-(1 / 5) : ℝ) / d (Real.exp y - 1)

/-- `H_1(y) = e^y r^{9/5} / d(r)`, `r = e^y - 1` (paper, (1.4)). -/
noncomputable def H1 (y : ℝ) : ℝ :=
  Real.exp y * (Real.exp y - 1) ^ (9 / 5 : ℝ) / d (Real.exp y - 1)

/-- `K = N_A / N_B` (paper, Corollary 3.2). -/
noncomputable def K (P : ℂ) : ℂ := N_A P / N_B P

end AIM397.Kernels
