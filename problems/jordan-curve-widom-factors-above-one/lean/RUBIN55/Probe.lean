import Mathlib

/-! Feasibility probe only. Not the statement of Problem 5.5. See PROBE.md. -/

open Set Filter Topology Bornology

namespace RUBIN55

/-- Area inequality for one polynomial (what would replace the full Grunsky inequality).
If `ψ` is holomorphic and injective on `|w| > 1` with `ψ(w) - w → 0` at infinity, and `F` is a
polynomial, then for `r > 1` the area integral of `G = F ∘ ψ` along `|w| = r`,
`∫ Re (conj G(w) · w G'(w)) dθ` with `w = r e^{iθ}`, is nonnegative. -/
def AreaIneq : Prop :=
  ∀ (ψ : ℂ → ℂ) (F : Polynomial ℂ) (r : ℝ), 1 < r →
    DifferentiableOn ℂ ψ {w | 1 < ‖w‖} → InjOn ψ {w | 1 < ‖w‖} →
    Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0) →
    0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
      ((starRingEnd ℂ) (F.eval (ψ (circleMap 0 r θ))) *
        (circleMap 0 r θ * deriv (fun w => F.eval (ψ w)) (circleMap 0 r θ))).re

/-- Sanity check: for `ψ = id`, `F = X` the integrand is `r²`. -/
example (r θ : ℝ) : ((starRingEnd ℂ) ((Polynomial.X : Polynomial ℂ).eval (circleMap 0 r θ)) *
    (circleMap 0 r θ * deriv (fun w => (Polynomial.X : Polynomial ℂ).eval w) (circleMap 0 r θ))).re
      = r ^ 2 := by
  simp only [Polynomial.eval_X, deriv_id'', mul_one]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [← Complex.ofReal_pow]

end RUBIN55
