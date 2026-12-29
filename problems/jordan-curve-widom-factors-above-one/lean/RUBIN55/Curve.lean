import Mathlib

/-! Third probe step: the curve family. Statement only. Not Problem 5.5. See PROBE.md. -/

open Set Metric

namespace RUBIN55

/-- For all small `c` there is `ψ_c` on `|w| ≥ 1`, close to the identity, with
`ψ_c(w²) = ψ_c(w)² + c`; it is continuous and injective on `|w| ≥ 1` (circle included),
holomorphic in `w` on `|w| > 1`, and holomorphic in `c` for each fixed `w`. -/
def CurveFamily : Prop :=
  ∃ (ρ K : ℝ) (ψ : ℂ → ℂ → ℂ), 0 < ρ ∧ 0 < K ∧ K * ρ < 1 / 2 ∧
    (∀ c ∈ ball (0 : ℂ) ρ,
      (∀ w : ℂ, 1 ≤ ‖w‖ → ψ c (w ^ 2) = ψ c w ^ 2 + c) ∧
      (∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ c w - w‖ ≤ K * ‖c‖ / ‖w‖) ∧
      ContinuousOn (ψ c) {w | 1 ≤ ‖w‖} ∧
      DifferentiableOn ℂ (ψ c) {w | 1 < ‖w‖} ∧
      InjOn (ψ c) {w | 1 ≤ ‖w‖}) ∧
    (∀ w : ℂ, 1 ≤ ‖w‖ → DifferentiableOn ℂ (fun c => ψ c w) (ball 0 ρ))

/-- Sanity check: at `c = 0` the identity satisfies the functional equation and the bound. -/
example (w : ℂ) : (id (w ^ 2) : ℂ) = id w ^ 2 + 0 ∧ ‖id w - w‖ ≤ 1 * ‖(0 : ℂ)‖ / ‖w‖ := by
  simp

end RUBIN55
