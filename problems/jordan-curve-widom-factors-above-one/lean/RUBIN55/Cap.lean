import RUBIN55.Final

/-! Fourth step: the curve has capacity one. Statement only. Not Problem 5.5. See PROBE.md. -/

open Set

namespace RUBIN55

/-- If `ψ` has the properties that `CurveFamily` gives for one `c`, then the image of the unit
circle under `ψ` has logarithmic capacity `1`. -/
def CapOne : Prop :=
  ∀ (c : ℂ) (K : ℝ) (ψ : ℂ → ℂ),
    (∀ w : ℂ, 1 ≤ ‖w‖ → ψ (w ^ 2) = ψ w ^ 2 + c) →
    (∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖) →
    ContinuousOn ψ {w | 1 ≤ ‖w‖} →
    DifferentiableOn ℂ ψ {w | 1 < ‖w‖} →
    InjOn ψ {w | 1 ≤ ‖w‖} →
    cap (ψ '' {w | ‖w‖ = 1}) = 1

/-- Sanity check: the hypotheses are met by `c = 0`, `ψ = id`. -/
example : (∀ w : ℂ, 1 ≤ ‖w‖ → id (w ^ 2) = id w ^ 2 + 0) ∧
    (∀ w : ℂ, 1 ≤ ‖w‖ → ‖id w - w‖ ≤ 0 / ‖w‖) ∧ ContinuousOn (id : ℂ → ℂ) {w | 1 ≤ ‖w‖} ∧
    DifferentiableOn ℂ (id : ℂ → ℂ) {w | 1 < ‖w‖} ∧ InjOn (id : ℂ → ℂ) {w | 1 ≤ ‖w‖} :=
  ⟨by simp, by simp, continuousOn_id, differentiableOn_id, injOn_id _⟩

end RUBIN55
