import Mathlib

/-! Fifth step: one coefficient stays away from zero. Statement only. Not Problem 5.5.
See PROBE.md. -/

open Set Metric

namespace RUBIN55

/-- Take any family `ψ_c` with the properties in `CurveFamily`. Then one `c` and one `d > 0` work
for every `n ≥ 1`: there are `m ≥ n` and a polynomial `F` with
`F(ψ_c(w)) = w^m + ∑_{k ≥ 1} B_k w^{-k}` on `|w| > 1` (here `B k` stands for `B_{k+1}`, as in
`CoefIneq`) and `(n / m) |B_n| ≥ d`. -/
def CoefLower : Prop :=
  ∀ (ρ K : ℝ) (ψ : ℂ → ℂ → ℂ), 0 < ρ → 0 < K → K * ρ < 1 / 2 →
    (∀ c ∈ ball (0 : ℂ) ρ,
      (∀ w : ℂ, 1 ≤ ‖w‖ → ψ c (w ^ 2) = ψ c w ^ 2 + c) ∧
      (∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ c w - w‖ ≤ K * ‖c‖ / ‖w‖) ∧
      ContinuousOn (ψ c) {w | 1 ≤ ‖w‖} ∧
      DifferentiableOn ℂ (ψ c) {w | 1 < ‖w‖} ∧
      InjOn (ψ c) {w | 1 ≤ ‖w‖}) →
    (∀ w : ℂ, 1 ≤ ‖w‖ → DifferentiableOn ℂ (fun c => ψ c w) (ball 0 ρ)) →
    ∃ c ∈ ball (0 : ℂ) ρ, ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (m : ℕ) (F : Polynomial ℂ) (B : ℕ → ℂ), n ≤ m ∧
        (∀ w : ℂ, 1 < ‖w‖ →
          HasSum (fun k : ℕ => B k * w⁻¹ ^ (k + 1)) (F.eval (ψ c w) - w ^ m)) ∧
        d ≤ (n : ℝ) / m * ‖B (n - 1)‖

end RUBIN55
