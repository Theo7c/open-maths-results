import RUBIN55.AreaMain

/-! Second probe step: the area inequality as a bound on coefficients. Not Problem 5.5. See PROBE.md. -/

open Set Filter Topology Bornology

namespace RUBIN55

/-- Let `ψ` be holomorphic and injective on `|w| > 1` with `ψ(w) - w → 0` at infinity, and let `F`
be a polynomial with `F(ψ(w)) = w^m + ∑_{k ≥ 1} B_k w^{-k}` for `|w| > 1` (here `B k` stands for
`B_{k+1}`). Then every finite sum of `k |B_k|²` is at most `m`. -/
def CoefIneq : Prop :=
  ∀ (ψ : ℂ → ℂ) (F : Polynomial ℂ) (m : ℕ) (B : ℕ → ℂ),
    DifferentiableOn ℂ ψ {w | 1 < ‖w‖} → InjOn ψ {w | 1 < ‖w‖} →
    Tendsto (fun w => ψ w - w) (cobounded ℂ) (𝓝 0) →
    (∀ w : ℂ, 1 < ‖w‖ → HasSum (fun k : ℕ => B k * w⁻¹ ^ (k + 1)) (F.eval (ψ w) - w ^ m)) →
    ∀ N : ℕ, (∑ k ∈ Finset.range N, ((k : ℝ) + 1) * ‖B k‖ ^ 2) ≤ (m : ℝ)

/-- Sanity check: the hypotheses are met by `ψ = id`, `F = X`, `m = 1`, `B = 0`. -/
example (w : ℂ) : HasSum (fun k : ℕ => (0 : ℕ → ℂ) k * w⁻¹ ^ (k + 1))
    ((Polynomial.X : Polynomial ℂ).eval (id w) - w ^ 1) := by
  simp

end RUBIN55
