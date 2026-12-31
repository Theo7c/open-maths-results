import SketchReal.NearQ
import SketchReal.NearZ

/-! The exact list of sizes for which Conjecture 7.1(c) holds. -/

namespace SketchReal

/-- The false cases: `ℓ < r`, and `q ≥ 1` or `2r > n`. -/
theorem nystrom_false (𝕜 : Type) [RCLike 𝕜] {n l r q : ℕ} (hq : q + alpha 𝕜 < l) (hlr : l < r)
    (hrn : r ≤ n) (h : 0 < q ∨ n < 2 * r) : ¬ NystromOptimalAt.{0} 𝕜 n l r q := by
  obtain ⟨m, rfl⟩ : ∃ m, r = q + m := ⟨r - q, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p, p + l = q + m := ⟨q + m - l, by omega⟩
  refine false_of_gain (p := p) (by omega) (by omega) hp hrn ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · exact near_z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact near_q hq0 (by omega) (by omega) (by omega) hp hrn

/-- In the source's range `q + α < ℓ ≤ r ≤ n`, Conjecture 7.1(c) holds for the sizes
`(n, ℓ, r, q)` exactly when `r = ℓ`, or `q = 0` and `2r ≤ n`. -/
theorem nystrom_iff (𝕜 : Type) [RCLike 𝕜] {n l r q : ℕ} (hq : q + alpha 𝕜 < l) (hlr : l ≤ r)
    (hrn : r ≤ n) : NystromOptimalAt.{0} 𝕜 n l r q ↔ (r = l ∨ (q = 0 ∧ 2 * r ≤ n)) := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    refine nystrom_false 𝕜 hq (lt_of_le_of_ne hlr (Ne.symm hcon.1)) hrn ?_ h
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exact Or.inr (hcon.2 h0)
    · exact Or.inl h0
  · rintro (rfl | ⟨rfl, h2⟩)
    · exact true_of_eq 𝕜 n _ q
    · exact true_of_zero 𝕜 (by omega) hlr h2

end SketchReal
