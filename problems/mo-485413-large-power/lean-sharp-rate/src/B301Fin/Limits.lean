/- Closing half of F4, part 2. Elementary limits of real sequences, no probability, no hypotheses beyond
those written in each statement. -/
import Mathlib

open Filter Topology

namespace B301Fin

/-- `d → ∞` first, then `ε → 0`. The constant `C` does not depend on `ε`. -/
lemma tendsto_of_eps {u k : ℕ → ℝ} {a C : ℝ} (hC : 0 ≤ C) (hk : Tendsto k atTop (𝓝 a))
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ᶠ d : ℕ in atTop, |u d - k d| ≤ C * ε) :
    Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have hC1 : 0 < 2 * (C + 1) := by linarith
  have hq : 0 < e / (2 * (C + 1)) := div_pos he hC1
  have hε : 0 < min (1 / 8) (e / (2 * (C + 1))) := lt_min (by norm_num) hq
  have hε' : min (1 / 8) (e / (2 * (C + 1))) < 1 / 4 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hle : C * min (1 / 8) (e / (2 * (C + 1))) ≤ e / 2 := by
    have h1 : min (1 / 8) (e / (2 * (C + 1))) * (2 * (C + 1)) ≤ e :=
      (le_div_iff₀ hC1).1 (min_le_right _ _)
    linarith
  filter_upwards [h _ hε hε', Metric.tendsto_nhds.1 hk (e / 2) (half_pos he)] with d h1 h2
  rw [Real.dist_eq] at h2 ⊢
  calc |u d - a| ≤ |u d - k d| + |k d - a| := abs_sub_le _ _ _
    _ < e := by linarith

/-- Two sequences squeezed around `k` up to `C ε` have the limit of `k`. -/
lemma tendsto_pair {p q k : ℕ → ℝ} {a : ℝ} (hk : Tendsto k atTop (𝓝 a))
    (hpq : ∀ᶠ d : ℕ in atTop, p d ≤ q d)
    (hp : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ᶠ d : ℕ in atTop, k d - C * ε ≤ p d)
    (hq : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ᶠ d : ℕ in atTop, q d ≤ k d + C * ε) :
    Tendsto p atTop (𝓝 a) ∧ Tendsto q atTop (𝓝 a) := by
  obtain ⟨C₁, hC₁, h1⟩ := hp
  obtain ⟨C₂, hC₂, h2⟩ := hq
  have hC : 0 ≤ C₁ + C₂ := add_nonneg hC₁ hC₂
  constructor
  · refine tendsto_of_eps hC hk fun ε hε hε' => ?_
    filter_upwards [h1 ε hε hε', h2 ε hε hε', hpq] with d a1 a2 a3
    have b1 := mul_nonneg hC₁ hε.le
    have b2 := mul_nonneg hC₂ hε.le
    rw [abs_le, add_mul]
    constructor <;> linarith
  · refine tendsto_of_eps hC hk fun ε hε hε' => ?_
    filter_upwards [h1 ε hε hε', h2 ε hε hε', hpq] with d a1 a2 a3
    have b1 := mul_nonneg hC₁ hε.le
    have b2 := mul_nonneg hC₂ hε.le
    rw [abs_le, add_mul]
    constructor <;> linarith

/-- If `p` and `k` have the same limit, then `|p - k| ≤ ε` for all large `d`. -/
lemma eps_of_tendsto {p k : ℕ → ℝ} {a : ℝ} (hp : Tendsto p atTop (𝓝 a))
    (hk : Tendsto k atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, |p d - k d| ≤ ε := by
  have h := hp.sub hk
  rw [sub_self] at h
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with d hd
  rw [Real.dist_eq, sub_zero] at hd
  exact hd.le

/-- A sequence that is positive for `d ≥ 3` and for which `d · u d` has a positive limit lies between
`c/d` and `C/d` for all `d ≥ 3`. -/
theorem two_sided_of_limit {u : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (hpos : ∀ d : ℕ, 3 ≤ d → 0 < u d)
    (h : Tendsto (fun d : ℕ => (d : ℝ) * u d) atTop (𝓝 L)) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ d : ℕ, 3 ≤ d → c / d ≤ u d ∧ u d ≤ C / d := by
  obtain ⟨B, hB⟩ := h.bddAbove_range
  obtain ⟨K, hK⟩ := (h.inv₀ hL.ne').bddAbove_range
  have hd0 : ∀ d : ℕ, 3 ≤ d → (0 : ℝ) < d := fun d hd => by
    have h1 : 0 < d := by omega
    exact_mod_cast h1
  have hw : ∀ d : ℕ, 3 ≤ d → 0 < (d : ℝ) * u d := fun d hd => mul_pos (hd0 d hd) (hpos d hd)
  have hB' : ∀ d : ℕ, (d : ℝ) * u d ≤ B := fun d => hB (Set.mem_range_self d)
  have hK' : ∀ d : ℕ, ((d : ℝ) * u d)⁻¹ ≤ K := fun d => hK (Set.mem_range_self d)
  have hK0 : 0 < K := lt_of_lt_of_le (inv_pos.2 (hw 3 le_rfl)) (hK' 3)
  have hlow : ∀ d : ℕ, 3 ≤ d → K⁻¹ ≤ (d : ℝ) * u d := fun d hd =>
    inv_le_of_inv_le₀ (hw d hd) (hK' d)
  refine ⟨K⁻¹, B + 1, inv_pos.2 hK0, ?_, fun d hd => ⟨?_, ?_⟩⟩
  · exact ((hlow 3 le_rfl).trans (hB' 3)).trans_lt (lt_add_one B)
  · rw [div_le_iff₀ (hd0 d hd), mul_comm (u d)]
    exact hlow d hd
  · rw [le_div_iff₀ (hd0 d hd), mul_comm (u d)]
    linarith [hB' d]

end B301Fin

#print axioms B301Fin.tendsto_pair
#print axioms B301Fin.two_sided_of_limit
