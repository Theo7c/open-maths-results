import ROBIN.Scale
import ROBIN.Equal
open MeasureTheory Set Metric Filter
open scoped Real ENNReal

/-! Final statements, for the first Robin eigenvalue over `H¹(Ω)`.
`FH Ω α = A · λ₁(Ω; α/L)`, `mH α` is its infimum over open convex bounded nonempty plane sets, `tri h` is the
open triangle with vertices `0`, `1 ± h i`, and `α* = 2π j'²` with `j'` the first positive zero of `J₁'`. -/
namespace RobinDisc

/-- `m(α)`: the infimum of `F(Ω;α)` over convex domains. -/
noncomputable def mH (α : ℝ) : EReal := ⨅ Ω : {Ω : Set ℂ // Dom Ω}, FH Ω α

/-- The conjecture at one value of `α`, in the scale-invariant form (arXiv:1905.07658, Conjecture D):
every disc minimises `A · λ₁(Ω; α/L)` among convex domains. -/
def ConjectureAt (α : ℝ) : Prop :=
  ∀ (c : ℂ) (R : ℝ), 0 < R → ∀ Ω, Dom Ω → FH (ball c R) α ≤ FH Ω α

/-- The conjecture at one value of `α`, for given area (arXiv:1811.05573v2, Section 1). -/
def ConjectureAreaAt (α : ℝ) : Prop :=
  ∀ (c : ℂ) (R : ℝ), 0 < R → ∀ Ω, Dom Ω → area Ω = area (ball c R) →
    lambda1 (ball c R) (α / perimeter (ball c R)) ≤ lambda1 Ω (α / perimeter Ω)

lemma mH_eq (α : ℝ) : mH α = m α := iInf_congr fun Ω => FH_eq_FE Ω.2 α

theorem FH_aff {Ω : Set ℂ} (hΩ : Dom Ω) (t : ℝ) (ht : 0 < t) (b : ℂ) (α : ℝ) :
    FH (aff t ht.ne' b '' Ω) α = FH Ω α := by
  rw [FH_eq_FE (dom_aff hΩ t ht.ne' b), FH_eq_FE hΩ, FE_aff]; exact ht

lemma dom_disc (c : ℂ) {R : ℝ} (hR : 0 < R) : Dom (ball c R) := by
  rw [ball_aff c hR]; exact dom_aff dom_ball R hR.ne' c

/-- All discs have the same value. -/
theorem FH_disc (c : ℂ) {R : ℝ} (hR : 0 < R) (α : ℝ) : FH (ball c R) α = FH (ball 0 1) α := by
  rw [ball_aff c hR, FH_aff dom_ball]; exact hR

/-- One domain that beats the disc refutes the given-area form as well. -/
lemma not_area {α : ℝ} {Ω : Set ℂ} (hΩ : Dom Ω) (h : FH Ω α < FH (ball 0 1) α) (c : ℂ) {R : ℝ}
    (hR : 0 < R) : ∃ Ω', Dom Ω' ∧ area Ω' = area (ball c R) ∧
      lambda1 Ω' (α / perimeter Ω') < lambda1 (ball c R) (α / perimeter (ball c R)) := by
  have a0 := area_pos hΩ
  have b0 := area_pos (dom_disc c hR)
  set t := √(area (ball c R) / area Ω) with ht'
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos b0 a0)
  have ha : area (aff t ht.ne' 0 '' Ω) = area (ball c R) := by
    rw [area_aff, ht', Real.sq_sqrt (div_pos b0 a0).le, div_mul_cancel₀ _ a0.ne']; exact ht
  refine ⟨_, dom_aff hΩ t ht.ne' 0, ha, ?_⟩
  rw [← FH_aff hΩ t ht 0, ← FH_disc c hR, FH, FH, ha] at h
  by_contra hcon
  exact absurd h (not_lt.2 (mul_le_mul_of_nonneg_left (not_lt.1 hcon) (EReal.coe_nonneg.2 b0.le)))

lemma refute {α : ℝ} {Ω : Set ℂ} (hΩ : Dom Ω) (h : FH Ω α < FH (ball 0 1) α) :
    ¬ ConjectureAt α ∧ ¬ ConjectureAreaAt α := by
  refine ⟨fun H => absurd (H 0 1 one_pos Ω hΩ) (not_le.2 h), fun H => ?_⟩
  obtain ⟨Ω', h1, h2, h3⟩ := not_area hΩ h 0 one_pos
  exact absurd (H 0 1 one_pos Ω' h1 h2) (not_le.2 h3)

/-! ### The counterexample at `α = 1` -/

/-- The triangle `0 < x < 1`, `|y| < x/100` has `F ≤ 0.70`, and the disc has `F > 0.92`. -/
theorem counterexample_one :
    FH (tri (1/100)) 1 ≤ ((0.70 : ℝ) : EReal) ∧ ((0.92 : ℝ) : EReal) < FH (ball 0 1) 1 := by
  have hh : (0:ℝ) < 1/100 := by norm_num
  constructor
  · rw [FH_eq_FE (dom_tri hh)]
    have q : ∫ z in tri (1/100), z.re ^ 2 = 1/200 := by
      rw [tri_integral hh (fun x => x ^ 2) (by fun_prop)]
      have : ∀ x : ℝ, x ^ 2 * x = x ^ 3 := fun x => by ring
      simp_rw [this]; rw [integral_pow]; norm_num
    have ad : Adm (tri (1/100)) (fun z => z.re) :=
      ⟨Complex.reCLM.contDiff, by rw [q]; norm_num⟩
    refine (FE_le ad).trans (EReal.coe_le_coe_iff.2 ?_)
    have en := tri_energy hh (1 / perimeter (tri (1/100))) (fun x => x) (fun _ => 1)
      (fun x => hasDerivAt_id x) continuous_const
    have j1 : ∫ x in (0:ℝ)..1, (1:ℝ) ^ 2 * x = 1/2 := by simp [integral_id]
    have j2 : ∫ x in (0:ℝ)..1, x ^ 2 = 1/3 := by rw [integral_pow]; norm_num
    rw [j1, j2] at en
    rw [quot, q, tri_area hh, en, tri_perimeter hh]
    set s := √(1 + (1/100:ℝ)^2)
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by norm_num)
    have hp : 0 < 2 * s + 2 * (1/100) := by positivity
    have k : 1 / (2 * s + 2 * (1/100)) * (2 * s * (1/3) + 2 * (1/100) * 1 ^ 2) ≤ 0.34 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hp]; nlinarith
    linarith
  · rw [FH_eq_FE dom_ball]
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) (disc_lowerE 1)
    have p := Real.pi_gt_d2
    have : (1:ℝ) ^ 2 / (4 * π) < 0.08 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith

/-! ### Section 1.1, Theorem 1, Theorem 2 -/

/-- Section 1.1: for `0 < α < 4π/3` some thin triangle beats the disc. -/
theorem section11_H1 {α : ℝ} (h0 : 0 < α) (h1 : α < 4 * π / 3) :
    ∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ FH (tri h) α < FH (ball 0 1) α := by
  obtain ⟨⟨h, hh, hd, -, hl⟩, -⟩ := robin_section11 α h0 h1
  exact ⟨h, hh, hd, by rwa [FH_eq_FE hd, FH_eq_FE dom_ball]⟩

/-- Theorem 1: for `α < 0`, `m(α) = -∞`, and an explicit triangle beats the disc. -/
theorem theorem1_H1 {α : ℝ} (hα : α < 0) : mH α = ⊥ ∧ Dom (tri (|α| / (12 + 4 * |α|))) ∧
    FH (tri (|α| / (12 + 4 * |α|))) α < FH (ball 0 1) α := by
  obtain ⟨h1, h2, h3⟩ := robin_theorem1 α hα
  exact ⟨by rw [mH_eq, h1], h2, by rwa [FH_eq_FE h2, FH_eq_FE dom_ball]⟩

/-- Theorem 2: for `α > 0`, `m(α) ≤ α/2` by thin triangles; the disc's value is above `α/2` exactly
when `α < α*`; and then a thin triangle beats the disc. -/
theorem theorem2_H1 {j α : ℝ} (hj : IsFirstPosZero (deriv J1) j) (h0 : 0 < α) :
    (∀ c : ℝ, α / 2 < c → ∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ FH (tri h) α < (c : EReal)) ∧
    mH α ≤ ((α / 2 : ℝ) : EReal) ∧
    (((α / 2 : ℝ) : EReal) < FH (ball 0 1) α ↔ α < 2 * π * j ^ 2) ∧
    (α < 2 * π * j ^ 2 → ∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ FH (tri h) α < FH (ball 0 1) α) := by
  obtain ⟨k, hk, H⟩ := robin_theorem2
  have e : j = k := by
    rcases lt_trichotomy j k with h | h | h
    · exact absurd hj.2.1 (hk.2.2 j hj.1 h)
    · exact h
    · exact absurd hk.2.1 (hj.2.2 k hk.1 h)
  subst e
  obtain ⟨h1, h2, -⟩ := H α h0
  rw [FH_eq_FE dom_ball, mH_eq]
  refine ⟨fun c hc => ?_, h1, h2, fun h => ?_⟩
  · obtain ⟨t, ht, hl⟩ := tri_below h0 hc
    exact ⟨t, ht, dom_tri ht, by rwa [FH_eq_FE (dom_tri ht)]⟩
  · obtain ⟨⟨t, ht, hd, -, hl⟩, -⟩ := beaten h0 (h2.2 h)
    exact ⟨t, ht, hd, by rwa [FH_eq_FE hd]⟩

/-- `α*` is well defined: `J₁'` has a first positive zero. -/
theorem exists_j : ∃ j : ℝ, IsFirstPosZero (deriv J1) j := by
  obtain ⟨j, hj, -⟩ := robin_theorem2; exact ⟨j, hj⟩

/-! ### The disproof -/

/-- **Thin triangles beat the disc for every nonzero `α < α*`.** -/
theorem triangle_beats_disc_H1 {j α : ℝ} (hj : IsFirstPosZero (deriv J1) j) (h0 : α ≠ 0)
    (h1 : α < 2 * π * j ^ 2) :
    ∃ h : ℝ, 0 < h ∧ Dom (tri h) ∧ FH (tri h) α < FH (ball 0 1) α := by
  rcases h0.lt_or_gt with h | h
  · obtain ⟨-, a, b⟩ := theorem1_H1 h
    have : 0 < |α| := abs_pos.2 h0
    exact ⟨_, by positivity, a, b⟩
  · exact (theorem2_H1 hj h).2.2.2 h1

/-- **The conjecture is false at every nonzero `α < α*`**, in both published forms. -/
theorem conjecture_false_H1 {j α : ℝ} (hj : IsFirstPosZero (deriv J1) j) (h0 : α ≠ 0)
    (h1 : α < 2 * π * j ^ 2) : ¬ ConjectureAt α ∧ ¬ ConjectureAreaAt α := by
  obtain ⟨h, -, hd, hl⟩ := triangle_beats_disc_H1 hj h0 h1
  exact refute hd hl

/-- The conjecture as published, "for every real `α`", is false in both forms. -/
theorem conjecture_false : ¬ (∀ α, ConjectureAt α) ∧ ¬ (∀ α, ConjectureAreaAt α) := by
  have h := refute (dom_tri (by norm_num : (0:ℝ) < 1/100)) (α := 1)
    (counterexample_one.1.trans_lt ((EReal.coe_lt_coe_iff.2 (by norm_num)).trans
      counterexample_one.2))
  exact ⟨fun H => h.1 (H 1), fun H => h.2 (H 1)⟩

/-! ### The definitions are not empty -/

/-- Constants are admissible on every domain, so the infimum is over a nonempty set. -/
theorem admH_one {Ω : Set ℂ} (hΩ : Dom Ω) : AdmH Ω fun _ => 1 := by
  refine ⟨c1_memH1 hΩ contDiff_const, ?_⟩
  have := area_pos hΩ
  simpa [area, Measure.real] using this

/-- At `α = 0` the value is `0` for every domain, so the conjecture holds there. -/
theorem FH_zero {Ω : Set ℂ} (hΩ : Dom Ω) : FH Ω 0 = 0 := by
  rw [FH_eq_FE hΩ]
  refine le_antisymm ?_ (le_iInf fun u => EReal.coe_nonneg.2 ?_)
  · have ad : Adm Ω fun _ => (1:ℝ) := ⟨contDiff_const, (admH_one hΩ).2⟩
    refine (FE_le ad).trans (le_of_eq ?_)
    simp [quot, energy]
  · have : 0 ≤ ∫ z in Ω, ‖fderiv ℝ u.1 z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [quot, energy, zero_div, zero_mul, add_zero]
    exact mul_nonneg (area_pos hΩ).le (div_nonneg this u.2.2.le)

theorem conjecture_zero : ConjectureAt 0 := fun c R hR Ω hΩ => by
  rw [FH_zero (dom_disc c hR), FH_zero hΩ]

end RobinDisc

#print axioms RobinDisc.smooth_dense
#print axioms RobinDisc.trace_ineq
#print axioms RobinDisc.exists_trace
#print axioms RobinDisc.IsTrace.ae_eq
#print axioms RobinDisc.weakDeriv_ae_eq
#print axioms RobinDisc.lambda1_eq
#print axioms RobinDisc.FH_eq_FE
#print axioms RobinDisc.FH_disc
#print axioms RobinDisc.counterexample_one
#print axioms RobinDisc.section11_H1
#print axioms RobinDisc.theorem1_H1
#print axioms RobinDisc.theorem2_H1
#print axioms RobinDisc.exists_j
#print axioms RobinDisc.alphaStar_bounds
#print axioms RobinDisc.triangle_beats_disc_H1
#print axioms RobinDisc.conjecture_false_H1
#print axioms RobinDisc.conjecture_false
#print axioms RobinDisc.admH_one
#print axioms RobinDisc.conjecture_zero
