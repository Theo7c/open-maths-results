import Mathlib
open MeasureTheory Filter
open scoped ENNReal Topology

/-! The map `z ↦ t z + b` of the plane and its effect on area. -/
namespace RobinDisc

/-- The affine change of variables, as a homeomorphism. -/
noncomputable def aff (t : ℝ) (ht : t ≠ 0) (b : ℂ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.smulOfNeZero t ht).trans (Homeomorph.addRight b)

lemma aff_apply (t : ℝ) (ht : t ≠ 0) (b z : ℂ) : aff t ht b z = t • z + b := rfl

lemma map_aff (t : ℝ) (ht : t ≠ 0) (b : ℂ) :
    (volume : Measure ℂ).map (aff t ht b) = ENNReal.ofReal ((t ^ 2)⁻¹) • volume := by
  have : (aff t ht b : ℂ → ℂ) = (fun z => z + b) ∘ (fun z => t • z) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ ht,
    Measure.map_smul, map_add_right_eq_self, Complex.finrank_real_complex,
    abs_of_pos (by positivity)]
  fun_prop

lemma squeeze_enn {a b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n, a n ≤ b n) :
    Tendsto a atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at hb ⊢
  intro ε hε
  filter_upwards [hb ε hε] with n hn
  exact (h n).trans hn

end RobinDisc
