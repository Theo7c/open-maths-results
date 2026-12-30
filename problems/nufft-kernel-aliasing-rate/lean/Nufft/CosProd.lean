import Nufft.CosSqrt
/-!
# The product formula for `cos (π w)`
-/
open Filter Topology Finset

namespace Nufft

/-- The key algebraic identity behind the cosine product. -/
lemma prod_shift (w : ℂ) (hw : w + 1/2 ≠ 0) (n : ℕ) :
    ∏ k ∈ range n, (1 - (w + 1/2)^2 / ((k:ℂ) + 1)^2) =
      (∏ k ∈ range n, (((k:ℂ) + 1/2)^2 - w^2) / ((k:ℂ) + 1)^2) * ((n + 1/2 + w) / (w + 1/2)) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v - 1/2 := ⟨w + 1/2, by ring⟩
  rw [sub_add_cancel] at hw ⊢
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    rw [prod_range_succ, ih, prod_range_succ]
    have : ((n:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    generalize (∏ k ∈ range n, (((k:ℂ) + 1/2)^2 - (v - 1/2)^2) / ((k:ℂ) + 1)^2) = P
    push_cast
    field_simp
    ring

lemma tendsto_aux (w : ℂ) (hw : w + 1/2 ≠ 0) :
    Tendsto (fun n : ℕ => (∏ k ∈ range n, (((k:ℂ) + 1/2)^2 - w^2) / ((k:ℂ) + 1)^2) *
      (n + 1/2 + w)) atTop (𝓝 (Complex.cos (Real.pi * w) / Real.pi)) := by
  have h := (Complex.tendsto_euler_sin_prod (w + 1/2)).const_mul (1 / (Real.pi : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : Complex.sin (Real.pi * (w + 1/2)) = Complex.cos (Real.pi * w) := by
    rw [← Complex.sin_add_pi_div_two]; congr 1; ring
  rw [e] at h
  convert h using 1
  · ext n
    rw [prod_shift w hw n]
    have : ∀ P A v : ℂ, v ≠ 0 → P * A = 1 / Real.pi * (Real.pi * v * (P * (A / v))) := by
      intro P A v hv; field_simp
    exact this _ _ _ hw
  · congr 1; ring

lemma tendsto_cos_prod_complex (w : ℂ) (hw : w + 1/2 ≠ 0) :
    Tendsto (fun n : ℕ => ∏ k ∈ range n, (1 - w^2 / ((k:ℂ) + 1/2)^2)) atTop
      (𝓝 (Complex.cos (Real.pi * w))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 := tendsto_aux w hw
  have h0 := tendsto_aux 0 (by norm_num)
  have hq : Tendsto (fun n : ℕ => ((n:ℂ) + 1/2) / (n + 1/2 + w)) atTop (𝓝 1) := by
    have hinf : Tendsto (fun n : ℕ => ‖((n:ℂ) + 1/2 + w)‖) atTop atTop := by
      have : Tendsto (fun n : ℕ => (n:ℝ) - ‖(1/2 + w : ℂ)‖) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      refine tendsto_atTop_mono (fun n => ?_) this
      have := norm_sub_norm_le (n:ℂ) (-(1/2 + w))
      rw [norm_neg, Complex.norm_natCast, sub_neg_eq_add, ← add_assoc] at this
      exact this
    have h2 : Tendsto (fun n : ℕ => 1 - w * ((n:ℂ) + 1/2 + w)⁻¹) atTop (𝓝 (1 - w * 0)) :=
      ((tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hinf)).const_mul w).const_sub 1
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hinf.eventually_gt_atTop 0] with n hn
    have : ((n:ℂ) + 1/2 + w) ≠ 0 := norm_pos_iff.mp hn
    have e : (n:ℂ) + 1/2 = (n + 1/2 + w) - w := by ring
    rw [e, sub_div, sub_add_cancel, div_self this, div_eq_mul_inv w]
  have h := (h1.div h0 (by simp [hpi])).mul hq
  have hlim : Complex.cos (Real.pi * w) / Real.pi / (Complex.cos (Real.pi * 0) / Real.pi) * 1 =
      Complex.cos (Real.pi * w) := by simp [hpi]
  rw [hlim] at h
  refine h.congr' ?_
  have hinf : ∀ᶠ n : ℕ in atTop, ((n:ℂ) + 1/2 + w) ≠ 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖(1/2 + w : ℂ)‖] with n hn h0
    have : (n:ℂ) = -(1/2 + w) := by linear_combination h0
    have := congrArg norm this
    rw [norm_neg, Complex.norm_natCast] at this
    linarith
  filter_upwards [hinf] with n hn
  have hk : ∀ k : ℕ, ((k:ℂ) + 1/2) ≠ 0 := fun k => by
    have h : (2 * (k:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
    exact fun h0 => h (by linear_combination 2 * h0)
  have hn2 := hk n
  have hk1 : ∀ k : ℕ, ((k:ℂ) + 1) ≠ 0 := fun k => by exact_mod_cast Nat.succ_ne_zero k
  have hP : (∏ k ∈ range n, (((k:ℂ) + 1/2)^2 - w^2) / ((k:ℂ) + 1)^2) =
      (∏ k ∈ range n, (1 - w^2 / ((k:ℂ) + 1/2)^2)) *
      (∏ k ∈ range n, (((k:ℂ) + 1/2)^2 - 0^2) / ((k:ℂ) + 1)^2) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    have : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
        (a^2 - w^2) / b^2 = (1 - w^2 / a^2) * ((a^2 - 0^2) / b^2) := by
      intro a b ha hb; field_simp; ring
    exact this _ _ (hk k) (hk1 k)
  have hP0 : (∏ k ∈ range n, (((k:ℂ) + 1/2)^2 - 0^2) / ((k:ℂ) + 1)^2) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun k _ => ?_
    have := hk k; have := hk1 k
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    positivity
  simp only [Pi.div_apply]
  rw [hP, add_zero]
  have : ∀ P Q A B : ℂ, Q ≠ 0 → A ≠ 0 → B ≠ 0 → P * Q * A / (Q * B) * (B / A) = P := by
    intro P Q A B hQ hA hB; field_simp
  exact this _ _ _ _ hP0 hn hn2

/-- **Cosine product**, in the variable `x = w²` (any real `x`). -/
theorem tendsto_cosq_prod (x : ℝ) :
    Tendsto (fun n : ℕ => ∏ k ∈ range n, (1 - x / ((k:ℝ) + 1/2)^2)) atTop
      (𝓝 (cosq (Real.pi^2 * x))) := by
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, w^2 = x ∧ w + 1/2 ≠ 0 := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (n := 2) (by norm_num)
    by_cases h : w + 1/2 = 0
    · refine ⟨-w, by rw [neg_sq, hw], fun h' => ?_⟩
      have : (1:ℂ) = 0 := by linear_combination h + h'
      exact one_ne_zero this
    · exact ⟨w, hw, h⟩
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_cos_prod_complex w hw')
  have e : cosqC ((Real.pi^2 * x : ℝ) : ℂ) = Complex.cos (Real.pi * w) := by
    rw [← cosqC_sq, mul_pow, hw]; push_cast; rfl
  rw [← e] at h
  refine h.congr fun n => ?_
  simp only [Function.comp]
  rw [hw, ← Complex.ofReal_re (∏ k ∈ range n, (1 - x / ((k:ℝ) + 1/2)^2))]
  push_cast
  rfl

end Nufft
