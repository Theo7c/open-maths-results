import GOLDBERG.Defs

/-! # Norms on a finite-dimensional space -/

open scoped Matrix.Norms.L2Operator

namespace GOLDBERG

section Norms

variable {n : ℕ} {N : Mat n → ℝ}

theorem IsNorm.zero (h : IsNorm N) : N 0 = 0 := by simpa using h.smul 0 0

theorem IsNorm.nonneg (h : IsNorm N) (A : Mat n) : 0 ≤ N A := by
  have h1 := h.add_le A ((-1 : ℝ) • A)
  rw [h.smul, neg_one_smul, add_neg_cancel, h.zero] at h1
  norm_num at h1; linarith

/-- `N` as a seminorm. -/
def IsNorm.semi (h : IsNorm N) : Seminorm ℝ (Mat n) :=
  Seminorm.of N h.add_le fun c A => by rw [h.smul, Real.norm_eq_abs]

theorem IsNorm.continuous (h : IsNorm N) : Continuous N :=
  (h.semi.convexOn.locallyLipschitz).continuous

theorem IsNorm.upper (h : IsNorm N) : ∃ M : ℝ, 0 < M ∧ ∀ A, N A ≤ M * ‖A‖ :=
  Seminorm.bound_of_continuous_normedSpace h.semi h.continuous

theorem IsNorm.lower (h : IsNorm N) : ∃ c : ℝ, 0 < c ∧ ∀ A, c * ‖A‖ ≤ N A := by
  have hcpt : IsCompact (Metric.sphere (0 : Mat n) 1) := isCompact_sphere _ _
  rcases (Metric.sphere (0 : Mat n) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun A => ?_⟩
    by_cases hA : A = 0
    · simp [hA, h.zero]
    · have : ‖A‖⁻¹ • A ∈ Metric.sphere (0 : Mat n) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hA)]
      rw [he] at this; exact absurd this (Set.notMem_empty _)
  · obtain ⟨B, hB, hmin⟩ := hcpt.exists_isMinOn hne h.continuous.continuousOn
    have hB1 : ‖B‖ = 1 := mem_sphere_zero_iff_norm.1 hB
    have hB0 : B ≠ 0 := norm_ne_zero_iff.1 (by rw [hB1]; norm_num)
    have hpos : 0 < N B := lt_of_le_of_ne (h.nonneg B) fun e => hB0 (h.eq_zero B e.symm)
    refine ⟨N B, hpos, fun A => ?_⟩
    by_cases hA : A = 0
    · simp [hA, h.zero]
    · have hA' : 0 < ‖A‖ := norm_pos_iff.2 hA
      have h1 : ‖A‖⁻¹ • A ∈ Metric.sphere (0 : Mat n) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hA'.ne']
      have h2 : N B ≤ N (‖A‖⁻¹ • A) := hmin h1
      rw [h.smul, abs_of_pos (by positivity), inv_mul_eq_div, le_div_iff₀ hA'] at h2
      exact h2

end Norms

/-- Bounded powers up to a constant force `a ≤ b`. -/
theorem le_of_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ k : ℕ, 1 ≤ k → a ^ k ≤ c * b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  rcases hb.eq_or_lt with h0 | h0
  · have := h 1 le_rfl
    rw [← h0] at this hlt
    simp at this; linarith
  · have h1 : 1 < a / b := (one_lt_div h0).2 hlt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max c 1) h1
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp at hk
      · exact hk0
    have := h k hk1
    rw [← div_le_iff₀ (by positivity), ← div_pow] at this
    linarith [le_max_left c 1]

end GOLDBERG
