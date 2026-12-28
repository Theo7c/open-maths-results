import Kernels.Asymptotic
import Kernels.NegAxis

/-! Section 3 of the paper, after Lemma 3.1: `N_B` has finitely many zeros in `Re P ≥ 1`, the
choice of the line `Re P = γ`, and **Corollary 3.2**. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

open AIM397.NonrealZero

/-- For `Re P ≥ 1` and `|P|` large, `|N_B(P)| ≥ (Γ(4/5)/2) |P|^{-4/5}`. -/
theorem N_B_lower : ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ P : ℂ, 1 ≤ P.re → ρ ≤ ‖P‖ →
    Real.Gamma (4 / 5) / 2 * ‖P‖ ^ (-(4 / 5) : ℝ) ≤ ‖N_B P‖ := by
  obtain ⟨C, hC, h⟩ := N_B_asymp
  have g45 : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨max 1 (2 * C / Real.Gamma (4 / 5)), le_max_left _ _, fun P hσ hP => ?_⟩
  have hP1 : 1 ≤ ‖P‖ := (le_max_left _ _).trans hP
  have hP2 : 2 * C / Real.Gamma (4 / 5) ≤ ‖P‖ := (le_max_right _ _).trans hP
  have hP0 : 0 < ‖P‖ := by linarith
  rw [div_le_iff₀ g45] at hP2
  have hx : 0 < ‖P‖ ^ (-(9 / 5) : ℝ) := by positivity
  have e : ‖P‖ ^ (-(4 / 5) : ℝ) = ‖P‖ ^ (-(9 / 5) : ℝ) * ‖P‖ := by
    rw [← Real.rpow_add_one hP0.ne']; norm_num
  have h1 := h P hσ
  have h2 := norm_sub_norm_le ((Real.Gamma (4 / 5) : ℂ) * P ^ (-(4 / 5) : ℂ)) (N_B P)
  rw [norm_sub_rev, norm_mul, norm_cpow_m45, Complex.norm_real, Real.norm_of_nonneg g45.le] at h2
  rw [e] at h2 ⊢
  nlinarith

lemma domain_sub {P : ℂ} (h : 1 ≤ P.re) : P ∈ {s : ℂ | -(4 / 5) < s.re} := by
  simp only [mem_ofPred_eq]; linarith

/-- `N_B` has only finitely many zeros in `Re P ≥ 1`. -/
theorem N_B_zeros_finite : {P : ℂ | 1 ≤ P.re ∧ N_B P = 0}.Finite := by
  obtain ⟨ρ, hρ, h⟩ := N_B_lower
  have g45 : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  by_contra hinf
  have hcl : IsClosed {P : ℂ | 1 ≤ P.re} := isClosed_le continuous_const Complex.continuous_re
  have hK : IsCompact (Metric.closedBall (0 : ℂ) ρ ∩ {P : ℂ | 1 ≤ P.re}) :=
    (isCompact_closedBall _ _).inter_right hcl
  obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (by
    rintro P ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [mem_closedBall_zero_iff]
    by_contra h3
    have h4 := h P h1 (not_le.1 h3).le
    have h5 : 0 < ‖P‖ := by linarith [not_le.1 h3]
    rw [h2, norm_zero] at h4
    have : 0 < Real.Gamma (4 / 5) / 2 * ‖P‖ ^ (-(4 / 5) : ℝ) := by positivity
    linarith)
  have hf := (accPt_iff_frequently_nhdsNE.1 hacc).mono fun P hP => hP.2
  have hconv : Convex ℝ {s : ℂ | -(4 / 5) < s.re} := convex_halfSpace_re_gt _
  have h0 := N_B_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv.isPreconnected
    (domain_sub hz.2) hf
  have h1 := h0 (domain_sub (P := ((1 : ℝ) : ℂ)) (by simp))
  have h2 := lemma_1_3 one_pos
  rw [h1] at h2
  simp only [Pi.zero_apply, Complex.zero_re] at h2
  linarith [h2.2.2.1, h2.2.2.2]

/-- **Choice of `γ` and `δ`:** some `δ ∈ (0,1/2)` has no zero of `N_B` on `Re P = 3/2 - δ`. -/
theorem exists_line : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ P : ℂ, P.re = 3 / 2 - δ → N_B P ≠ 0 := by
  have hfin := N_B_zeros_finite.image Complex.re
  obtain ⟨γ, hγ, hn⟩ := ((Ioo_infinite (by norm_num : (1 : ℝ) < 3 / 2)).diff hfin).nonempty
  refine ⟨3 / 2 - γ, by linarith [hγ.2], by linarith [hγ.1], fun P hP h0 => hn ⟨P, ⟨?_, h0⟩, ?_⟩⟩
  · linarith [hγ.1]
  · linarith

/-- **Corollary 3.2.**  On any line `Re P = γ`, `γ ≥ 1`, free of zeros of `N_B`:
`|N_B(P)| ≥ C⁻¹ |P|^{-β}` and `|K(P)| ≤ C |P|^{-2}`, where `K = N_A / N_B`. -/
theorem corollary_3_2 {γ : ℝ} (hγ : 1 ≤ γ) (hz : ∀ P : ℂ, P.re = γ → N_B P ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℂ, P.re = γ →
      C⁻¹ * ‖P‖ ^ (-(4 / 5) : ℝ) ≤ ‖N_B P‖ ∧ ‖K P‖ ≤ C * ‖P‖ ^ (-2 : ℝ) := by
  obtain ⟨ρ, hρ, h⟩ := N_B_lower
  obtain ⟨CA, hCA, hA⟩ := N_A_asymp
  have g45 : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hpos : ∀ P : ℂ, P.re = γ → 0 < ‖P‖ := fun P hP => by
    have := Complex.abs_re_le_norm P
    rw [hP, abs_of_pos (by linarith)] at this; linarith
  have hcl : IsClosed {P : ℂ | P.re = γ} := isClosed_eq Complex.continuous_re continuous_const
  have hK : IsCompact (Metric.closedBall (0 : ℂ) ρ ∩ {P : ℂ | P.re = γ}) :=
    (isCompact_closedBall _ _).inter_right hcl
  have hcont : ContinuousOn (fun P : ℂ => ‖P‖ ^ (-(4 / 5) : ℝ) / ‖N_B P‖)
      (Metric.closedBall (0 : ℂ) ρ ∩ {P : ℂ | P.re = γ}) := by
    rintro P ⟨-, hP⟩
    have hP : P.re = γ := hP
    have hc : ContinuousAt N_B P :=
      (N_B_analytic P (domain_sub (by rw [hP]; exact hγ))).continuousAt
    exact ((continuous_norm.continuousAt.rpow_const (Or.inl (hpos P hP).ne')).div hc.norm
      (norm_ne_zero_iff.2 (hz P hP))).continuousWithinAt
  obtain ⟨m, hm⟩ := hK.exists_bound_of_continuousOn hcont
  set C₁ := max (max m (2 / Real.Gamma (4 / 5))) 1 with hC₁
  have hC1 : 1 ≤ C₁ := le_max_right _ _
  have hC0 : 0 < C₁ := by linarith
  have low : ∀ P : ℂ, P.re = γ → ‖P‖ ^ (-(4 / 5) : ℝ) ≤ C₁ * ‖N_B P‖ := by
    intro P hP
    have hN : 0 < ‖N_B P‖ := norm_pos_iff.2 (hz P hP)
    rcases le_total ‖P‖ ρ with h1 | h1
    · have h2 := (le_abs_self _).trans (hm P ⟨by rwa [mem_closedBall_zero_iff], hP⟩)
      rw [div_le_iff₀ hN] at h2
      exact h2.trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _))
    · have h2 := h P (by rw [hP]; exact hγ) h1
      calc ‖P‖ ^ (-(4 / 5) : ℝ) =
            2 / Real.Gamma (4 / 5) * (Real.Gamma (4 / 5) / 2 * ‖P‖ ^ (-(4 / 5) : ℝ)) := by
              field_simp
        _ ≤ 2 / Real.Gamma (4 / 5) * ‖N_B P‖ := by gcongr
        _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₁ * (CA + 1), by positivity, fun P hP => ⟨?_, ?_⟩⟩
  · have h1 := low P hP
    have h2 : C₁ * ‖N_B P‖ ≤ C₁ * (CA + 1) * ‖N_B P‖ := by
      gcongr; exact le_mul_of_one_le_right hC0.le (by linarith)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h1.trans h2
  · have hN : 0 < ‖N_B P‖ := norm_pos_iff.2 (hz P hP)
    have hP0 := hpos P hP
    have h1 := hA P (by rw [hP]; exact hγ)
    have e : ‖P‖ ^ (-(14 / 5) : ℝ) = ‖P‖ ^ (-2 : ℝ) * ‖P‖ ^ (-(4 / 5) : ℝ) := by
      rw [← Real.rpow_add hP0]; norm_num
    have hx : 0 < ‖P‖ ^ (-2 : ℝ) := by positivity
    rw [K, norm_div, div_le_iff₀ hN]
    rw [e] at h1
    calc _ ≤ _ := h1
      _ ≤ CA * (‖P‖ ^ (-2 : ℝ) * (C₁ * ‖N_B P‖)) := by gcongr; exact low P hP
      _ ≤ (CA + 1) * (‖P‖ ^ (-2 : ℝ) * (C₁ * ‖N_B P‖)) := by gcongr; linarith
      _ = _ := by ring

end AIM397.Kernels
