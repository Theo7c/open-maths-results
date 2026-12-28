import GOLDBERG.Bridge
import GOLDBERG.KreissPow
import GOLDBERG.Norms

/-! # Goldberg's conjecture -/

open scoped Matrix.Norms.L2Operator

namespace GOLDBERG

theorem theorem2_sharper : Theorem2Sharper := by
  intro n hn
  refine ⟨12 * n ^ 2 * 2 ^ n * 136 + 1, fun δ hδ hδ1 S hc hb hs A hA k => ?_⟩
  have hδ2 : 1 ≤ (δ ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hδ.le hδ1)
  have hn0 : (0 : ℝ) ≤ 12 * n ^ 2 * 2 ^ n * 136 := by positivity
  have : NeZero n := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, norm_one]; nlinarith
  · obtain ⟨l, hl, hp⟩ := charpoly_eq_prod (toC A)
    have h1 := kreiss hn l (fun i => (norm_le_rho hn A (hl i)).trans (hs A hA))
      (by rw [← hp]; exact Matrix.aeval_self_charpoly _) (resCond_of hn hδ hδ1 hc hb hs hA) hk
    have h2 := norm_le_toC (A ^ k)
    rw [toC_pow] at h2
    nlinarith

theorem theorem2 : Theorem2 := by
  intro n hn
  obtain ⟨C, hC⟩ := theorem2_sharper n hn
  refine ⟨|C|, fun δ hδ hδ1 S hc hb hs A hA k => (hC δ hδ hδ1 S hc hb hs A hA k).trans ?_⟩
  have h3 : δ ^ 3 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  calc C * (δ ^ 2)⁻¹ ≤ |C| * (δ ^ 2)⁻¹ := by gcongr; exact le_abs_self C
    _ ≤ |C| * (δ ^ 3)⁻¹ := by gcongr

theorem dominant_of_stable {n : ℕ} (hn : 1 ≤ n) {N : Mat n → ℝ} (h : IsNorm N)
    (hs : Stable N) : SpectrallyDominant N := by
  intro A
  obtain ⟨σ, hσ⟩ := hs
  obtain ⟨c, hc, hlow⟩ := h.lower
  obtain ⟨l, hl, hl2⟩ := exists_rho hn A
  have : NeZero n := ⟨by omega⟩
  refine le_of_pow_le (c := 2 * σ / c) (by rw [← hl2]; exact norm_nonneg _) (h.nonneg A)
    fun k hk => ?_
  have h1 : l ^ k ∈ spectrum ℂ (toC A ^ k) := spectrum.pow_mem_pow _ _ hl
  have h2 : ‖l‖ ^ k ≤ ‖toC A ^ k‖ := by rw [← norm_pow]; exact spectrum.norm_le_norm_of_mem h1
  have h3 := toC_norm_le (A ^ k)
  rw [toC_pow] at h3
  have h4 := (hlow (A ^ k)).trans (hσ A k hk)
  rw [← hl2, div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

theorem stable_of_dominant {n : ℕ} (hn : 1 ≤ n) {N : Mat n → ℝ} (h : IsNorm N)
    (hs : SpectrallyDominant N) : Stable N := by
  obtain ⟨M, hM, hup⟩ := h.upper
  obtain ⟨C, hC⟩ := theorem2 n hn
  set δ := min 1 (1 / M) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hconv : Convex ℝ {A : Mat n | N A ≤ 1} := by
    intro A hA B hB a b ha hb hab
    simp only [Set.mem_setOf_eq] at *
    refine (h.add_le _ _).trans ?_
    rw [h.smul, h.smul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  have hball : ∀ E : Mat n, ‖E‖ ≤ δ → E ∈ {A : Mat n | N A ≤ 1} := by
    intro E hE
    have h1 : ‖E‖ ≤ 1 / M := hE.trans (min_le_right _ _)
    rw [le_div_iff₀ hM] at h1
    exact (hup E).trans (by linarith)
  have hpow := hC δ hδ0 (min_le_left _ _) _ hconv hball fun A hA => (hs A).trans hA
  refine ⟨M * (C * (δ ^ 3)⁻¹), fun A k hk => ?_⟩
  by_cases hA : A = 0
  · rw [hA, zero_pow (by omega), h.zero, zero_pow (by omega), mul_zero]
  · have hNA : 0 < N A := lt_of_le_of_ne (h.nonneg A) fun e => hA (h.eq_zero A e.symm)
    have h1 : N ((N A)⁻¹ • A) ≤ 1 := by
      rw [h.smul, abs_of_pos (by positivity), inv_mul_cancel₀ hNA.ne']
    have h2 := (hup _).trans (mul_le_mul_of_nonneg_left (hpow _ h1 k) hM.le)
    rw [smul_pow, h.smul, abs_of_pos (by positivity), inv_pow, inv_mul_eq_div,
      div_le_iff₀ (by positivity)] at h2
    exact h2

/-- **Goldberg's conjecture**: a norm on real `n × n` matrices is stable iff it is spectrally
dominant. -/
theorem theorem1 : Theorem1 := fun _ hn _ h =>
  ⟨dominant_of_stable hn h, stable_of_dominant hn h⟩

end GOLDBERG

#print axioms GOLDBERG.theorem1
#print axioms GOLDBERG.theorem2
#print axioms GOLDBERG.theorem2_sharper
