import RUBIN55.Faber

/-! Fifth step, part 3: the functional equation gives the first-order term in `c`: the
coefficient of `z^(2^j)` in `z ψ_c(1/z)` has derivative `-1/2^j` at `c = 0`.
Not Problem 5.5. See PROBE.md. -/

open Set Filter Topology Metric

namespace RUBIN55

lemma HH_sq {ψ : ℂ → ℂ} {c : ℂ} (hf : ∀ w : ℂ, 1 ≤ ‖w‖ → ψ (w ^ 2) = ψ w ^ 2 + c)
    {z : ℂ} (hz : ‖z‖ < 1) : HH ψ z ^ 2 = HH ψ (z ^ 2) - c * z ^ 2 := by
  by_cases h0 : z = 0
  · simp [HH, h0]
  · have h2 : z ^ 2 ≠ 0 := pow_ne_zero _ h0
    simp only [HH, h0, h2, ite_false]
    rw [← inv_pow, hf _ (one_lt_inv_norm h0 hz).le]; ring

/-- Coefficients of the functional equation. -/
lemma T_two {t : ℂ → ℕ → ℂ} {ψ : ℂ → ℂ} {c : ℂ}
    (hf : ∀ w : ℂ, 1 ≤ ‖w‖ → ψ (w ^ 2) = ψ w ^ 2 + c)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => t c k * z ^ k) (HH ψ z)) (k : ℕ) :
    T t 2 k c = (if Even k then t c (k / 2) else 0) - if k = 2 then c else 0 := by
  refine coef_unique (f := fun z => HH ψ z ^ 2) (a := fun k => T t 2 k c)
    (b := fun k => (if Even k then t c (k / 2) else 0) - if k = 2 then c else 0)
    (fun z hz => ?_) (fun z hz => ?_) k
  · exact hasSum_coeff_pow (A := PowerSeries.mk (t c)) (by simpa using hs z hz) 2
  · have hz2 : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
    have h1 : HasSum (fun k => (if Even k then t c (k / 2) else 0) * z ^ k) (HH ψ (z ^ 2)) := by
      have hinj : Function.Injective fun k : ℕ => 2 * k := fun a b h => by
        simpa using h
      rw [← hinj.hasSum_iff]
      · convert hs _ hz2 using 2 with k
        simp [pow_mul]
      · intro x hx
        have : ¬ Even x := fun ⟨r, hr⟩ => hx ⟨r, by simp; omega⟩
        simp [this]
    have h2 : HasSum (fun k => (if k = 2 then c else 0) * z ^ k) (c * z ^ 2) := by
      convert hasSum_ite_eq (2 : ℕ) (c * z ^ 2) using 2 with k
      by_cases hk : k = 2 <;> simp [hk]
    simp only [HH_sq hf hz]
    convert h1.sub h2 using 2 with k
    ring

/-- The first-order coefficients at the powers of two. -/
lemma first_order {ρ : ℝ} (hρ : 0 < ρ) {t : ℂ → ℕ → ℂ} {s : ℕ → ℂ}
    (h : ∀ k, t 0 k = if k = 0 then 1 else 0)
    (ht : ∀ k, HasDerivAt (fun c => t c k) (s k) 0)
    (hT : ∀ c ∈ ball (0 : ℂ) ρ, ∀ k,
      T t 2 k c = (if Even k then t c (k / 2) else 0) - if k = 2 then c else 0) (j : ℕ) :
    s (2 ^ (j + 1)) = -(1 / 2 ^ (j + 1)) := by
  have key : ∀ k, 2 * s k = (if Even k then s (k / 2) else 0) - if k = 2 then 1 else 0 := by
    intro k
    have h1 : HasDerivAt (T t 2 k) (2 * s k) 0 := by simpa using T_deriv h ht 2 k
    have h2 : HasDerivAt
        (fun c => (if Even k then t c (k / 2) else 0) - if k = 2 then c else 0)
        ((if Even k then s (k / 2) else 0) - if k = 2 then 1 else 0) 0 := by
      refine HasDerivAt.sub ?_ ?_
      · split_ifs
        · exact ht _
        · exact hasDerivAt_const _ _
      · split_ifs
        · exact hasDerivAt_id _
        · exact hasDerivAt_const _ _
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with c hc using hT c hc k
  have h1 : s 1 = 0 := by simpa using key 1
  induction j with
  | zero =>
    have := key 2
    norm_num [h1] at this ⊢
    linear_combination this / 2
  | succ j ih =>
    have h2 := key (2 ^ (j + 1 + 1))
    have e1 : Even (2 ^ (j + 1 + 1)) := by simp [Nat.even_pow]
    have e2 : 2 ^ (j + 1 + 1) / 2 = 2 ^ (j + 1) := by rw [pow_succ]; simp
    have e3 : 2 ^ (j + 1 + 1) ≠ 2 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [pow_succ, pow_succ]; omega
    simp only [e1, e2, e3, ite_true, ite_false, ih] at h2
    have h3 : s (2 ^ (j + 1 + 1)) = -(1 / 2 ^ (j + 1)) / 2 := by linear_combination h2 / 2
    rw [h3, pow_succ (2 : ℂ) (j + 1)]; ring

end RUBIN55
