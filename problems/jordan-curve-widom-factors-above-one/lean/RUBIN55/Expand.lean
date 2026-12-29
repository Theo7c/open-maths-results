import RUBIN55.Faber

/-! Fifth step, part 4: the expansion of the Faber polynomial of `ψ`, and a lower bound of Schwarz
type. Not Problem 5.5. See PROBE.md. -/

open Set Filter Topology Metric

namespace RUBIN55

/-- The coefficient of `w^l` in `ψ_c(w)^i`, for `l ≥ 0`. -/
noncomputable def U (t : ℂ → ℕ → ℂ) (i l : ℕ) (c : ℂ) : ℂ := if l ≤ i then T t i (i - l) c else 0

lemma pow_expand {t : ℂ → ℕ → ℂ} {ψ : ℂ → ℂ} {c : ℂ}
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => t c k * z ^ k) (HH ψ z))
    {i m : ℕ} (him : i ≤ m) {w : ℂ} (hw : 1 < ‖w‖) :
    HasSum (fun k => T t i (i + (k + 1)) c * w⁻¹ ^ (k + 1))
      (ψ w ^ i - ∑ l ∈ Finset.range (m + 1), U t i l c * w ^ l) := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have h1 : HasSum (fun k => T t i k c * w⁻¹ ^ k) (HH ψ w⁻¹ ^ i) :=
    hasSum_coeff_pow (A := PowerSeries.mk (t c)) (by simpa using hs _ hz) i
  have h2 := ((hasSum_nat_add_iff' (i + 1)).2 h1).mul_left (w ^ i)
  have e1 : w ^ i * HH ψ w⁻¹ ^ i = ψ w ^ i := by
    rw [← mul_pow]; congr 1
    simp only [HH, inv_eq_zero, hw0, ite_false, inv_inv]; field_simp
  have e2 : w ^ i * ∑ k ∈ Finset.range (i + 1), T t i k c * w⁻¹ ^ k
      = ∑ l ∈ Finset.range (m + 1), U t i l c * w ^ l := by
    have h3 : ∑ l ∈ Finset.range (i + 1), U t i l c * w ^ l
        = ∑ l ∈ Finset.range (m + 1), U t i l c * w ^ l := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_
      have : ¬ l ≤ i := fun h => hl (Finset.mem_range.2 (by omega))
      simp [U, this]
    rw [← h3, ← Finset.sum_flip, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ i := by have := Finset.mem_range.1 hk; omega
    have e4 : w ^ i = w ^ (i - k) * w ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
    simp only [U, hk', ite_true]
    rw [e4, inv_pow]; field_simp
  rw [mul_sub, e1, e2] at h2
  convert h2 using 2 with k
  have e3 : w⁻¹ ^ (k + (i + 1)) = w⁻¹ ^ i * w⁻¹ ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  have e5 : i + (k + 1) = k + (i + 1) := by omega
  rw [e3, e5, inv_pow w i]; field_simp

/-- The Faber polynomial with the coefficients of the triangular system. -/
lemma faber_expand {t : ℂ → ℕ → ℂ} {ψ : ℂ → ℂ} {c : ℂ}
    (hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => t c k * z ^ k) (HH ψ z)) {m : ℕ} {a : ℕ → ℂ}
    (ha : ∀ l, ∑ i ∈ Finset.range (m + 1), a i * U t i l c = if l = m then 1 else 0)
    {w : ℂ} (hw : 1 < ‖w‖) :
    HasSum (fun k => (∑ i ∈ Finset.range (m + 1), a i * T t i (i + (k + 1)) c) * w⁻¹ ^ (k + 1))
      ((∑ i ∈ Finset.range (m + 1), Polynomial.C (a i) * Polynomial.X ^ i).eval (ψ w)
        - w ^ m) := by
  have h0 : ∀ i ∈ Finset.range (m + 1), HasSum
      (fun k => a i * (T t i (i + (k + 1)) c * w⁻¹ ^ (k + 1)))
      (a i * (ψ w ^ i - ∑ l ∈ Finset.range (m + 1), U t i l c * w ^ l)) := fun i hi =>
    (pow_expand hs (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hw).mul_left (a i)
  have h1 := hasSum_sum h0
  have e : ∑ i ∈ Finset.range (m + 1),
      a i * (ψ w ^ i - ∑ l ∈ Finset.range (m + 1), U t i l c * w ^ l)
      = (∑ i ∈ Finset.range (m + 1), Polynomial.C (a i) * Polynomial.X ^ i).eval (ψ w)
        - w ^ m := by
    simp only [mul_sub, Finset.sum_sub_distrib, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have : ∀ l ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1), a i * (U t i l c * w ^ l)
        = if l = m then w ^ l else 0 := fun l _ => by
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, ha l]; split_ifs <;> simp
    rw [Finset.sum_congr rfl this]; simp
  rw [e] at h1
  convert h1 using 2 with k
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- If `|f| ≤ 1` on `|c| < ρ`, `f 0 = 0` and `|f'(0)| ≥ 1/4`, then `|f(c)| ≥ |c|/8` for small `c`,
with a size that depends on `ρ` only. -/
lemma schwarz_low {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 ρ))
    (h0 : f 0 = 0) (hb : ∀ c ∈ ball (0 : ℂ) ρ, ‖f c‖ ≤ 1) (h1 : 1 / 4 ≤ ‖deriv f 0‖)
    {c : ℂ} (hc : c ∈ ball (0 : ℂ) ρ) (hc2 : ‖c‖ ≤ ρ ^ 2 / 16) : ‖c‖ / 8 ≤ ‖f c‖ := by
  have hmaps : MapsTo f (ball 0 ρ) (closedBall (f 0) 1) := fun z hz => by
    rw [h0]; simpa using hb z hz
  have hmul : ∀ z, f z = z * dslope f 0 z := fun z => by
    have := sub_smul_dslope f 0 z
    simp only [sub_zero, h0, smul_eq_mul] at this
    exact this.symm
  have hgd : DifferentiableOn ℂ (dslope f 0) (ball 0 ρ) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hρ)).2 hd
  have hg1 : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → ‖dslope f 0 z‖ ≤ 1 / ρ := fun z hz hz0 => by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hz
    rw [h0, dist_zero_right, dist_zero_right, hmul z, norm_mul, mul_comm] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.2 hz0)
  have hg : ∀ z ∈ ball (0 : ℂ) ρ, ‖dslope f 0 z‖ ≤ 1 / ρ := fun z hz => by
    by_cases hz0 : z = 0
    · subst hz0
      have hct : Tendsto (fun z => ‖dslope f 0 z‖) (𝓝[≠] 0) (𝓝 ‖dslope f 0 0‖) :=
        ((hgd.continuousOn.continuousAt (ball_mem_nhds _ hρ)).norm.tendsto).mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto hct ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hρ)]
        with y hy hy1 using hg1 y hy1 hy
    · exact hg1 z hz hz0
  have hmaps2 : MapsTo (dslope f 0) (ball 0 ρ) (closedBall (dslope f 0 0) (2 / ρ)) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm]
    calc _ ≤ ‖dslope f 0 z‖ + ‖dslope f 0 0‖ := norm_sub_le _ _
      _ ≤ 1 / ρ + 1 / ρ := add_le_add (hg z hz) (hg 0 (mem_ball_self hρ))
      _ = 2 / ρ := by ring
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hmaps2 hc
  rw [dist_zero_right, dist_eq_norm, dslope_same] at h2
  have h3 : 2 / ρ / ρ * ‖c‖ ≤ 1 / 8 := by
    calc 2 / ρ / ρ * ‖c‖ ≤ 2 / ρ / ρ * (ρ ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
      _ = 1 / 8 := by field_simp; norm_num
  have h4 : ‖deriv f 0‖ - ‖dslope f 0 c‖ ≤ ‖dslope f 0 c - deriv f 0‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  rw [hmul c, norm_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

end RUBIN55
