import RUBIN55.Lower

/-! Fifth step, part 1: `z ψ(1/z)` as a power series on the unit disc, with coefficients that are
holomorphic in the parameter. Not Problem 5.5. See PROBE.md. -/

open Set Filter Topology Metric

namespace RUBIN55

/-- `z ψ(1/z)`, with value `1` at `0`. -/
noncomputable def HH (ψ : ℂ → ℂ) (z : ℂ) : ℂ := if z = 0 then 1 else z * ψ z⁻¹

/-- Taylor coefficients of `HH ψ` at `0`. -/
noncomputable def tc (ψ : ℂ → ℂ) (k : ℕ) : ℂ := (k.factorial : ℂ)⁻¹ * iteratedDeriv k (HH ψ) 0

lemma one_lt_inv_norm {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < 1) : 1 < ‖z⁻¹‖ := by
  rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hz)).2 h

section
variable {K : ℝ} {ψ : ℂ → ℂ}

lemma HH_sub (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖HH ψ z - 1‖ ≤ K * ‖z‖ ^ 2 := by
  by_cases h0 : z = 0
  · simp [HH, h0]
  · have e : HH ψ z - 1 = z * (ψ z⁻¹ - z⁻¹) := by
      simp only [HH, h0, ite_false]; field_simp
    rw [e, norm_mul]
    calc ‖z‖ * ‖ψ z⁻¹ - z⁻¹‖ ≤ ‖z‖ * (K / ‖z⁻¹‖) :=
          mul_le_mul_of_nonneg_left (hb _ (one_lt_inv_norm h0 hz).le) (norm_nonneg _)
      _ = K * ‖z‖ ^ 2 := by rw [norm_inv, div_inv_eq_mul]; ring

lemma HH_diff (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖)
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) : DifferentiableOn ℂ (HH ψ) (ball 0 1) := by
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds (0 : ℂ) one_pos)]
  constructor
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz.1
    have hz0 : z ≠ 0 := hz.2
    have h2 : DifferentiableAt ℂ (fun z => ψ z⁻¹) z :=
      DifferentiableAt.comp z (hd.differentiableAt (hopen.mem_nhds (one_lt_inv_norm hz0 hz1)))
        (differentiableAt_inv hz0)
    have h1 : DifferentiableAt ℂ (fun z => z * ψ z⁻¹) z := differentiableAt_id.mul h2
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
    have hy' : y ≠ 0 := hy
    simp [HH, hy']
  · have h1 : HH ψ 0 = 1 := by simp [HH]
    rw [ContinuousAt, h1, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun z : ℂ => K * ‖z‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun z : ℂ => K * ‖z‖ ^ 2) := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact HH_sub hb (by simpa using hz)

lemma tc_hasSum (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖)
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => tc ψ k * z ^ k) (HH ψ z) := by
  have h := Complex.hasSum_taylorSeries_on_ball (HH_diff hb hd) (z := z) (by simpa using hz)
  convert h using 2
  simp only [tc, sub_zero, smul_eq_mul]; ring

lemma tc_zero : tc ψ 0 = 1 := by simp [tc, HH]

lemma tc_bound (hK : K ≤ 1) (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ψ w - w‖ ≤ K / ‖w‖)
    (hd : DifferentiableOn ℂ ψ {w | 1 < ‖w‖}) (k : ℕ) : ‖tc ψ k‖ ≤ 2 * 2 ^ k := by
  have hdc : DiffContOnCl ℂ (HH ψ) (ball 0 (1 / 2)) := by
    refine (HH_diff hb hd).diffContOnCl_ball fun z hz => ?_
    have : ‖z‖ ≤ 1 / 2 := by simpa using hz
    simpa using (by linarith : ‖z‖ < 1)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := 2) k
    (by norm_num : (0 : ℝ) < 1 / 2) hdc fun z hz => by
      have hz' : ‖z‖ = 1 / 2 := by simpa using hz
      have h1 := HH_sub hb (z := z) (by rw [hz']; norm_num)
      have h2 : K * ‖z‖ ^ 2 ≤ 1 := by rw [hz']; linarith
      calc ‖HH ψ z‖ = ‖(HH ψ z - 1) + 1‖ := by ring_nf
        _ ≤ ‖HH ψ z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [tc, norm_mul, norm_inv, Complex.norm_natCast]
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (HH ψ) 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * 2 / (1 / 2) ^ k) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * 2 ^ k := by rw [one_div, inv_pow]; field_simp

end

/-- Coefficients of a power series on the unit disc are determined by its values. -/
lemma coef_unique {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => a k * z ^ k) (f z))
    (hb : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => b k * z ^ k) (f z)) (k : ℕ) : a k = b k := by
  have h : HasFPowerSeriesAt (0 : ℂ → ℂ)
      (FormalMultilinearSeries.ofScalars ℂ fun k => a k - b k) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have h1 := (ha z hz1).sub (hb z hz1)
    rw [sub_self] at h1
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, Pi.zero_apply]
    convert h1 using 2
    ring
  have h2 : (FormalMultilinearSeries.ofScalars ℂ fun k => a k - b k).coeff k = 0 := by
    rw [h.eq_zero]; simp [FormalMultilinearSeries.coeff]
  rw [FormalMultilinearSeries.coeff_ofScalars] at h2
  exact sub_eq_zero.1 h2

/-- If a power series in `z` depends holomorphically on `c` for each `z`, so do its coefficients. -/
lemma coef_diff {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ → ℂ} {t : ℂ → ℕ → ℂ}
    (hs : ∀ c ∈ D, ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => t c k * z ^ k) (f c z))
    (hf : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableOn ℂ (fun c => f c z) D)
    (hM : ∀ c ∈ D, ∀ k, ‖t c k‖ ≤ 2 * 2 ^ k) (k : ℕ) :
    DifferentiableOn ℂ (fun c => t c k) D := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    let F : ℂ → ℂ → ℂ := fun z c => (z ^ k)⁻¹ * (f c z - ∑ i ∈ Finset.range k, t c i * z ^ i)
    have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 ∧ ‖z‖ ≤ 1 / 4 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))]
        with z h1 h2
      exact ⟨h1, by simpa using h2⟩
    have hest : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 → ∀ c ∈ D,
        ‖t c k - F z c‖ ≤ 4 * 2 ^ (k + 1) * ‖z‖ := fun z hz0 hz c hc => by
      have h1 := (hasSum_nat_add_iff' (k + 1)).2 (hs c hc z (by linarith))
      have hg : HasSum (fun j : ℕ => 2 * (2 * ‖z‖) ^ (k + 1) * (1 / 2 : ℝ) ^ j)
          (2 * (2 * ‖z‖) ^ (k + 1) * 2) := hasSum_geometric_two.mul_left _
      have h2 := h1.norm_le_of_bounded hg fun j => by
        rw [norm_mul, norm_pow]
        calc ‖t c (j + (k + 1))‖ * ‖z‖ ^ (j + (k + 1))
            ≤ 2 * 2 ^ (j + (k + 1)) * ‖z‖ ^ (j + (k + 1)) :=
              mul_le_mul_of_nonneg_right (hM c hc _) (by positivity)
          _ = 2 * (2 * ‖z‖) ^ (k + 1) * (2 * ‖z‖) ^ j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) j) (by positivity)
      have hzk : z ^ k ≠ 0 := pow_ne_zero _ hz0
      have e : t c k - F z c =
          -((z ^ k)⁻¹ * (f c z - ∑ i ∈ Finset.range (k + 1), t c i * z ^ i)) := by
        simp only [F, Finset.sum_range_succ]; field_simp; ring
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      rw [e, norm_neg, norm_mul, norm_inv, norm_pow]
      calc (‖z‖ ^ k)⁻¹ * _ ≤ (‖z‖ ^ k)⁻¹ * (2 * (2 * ‖z‖) ^ (k + 1) * 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * 2 ^ (k + 1) * ‖z‖ := by rw [mul_pow, pow_succ ‖z‖]; field_simp; ring
    have hu : TendstoUniformlyOn F (fun c => t c k) (𝓝[≠] (0 : ℂ)) D := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hlim : Tendsto (fun z : ℂ => 4 * 2 ^ (k + 1) * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
        have : Continuous (fun z : ℂ => 4 * 2 ^ (k + 1) * ‖z‖) := by fun_prop
        have h := this.tendsto 0
        simp only [norm_zero, mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      filter_upwards [hsmall, hlim.eventually (gt_mem_nhds hε)] with z hz hz2 c hc
      rw [dist_eq_norm]
      exact (hest z hz.1 hz.2 c hc).trans_lt hz2
    refine hu.tendstoLocallyUniformlyOn.differentiableOn ?_ hD
    filter_upwards [hsmall] with z hz
    refine DifferentiableOn.const_mul (DifferentiableOn.sub (hf z (by linarith [hz.2])) ?_) _
    exact DifferentiableOn.fun_sum fun i hi => (ih i (Finset.mem_range.1 hi)).mul_const _

end RUBIN55
