import WidomJulia.Extend
import RUBIN55.Main
import RUBIN55.CapMain

/-! The explicit lower bound for the Chebyshev norms of the Julia curves of `z² + c`, uniform in the
degree. The Faber coefficients are holomorphic in the multiplier `μ` on the whole unit disc, where
the area inequality bounds them, and Schwarz–Pick bounds them from below near `μ = 0`. -/

open Set Filter Polynomial Topology Metric Bornology

namespace WidomJulia

lemma tn_zero (k : ℕ) : tn 0 k = if k = 0 then 1 else 0 := by
  refine (rec_tn 0).unique (b := fun k => if k = 0 then 1 else 0) ⟨by simp, fun k => ?_⟩ k
  have e : PowerSeries.mk (fun k => if k = 0 then (1 : ℂ) else 0) = 1 := by
    ext k; simp [PowerSeries.coeff_one]
  rw [e, one_pow, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · simp [hk]
  · by_cases he : Even k
    · have : k / 2 ≠ 0 := by obtain ⟨r, hr⟩ := he; omega
      simp [hk, he, this]
    · simp [hk, he]

lemma tn_deriv (k : ℕ) (c : ℂ) :
    HasDerivAt (fun c => tn c k) ((derivative (tt k)).eval c) c := (tt k).hasDerivAt c

lemma cmu_deriv : HasDerivAt cmu (1 / 2) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).div_const 2).sub (((hasDerivAt_id (0 : ℂ)).pow 2).div_const 4)
  refine h.congr_deriv ?_
  simp

/-- A form of the Schwarz–Pick lemma: a bounded holomorphic function with a zero at `0` and
derivative of size at least `a` there is at least `|z| (a - |z|)`. -/
lemma schwarz_pick {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {a : ℝ} (h1 : a ≤ ‖deriv f 0‖) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖z‖ * (a - ‖z‖) ≤ ‖f z‖ := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hz0 := norm_nonneg z
  -- the statement for the quotient `g = f / z`, after a shrink
  have hmul : ∀ z, f z = z * dslope f 0 z := fun z => by
    have := sub_smul_dslope f 0 z
    simp only [sub_zero, h0, smul_eq_mul] at this
    exact this.symm
  have hmaps : MapsTo f (ball 0 1) (closedBall (f 0) 1) := fun z hz => by
    rw [h0]; simpa using hb z hz
  have hgd : DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hd
  have hg1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖dslope f 0 z‖ ≤ 1 := fun z hz hz0 => by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hz
    rw [h0, dist_zero_right, dist_zero_right, hmul z, norm_mul, mul_comm, div_one] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.2 hz0)
  have hg : ∀ z ∈ ball (0 : ℂ) 1, ‖dslope f 0 z‖ ≤ 1 := fun z hz => by
    by_cases hz0 : z = 0
    · subst hz0
      have hct : Tendsto (fun z => ‖dslope f 0 z‖) (𝓝[≠] 0) (𝓝 ‖dslope f 0 0‖) :=
        ((hgd.continuousOn.continuousAt (ball_mem_nhds _ one_pos)).norm.tendsto).mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto hct ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
        with y hy hy1 using hg1 y hy1 hy
    · exact hg1 z hz hz0
  have key : ∀ l : ℝ, 0 < l → l < 1 → l * ‖dslope f 0 0‖ - l * ‖dslope f 0 z‖ ≤ ‖z‖ := by
    intro l hl0 hl1
    set g : ℂ → ℂ := fun z => (l : ℂ) * dslope f 0 z with hgdef
    have hln : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
    have hgl : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ < 1 := fun z hz => by
      simp only [hgdef]
      rw [norm_mul, hln]
      nlinarith [hg z hz, norm_nonneg (dslope f 0 z)]
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    set b := g 0 with hbdef
    have hb1 : ‖b‖ < 1 := hgl 0 h00
    have hne : ∀ w : ℂ, ‖w‖ < 1 → 1 - (starRingEnd ℂ) b * w ≠ 0 := fun w hw h => by
      have h2 : (starRingEnd ℂ) b * w = 1 := (sub_eq_zero.1 h).symm
      have h3 : ‖b‖ * ‖w‖ = 1 := by
        rw [← RCLike.norm_conj b, ← norm_mul, h2, norm_one]
      nlinarith [norm_nonneg b, norm_nonneg w]
    have hid : ∀ w : ℂ, ‖1 - (starRingEnd ℂ) b * w‖ ^ 2
        = ‖w - b‖ ^ 2 + (1 - ‖w‖ ^ 2) * (1 - ‖b‖ ^ 2) := fun w => by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]
      ring
    have hhd : DifferentiableOn ℂ (fun z => (g z - b) / (1 - (starRingEnd ℂ) b * g z)) (ball 0 1) := by
      have hgd' : DifferentiableOn ℂ g (ball 0 1) := hgd.const_mul (l : ℂ)
      exact (hgd'.sub_const b).div ((differentiableOn_const _).sub (hgd'.const_mul _))
        fun z hz => hne _ (hgl z hz)
    have hpos : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖b‖ ^ 2) := fun w hw =>
      mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg b])
    have hhm : MapsTo (fun z => (g z - b) / (1 - (starRingEnd ℂ) b * g z)) (ball 0 1)
        (closedBall ((g 0 - b) / (1 - (starRingEnd ℂ) b * g 0)) 1) := fun z hz => by
      rw [mem_closedBall, ← hbdef, sub_self, zero_div, dist_zero_right, norm_div,
        div_le_one (norm_pos_iff.2 (hne _ (hgl z hz)))]
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [hid]; linarith [hpos _ (hgl z hz)]
    have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hhd hhm hz
    rw [← hbdef, sub_self, zero_div, dist_zero_right, dist_zero_right, div_one, one_mul, norm_div,
      div_le_iff₀ (norm_pos_iff.2 (hne _ (hgl z hz)))] at h2
    have h3 : ‖g z - b‖ ^ 2 ≤ ‖z‖ ^ 2 * (‖g z - b‖ ^ 2 + (1 - ‖g z‖ ^ 2) * (1 - ‖b‖ ^ 2)) := by
      rw [← hid, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : ‖b‖ - ‖g z‖ ≤ ‖g z - b‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have e1 : ‖b‖ = l * ‖dslope f 0 0‖ := by
      rw [hbdef]; simp only [hgdef]; rw [norm_mul, hln]
    have e2 : ‖g z‖ = l * ‖dslope f 0 z‖ := by simp only [hgdef]; rw [norm_mul, hln]
    rw [← e1, ← e2]
    by_contra hcon
    push Not at hcon
    set D := ‖g z - b‖
    have hr1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
    have h5 : ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ D ^ 2 * (1 - ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hr1.le
    have h6 : (1 - ‖g z‖ ^ 2) * (1 - ‖b‖ ^ 2) ≤ 1 - ‖b‖ ^ 2 := by
      have : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
      nlinarith [sq_nonneg ‖g z‖]
    have hzb : ‖z‖ < ‖b‖ := by linarith [norm_nonneg (g z)]
    have h7 : D ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 * (1 - ‖b‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖z‖)]
    have hD : ‖z‖ < D := hcon.trans_le h4
    have h8 : ‖z‖ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hD hz0 two_ne_zero
    have h9 : ‖z‖ ^ 2 < ‖b‖ ^ 2 := pow_lt_pow_left₀ hzb hz0 two_ne_zero
    have h10 : ‖z‖ ^ 2 * (1 - ‖b‖ ^ 2) ≤ ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h11 : ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) < D ^ 2 * (1 - ‖z‖ ^ 2) :=
      mul_lt_mul_of_pos_right h8 hr1
    linarith
  have hfin : ‖dslope f 0 0‖ - ‖dslope f 0 z‖ ≤ ‖z‖ := by
    by_contra hcon
    push Not at hcon
    set D := ‖dslope f 0 0‖ - ‖dslope f 0 z‖
    have hD : 0 < D := hz0.trans_lt hcon
    have h2 := key ((‖z‖ / D + 1) / 2) (by positivity)
      (by have := (div_lt_one hD).2 hcon; linarith)
    have h3 : (‖z‖ / D + 1) / 2 * D ≤ ‖z‖ := by
      calc _ = (‖z‖ / D + 1) / 2 * ‖dslope f 0 0‖ - (‖z‖ / D + 1) / 2 * ‖dslope f 0 z‖ := by
            rw [← mul_sub]
        _ ≤ ‖z‖ := h2
    have h4 : (‖z‖ / D + 1) / 2 * D = (‖z‖ + D) / 2 := by field_simp
    linarith
  rw [dslope_same] at hfin
  rw [hmul z, norm_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) hz0

/-- The numbers: `√(n/m) · m/(m+n) ≥ √3/4` when `n ≤ m ≤ 3n`. -/
lemma numbers {n m : ℝ} (hn : 0 < n) (h1 : n ≤ m) (h2 : m ≤ 3 * n) :
    √3 / 4 ≤ √(n / m) * (m * (1 / (m + n))) ∧ 1 / √3 ≤ √(n / m) := by
  have hm : 0 < m := by linarith
  constructor
  · have hy : 0 < m * (1 / (m + n)) := by positivity
    rw [← div_le_iff₀ hy]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hm]
    have e : (√3 / 4 / (m * (1 / (m + n)))) ^ 2 * m = 3 * (m + n) ^ 2 / (16 * m) := by
      have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp; rw [this]; ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ hm]; linarith

/-- The margin `d` in the bound `W_n² ≥ 1 + d²/2`. -/
noncomputable def margin (μ : ℂ) : ℝ := ‖μ‖ * (√3 / 8 - ‖μ‖) / √3

lemma sqrt3_lt : √3 / 8 < 1 / 4 := by
  have : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- For every degree there is a Faber coefficient that is not small. -/
theorem faber_low {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < √3 / 8) {n : ℕ} (hn : 1 ≤ n) {ψ : ℂ → ℂ}
    (hψ : Near (cmu μ) 1 ψ) :
    ∃ (m : ℕ) (F : ℂ[X]) (B : ℕ → ℂ), n ≤ m ∧
      (∀ w : ℂ, 1 < ‖w‖ → HasSum (fun k : ℕ => B k * w⁻¹ ^ (k + 1)) (F.eval (ψ w) - w ^ m)) ∧
      margin μ ≤ (n : ℝ) / m * ‖B (n - 1)‖ := by
  obtain ⟨j, m, hmn, hnm, hm3⟩ := RUBIN55.exists_partner hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  have htd : ∀ k, DifferentiableOn ℂ (fun c => tn c k) univ := fun k c _ =>
    (tn_deriv k c).differentiableAt.differentiableWithinAt
  obtain ⟨a, had, -, ha⟩ := RUBIN55.triangular (D := (univ : Set ℂ)) (U := RUBIN55.U tn)
    (fun i l => by
      unfold RUBIN55.U; split_ifs
      · exact RUBIN55.T_diff htd _ _
      · exact differentiableOn_const _)
    (fun i c _ => by simp [RUBIN55.U, RUBIN55.T_lead (t := tn) (c := c) (rec_tn c).1])
    (fun i l hil c => by simp [RUBIN55.U, hil.not_ge]) m
  have hexp : ∀ (c : ℂ) (ψ : ℂ → ℂ), Near c 1 ψ → ∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun k => RUBIN55.Bc tn a m k c * w⁻¹ ^ (k + 1))
        ((∑ i ∈ Finset.range (m + 1), Polynomial.C (a i c) * Polynomial.X ^ i).eval (ψ w)
          - w ^ m) := fun c ψ h w hw =>
    RUBIN55.faber_expand (fun z hz => h.hasSum (by simpa using hz))
      (fun l => ha c (mem_univ c) l (m + 1) (Nat.lt_succ_self m)) hw
  refine ⟨m, _, fun k => RUBIN55.Bc tn a m k (cmu μ), hnm, hexp _ ψ hψ, ?_⟩
  have hn0 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hnm' : ((q + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hnm
  have hm0 : (0 : ℝ) < m := hn0.trans_le hnm'
  obtain ⟨hnum1, hnum2⟩ := numbers hn0 hnm' (by exact_mod_cast hm3)
  set y : ℝ := √(((q + 1 : ℕ) : ℝ) / m) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y * y = ((q + 1 : ℕ) : ℝ) / m := Real.mul_self_sqrt (by positivity)
  have hyn : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
  -- the area inequality bounds the coefficient for every multiplier in the unit disc
  have hbd : ∀ ν ∈ ball (0 : ℂ) 1, ‖(y : ℂ) * RUBIN55.Bc tn a m q (cmu ν)‖ ≤ 1 := fun ν hν => by
    have hν1 : ‖ν‖ < 1 := by simpa using hν
    have h := near_psi (cmu_norm hν1) (zero_mem_filled hν1)
    have h1 := RUBIN55.coefIneq (psi (cmu ν)) _ m (fun k => RUBIN55.Bc tn a m k (cmu ν)) h.diff
      h.inj h.lim (hexp _ _ h) (q + 1)
    have h2 := (Finset.single_le_sum
      (f := fun k : ℕ => ((k : ℝ) + 1) * ‖RUBIN55.Bc tn a m k (cmu ν)‖ ^ 2)
      (fun k _ => by positivity) (Finset.self_mem_range_succ q)).trans h1
    rw [norm_mul, hyn]
    refine (sq_le_one_iff₀ (by positivity)).1 ?_
    have e : (y * ‖RUBIN55.Bc tn a m q (cmu ν)‖) ^ 2
        = ((q : ℝ) + 1) * ‖RUBIN55.Bc tn a m q (cmu ν)‖ ^ 2 / m := by
      rw [mul_pow, sq y, hy2]; push_cast; ring
    rw [e]
    exact (div_le_one hm0).2 h2
  have hfo := RUBIN55.first_order one_pos tn_zero (fun k => tn_deriv k 0)
    fun c _ k => (rec_tn c).2 k
  obtain ⟨hB0, hB1⟩ := RUBIN55.Bc_zero (a := a) (m := m) one_pos tn_zero (fun k => tn_deriv k 0)
    (fun i => (had i).mono (subset_univ _))
    (fun l => ha 0 (mem_univ 0) l (m + 1) (Nat.lt_succ_self m)) q
  have hc0 : cmu 0 = 0 := by simp [cmu]
  have hBd : Differentiable ℂ (RUBIN55.Bc tn a m q) := by
    rw [← differentiableOn_univ]
    exact DifferentiableOn.fun_sum fun i _ => (had i).mul (RUBIN55.T_diff htd i _)
  have hcd : Differentiable ℂ cmu := by unfold cmu; fun_prop
  have hB2 : HasDerivAt (fun ν => RUBIN55.Bc tn a m q (cmu ν))
      (m * (derivative (tt (m + (q + 1)))).eval 0 * (1 / 2)) 0 := by
    have h9 : HasDerivAt (RUBIN55.Bc tn a m q) (m * (derivative (tt (m + (q + 1)))).eval 0)
        (cmu 0) := by rw [hc0]; exact hB1
    exact h9.comp (0 : ℂ) cmu_deriv
  have hder : √3 / 8 ≤ ‖deriv (fun ν => (y : ℂ) * RUBIN55.Bc tn a m q (cmu ν)) 0‖ := by
    have hfo' := hfo j
    rw [← hmn] at hfo'
    rw [(hB2.const_mul (y : ℂ)).deriv, hfo', norm_mul, norm_mul, norm_mul, hyn, norm_neg, norm_div,
      norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
    have e : (2 : ℝ) ^ (j + 1) = m + ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hmn.symm
    rw [e]; linarith
  have hμ1 : μ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [sqrt3_lt]
  have hlow := schwarz_pick ((hBd.comp hcd).const_mul (y : ℂ)).differentiableOn
    (by simp [hc0, hB0]) hbd hder hμ1
  rw [norm_mul, hyn] at hlow
  have h3 : 0 < √3 := by positivity
  have hfin : margin μ ≤ y * (y * ‖RUBIN55.Bc tn a m q (cmu μ)‖) := by
    calc margin μ = 1 / √3 * (‖μ‖ * (√3 / 8 - ‖μ‖)) := by rw [margin]; ring
      _ ≤ _ := mul_le_mul hnum2 hlow (mul_nonneg h0.le (by linarith)) hy0
  rw [← mul_assoc, hy2] at hfin
  simpa using hfin

lemma margin_pos {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < √3 / 8) : 0 < margin μ :=
  div_pos (mul_pos h0 (by linarith)) (by positivity)

lemma margin_sq (μ : ℂ) : margin μ ^ 2 / 2 = ‖μ‖ ^ 2 / 6 * (√3 / 8 - ‖μ‖) ^ 2 := by
  rw [margin, div_pow, Real.sq_sqrt (by norm_num)]; ring

lemma cmu_small {μ : ℂ} (h1 : ‖μ‖ < √3 / 8) : ‖cmu μ‖ < 1 ^ 2 / 4 := by
  have h : ‖cmu μ‖ ≤ ‖μ / 2‖ + ‖μ ^ 2 / 4‖ := norm_sub_le _ _
  rw [norm_div, norm_div, norm_pow] at h
  norm_num at h ⊢
  nlinarith [norm_nonneg μ, sqrt3_lt]

/-- The exterior map conjugates `z² + c` to the square, in the sense of `Boett`. -/
lemma Near.boett {c : ℂ} {ψ : ℂ → ℂ} (h : Near c 1 ψ) : Boett (quad c) 2 ψ where
  two := le_rfl
  eq := fun w hw => by rw [quad_eval, h.eq w hw]
  diff := h.diff
  inj := h.inj
  lim := h.lim
  fiber := fun z w hw hz => by
    obtain ⟨v, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
    have hv : 1 < ‖v‖ := by
      rw [norm_pow] at hw; exact (one_lt_pow_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hw
    have hv' : 1 < ‖-v‖ := by rwa [norm_neg]
    have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [quad_eval, h.eq v hv] at hz
    have h2 : ψ (-v) ^ 2 = ψ v ^ 2 := by
      have := h.eq (-v) hv'
      rw [neg_sq, h.eq v hv] at this
      exact (add_right_cancel this).symm
    have h3 : ψ (-v) = -ψ v := (sq_eq_sq_iff_eq_or_eq_neg.1 h2).resolve_left fun e =>
      hv0 (self_eq_neg.1 (h.inj hv hv' e.symm))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel hz) with e | e
    · exact ⟨v, hv, e.symm⟩
    · exact ⟨-v, hv', by rw [h3, e]⟩

/-- **The quadratic case.** For `c = μ/2 - μ²/4` with `0 < |μ| < √3/8` the Julia set of `z² + c` is a
Jordan curve of logarithmic capacity `1`, and
`W_n² ≥ 1 + (|μ|²/6) (√3/8 - |μ|)²` for every `n ≥ 1`. -/
theorem quadratic {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < √3 / 8) :
    (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = julia (quad (cmu μ))) ∧
    logCap (julia (quad (cmu μ))) = 1 ∧
    ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (1 + ‖μ‖ ^ 2 / 6 * (√3 / 8 - ‖μ‖) ^ 2)
      ≤ widom n (julia (quad (cmu μ))) ^ 2 := by
  obtain ⟨K, ψ, hf, hb, hc, hd, hi⟩ := exists_curve (c := cmu μ) le_rfl (cmu_small h1)
  have hN : Near (cmu μ) 1 ψ := by
    refine ⟨le_rfl, fun w hw => hf w hw.le, hd,
      hi.mono fun w (hw : 1 < ‖w‖) => show 1 ≤ ‖w‖ from hw.le, ?_⟩
    have h3 : Tendsto (fun w : ℂ => K / ‖w‖) (cobounded ℂ) (𝓝 0) :=
      tendsto_norm_cobounded_atTop.const_div_atTop _
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with w hw using hb w hw
  have hB := hN.boett
  have hJ : julia (quad (cmu μ)) = ψ '' {w | ‖w‖ = 1} :=
    hB.julia_eq_image hc fun w hw => by rw [quad_eval, hf w hw]
  have hcap : RUBIN55.cap (ψ '' {w | ‖w‖ = 1}) = 1 := RUBIN55.capOne _ K ψ hf hb hc hd hi
  have hbdd : IsBounded (ψ '' {w | ‖w‖ = 1}) := by
    refine (IsCompact.image_of_continuousOn ?_ (hc.mono fun w (hw : ‖w‖ = 1) => hw.ge)).isBounded
    have e : {w : ℂ | ‖w‖ = 1} = Metric.sphere (0 : ℂ) 1 := by ext; simp
    change IsCompact {w : ℂ | ‖w‖ = 1}
    rw [e]; exact isCompact_sphere (0 : ℂ) 1
  have hlc : logCap (ψ '' {w | ‖w‖ = 1}) = 1 := by rw [← cap_eq_logCap hbdd, hcap]
  rw [hJ]
  refine ⟨⟨fun z => ψ z, hc.comp_continuous continuous_subtype_val fun z => (Circle.norm_coe z).ge,
    fun x y hxy => Subtype.ext (hi (Circle.norm_coe x).ge (Circle.norm_coe y).ge hxy), ?_⟩, hlc,
    fun n hn => ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, Circle.norm_coe z, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
  · obtain ⟨m, F, B, hnm, hB, hdB⟩ := faber_low h0 h1 hn hN
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    have hw : ENNReal.ofReal √(1 + margin μ ^ 2 / 2) ≤ widom (q + 1) (ψ '' {w | ‖w‖ = 1}) := by
      rw [widom, hlc, one_pow, div_one]
      refine le_iInf₂ fun T hT => le_iInf fun hq => ?_
      set S := ⨆ z ∈ ψ '' {w | ‖w‖ = 1}, ‖T.eval z‖ₑ with hS
      by_cases htop : S = ⊤
      · rw [htop]; exact le_top
      · refine ENNReal.ofReal_le_of_le_toReal ?_
        refine RUBIN55.sup_lower hb hc hd hi hT hq hB hnm (margin_pos h0 h1) (by simpa using hdB)
          fun w hw => ?_
        have h1 : ‖T.eval (ψ w)‖ₑ ≤ S :=
          le_iSup₂_of_le (f := fun z (_ : z ∈ ψ '' {w | ‖w‖ = 1}) => ‖T.eval z‖ₑ)
            (ψ w) ⟨w, hw, rfl⟩ le_rfl
        simpa using ENNReal.toReal_mono htop h1
    rw [← margin_sq]
    have h2 := pow_le_pow_left' hw 2
    rwa [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)] at h2

end WidomJulia

#print axioms WidomJulia.quadratic
