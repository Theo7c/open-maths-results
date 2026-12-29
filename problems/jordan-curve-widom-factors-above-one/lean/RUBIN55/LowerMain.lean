import RUBIN55.BridgeMain
import RUBIN55.FirstOrder
import RUBIN55.Expand

/-! Fifth step, assembled: `CoefLower`. A step towards Problem 5.5, not a proof of it.
See PROBE.md. -/

open Set Filter Topology Metric Bornology

namespace RUBIN55

/-- For `n ≥ 1` there are `j` and `m` with `m + n = 2^(j+1)` and `n ≤ m ≤ 3n`. -/
lemma exists_partner {n : ℕ} (hn : 1 ≤ n) :
    ∃ j m : ℕ, m + n = 2 ^ (j + 1) ∧ n ≤ m ∧ m ≤ 3 * n := by
  obtain ⟨i, h1, h2⟩ := exists_nat_pow_near hn (by norm_num : 1 < 2)
  have e : 2 ^ (i + 1 + 1) = 4 * 2 ^ i := by ring
  have e' : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
  exact ⟨i + 1, 2 ^ (i + 1 + 1) - n, by omega, by omega, by omega⟩

/-- Coefficient `k + 1` of the Faber polynomial of degree `m`, as a function of `c`. -/
noncomputable def Bc (t : ℂ → ℕ → ℂ) (a : ℕ → ℂ → ℂ) (m k : ℕ) (c : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), a i c * T t i (i + (k + 1)) c

/-- Value and derivative at `c = 0`. -/
lemma Bc_zero {ρ : ℝ} (hρ : 0 < ρ) {t : ℂ → ℕ → ℂ} {s : ℕ → ℂ} {a : ℕ → ℂ → ℂ} {m : ℕ}
    (h : ∀ k, t 0 k = if k = 0 then 1 else 0)
    (ht : ∀ k, HasDerivAt (fun c => t c k) (s k) 0)
    (had : ∀ i, DifferentiableOn ℂ (a i) (ball 0 ρ))
    (ha : ∀ l, ∑ i ∈ Finset.range (m + 1), a i 0 * U t i l 0 = if l = m then 1 else 0) (k : ℕ) :
    Bc t a m k 0 = 0 ∧ HasDerivAt (Bc t a m k) (m * s (m + (k + 1))) 0 := by
  have ha0 : ∀ l ∈ Finset.range (m + 1), a l 0 = if l = m then 1 else 0 := fun l hl => by
    rw [← ha l, Finset.sum_eq_single l]
    · simp [U, T_at_zero h]
    · intro i _ hi
      by_cases hli : l ≤ i
      · have : i - l ≠ 0 := by omega
        simp [U, T_at_zero h, this]
      · simp [U, hli]
    · exact fun h => absurd hl h
  have hT0 : ∀ i, T t i (i + (k + 1)) 0 = 0 := fun i => by
    rw [T_at_zero h]; simp
  refine ⟨by simp [Bc, hT0], ?_⟩
  have h1 := HasDerivAt.fun_sum (u := Finset.range (m + 1)) fun i _ =>
    (((had i).differentiableAt (ball_mem_nhds 0 hρ)).hasDerivAt).mul
      (T_deriv h ht i (i + (k + 1)))
  refine h1.congr_deriv ?_
  have : ∀ i ∈ Finset.range (m + 1), deriv (a i) 0 * T t i (i + (k + 1)) 0
      + a i 0 * (i * s (i + (k + 1))) = if i = m then i * s (i + (k + 1)) else 0 := fun i hi => by
    rw [hT0, ha0 i hi]; split_ifs <;> simp
  rw [Finset.sum_congr rfl this]; simp

/-- The numbers: `√(n/m) · m/(m+n) ≥ 1/4` when `n ≤ m ≤ 3n`. -/
lemma numbers {n m : ℝ} (hn : 0 < n) (h1 : n ≤ m) (h2 : m ≤ 3 * n) :
    1 / 4 ≤ √(n / m) * (m * (1 / (m + n))) ∧ 1 / 2 ≤ √(n / m) := by
  have hm : 0 < m := by linarith
  constructor
  · have hy : 0 < m * (1 / (m + n)) := by positivity
    rw [← div_le_iff₀ hy]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hm]
    have e : (1 / 4 / (m * (1 / (m + n)))) ^ 2 * m = (m + n) ^ 2 / (16 * m) := by
      field_simp; norm_num
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hn.le (sub_nonneg.2 h1), mul_nonneg hm.le (sub_nonneg.2 h2)]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hm]; linarith

theorem coefLower : CoefLower := by
  intro ρ K ψ hρ hK hKρ h hh
  have hKc : ∀ c ∈ ball (0 : ℂ) ρ, K * ‖c‖ ≤ 1 := fun c hc => by
    have : ‖c‖ < ρ := by simpa using hc
    nlinarith
  let t : ℂ → ℕ → ℂ := fun c k => tc (ψ c) k
  have hs : ∀ c ∈ ball (0 : ℂ) ρ, ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun k => t c k * z ^ k) (HH (ψ c) z) := fun c hc z hz =>
    tc_hasSum (h c hc).2.1 (h c hc).2.2.2.1 hz
  have htd : ∀ k, DifferentiableOn ℂ (fun c => t c k) (ball 0 ρ) :=
    coef_diff isOpen_ball (f := fun c z => HH (ψ c) z) hs (fun z hz => by
      by_cases h0 : z = 0
      · simp only [HH, h0, ite_true]; exact differentiableOn_const _
      · simp only [HH, h0, ite_false]
        exact (hh _ (one_lt_inv_norm h0 hz).le).const_mul z)
      fun c hc k => tc_bound (hKc c hc) (h c hc).2.1 (h c hc).2.2.2.1 k
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have ht0 : ∀ k, t 0 k = if k = 0 then 1 else 0 := by
    refine coef_unique (f := fun _ => 1) (fun z hz => ?_) (fun z _ => ?_)
    · have h1 := hs 0 h0ρ z hz
      have h2 := HH_sub (h 0 h0ρ).2.1 hz
      rw [norm_zero, mul_zero, zero_mul] at h2
      rwa [sub_eq_zero.1 (norm_le_zero_iff.1 h2)] at h1
    · convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 2 with k
      by_cases hk : k = 0 <;> simp [hk]
  have ht : ∀ k, HasDerivAt (fun c => t c k) (deriv (fun c => t c k) 0) 0 := fun k =>
    ((htd k).differentiableAt (ball_mem_nhds 0 hρ)).hasDerivAt
  have hfo := first_order hρ ht0 ht fun c hc => T_two (h c hc).1 (hs c hc)
  -- the point `c` and the constant `d`
  let x : ℝ := min (ρ / 2) (ρ ^ 2 / 16)
  have hx : 0 < x := lt_min (by positivity) (by positivity)
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hxρ : (x : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hxn]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨x, hxρ, x / 16, by positivity, fun n hn => ?_⟩
  obtain ⟨j, m, hmn, hnm, hm3⟩ := exists_partner hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, had, -, ha⟩ := triangular (D := ball (0 : ℂ) ρ) (U := U t)
    (fun i l => by
      unfold U; split_ifs
      · exact T_diff htd _ _
      · exact differentiableOn_const _)
    (fun i c _ => by simp [U, T_lead (t := t) (c := c) tc_zero])
    (fun i l hil c => by simp [U, hil.not_ge]) m
  have hexp : ∀ c ∈ ball (0 : ℂ) ρ, ∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun k => Bc t a m k c * w⁻¹ ^ (k + 1))
        ((∑ i ∈ Finset.range (m + 1), Polynomial.C (a i c) * Polynomial.X ^ i).eval (ψ c w)
          - w ^ m) := fun c hc w hw =>
    faber_expand (hs c hc) (fun l => ha c hc l (m + 1) (Nat.lt_succ_self m)) hw
  refine ⟨m, _, fun k => Bc t a m k x, hnm, hexp x hxρ, ?_⟩
  have hn0 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hnm' : ((q + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hnm
  have hm0 : (0 : ℝ) < m := hn0.trans_le hnm'
  obtain ⟨hnum1, hnum2⟩ := numbers hn0 hnm' (by exact_mod_cast hm3)
  set y : ℝ := √(((q + 1 : ℕ) : ℝ) / m) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y * y = ((q + 1 : ℕ) : ℝ) / m := Real.mul_self_sqrt (by positivity)
  have hyn : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
  -- the area inequality bounds the coefficient
  have hbd : ∀ c ∈ ball (0 : ℂ) ρ, ‖(y : ℂ) * Bc t a m q c‖ ≤ 1 := fun c hc => by
    obtain ⟨-, hb, -, hd, hi⟩ := h c hc
    have hlim : Tendsto (fun w => ψ c w - w) (cobounded ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ => K * ‖c‖ / ‖w‖) (cobounded ℂ) (𝓝 0) :=
        tendsto_norm_cobounded_atTop.const_div_atTop _
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with w hw using hb w hw
    have h1 := coefIneq (ψ c) _ m (fun k => Bc t a m k c) hd
      (hi.mono fun w (hw : 1 < ‖w‖) => show 1 ≤ ‖w‖ from hw.le) hlim (hexp c hc) (q + 1)
    have h2 := (Finset.single_le_sum
      (f := fun k : ℕ => ((k : ℝ) + 1) * ‖Bc t a m k c‖ ^ 2) (fun k _ => by positivity)
      (Finset.self_mem_range_succ q)).trans h1
    rw [norm_mul, hyn]
    refine (sq_le_one_iff₀ (by positivity)).1 ?_
    have e : (y * ‖Bc t a m q c‖) ^ 2 = ((q : ℝ) + 1) * ‖Bc t a m q c‖ ^ 2 / m := by
      rw [mul_pow, sq y, hy2]; push_cast; ring
    rw [e]
    exact (div_le_one hm0).2 h2
  obtain ⟨hB0, hB1⟩ := Bc_zero hρ ht0 ht had
    (fun l => ha 0 h0ρ l (m + 1) (Nat.lt_succ_self m)) q
  have hBd : DifferentiableOn ℂ (Bc t a m q) (ball 0 ρ) :=
    DifferentiableOn.fun_sum fun i _ => (had i).mul (T_diff htd i _)
  have hder : 1 / 4 ≤ ‖deriv (fun c => (y : ℂ) * Bc t a m q c) 0‖ := by
    rw [(hB1.const_mul (y : ℂ)).deriv, hmn, hfo j, norm_mul, norm_mul, hyn, norm_neg, norm_div,
      norm_one, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
    have e : (2 : ℝ) ^ (j + 1) = m + ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hmn.symm
    rw [e]; exact hnum1
  have hlow := schwarz_low hρ (hBd.const_mul (y : ℂ)) (by simp [hB0]) hbd hder hxρ
    (by rw [hxn]; exact min_le_right _ _)
  rw [hxn, norm_mul, hyn] at hlow
  have hfin : x / 16 ≤ y * (y * ‖Bc t a m q x‖) := by
    calc x / 16 = 1 / 2 * (x / 8) := by ring
      _ ≤ y * (y * ‖Bc t a m q x‖) := mul_le_mul hnum2 hlow (by positivity) hy0
  rw [← mul_assoc, hy2] at hfin
  simpa using hfin

end RUBIN55

#print axioms RUBIN55.coefLower
