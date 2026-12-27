/-
Step M4 of `uniform-power-rate.md` (G7), arithmetic part: the limits of `tr A^s/d` and
`‖A^s‖_F²/d` for a fixed power `s`, and the strict inequality between them for every `s ≥ 2`.
The paper bounds each coefficient `c_k ≤ e^{e-2}` and uses Stirling and a Bessel integral; here
the partial sums of the `c_k` are bounded (`renU K ≤ 2K+1`) and Poisson weights are compared
term by term. No probability in this file.
-/
import Mathlib

set_option autoImplicit false

namespace B301

open Finset

/-! ### The renewal function `U(K) = Σ_j (-1)^j (K-j)^j e^{K-j}/j!` -/

/-- `U(K+τ)` for `0 ≤ τ ≤ 1`. -/
noncomputable def renPhi (K : ℕ) (τ : ℝ) : ℝ :=
  ∑ j ∈ range (K + 1), (-1) ^ j * ((K + τ - j) ^ j / j.factorial * Real.exp (K + τ - j))

/-- `U(K)`, the `K`-th coefficient of `1/(1 - w e^{1-w})`. -/
noncomputable def renU (K : ℕ) : ℝ := renPhi K 0

lemma renPhi_zero (τ : ℝ) : renPhi 0 τ = Real.exp τ := by simp [renPhi]

lemma renPhi_succ_zero (K : ℕ) : renPhi (K + 1) 0 = renPhi K 1 := by
  rw [renPhi, sum_range_succ, renPhi]
  simp only [Nat.cast_add, Nat.cast_one, add_zero, sub_self]
  rw [zero_pow (Nat.succ_ne_zero K)]
  simp

lemma renPhi_continuous (K : ℕ) : Continuous (renPhi K) := by
  unfold renPhi; fun_prop

lemma renPhi_hasDerivAt (K : ℕ) (τ : ℝ) :
    HasDerivAt (renPhi (K + 1)) (renPhi (K + 1) τ - renPhi K τ) τ := by
  have h1 : ∀ j ∈ range (K + 1 + 1), HasDerivAt
      (fun τ : ℝ => (-1 : ℝ) ^ j * ((((K + 1 : ℕ) : ℝ) + τ - j) ^ j / j.factorial
        * Real.exp (((K + 1 : ℕ) : ℝ) + τ - j)))
      ((-1 : ℝ) ^ j * ((j * (((K + 1 : ℕ) : ℝ) + τ - j) ^ (j - 1) / j.factorial)
        * Real.exp (((K + 1 : ℕ) : ℝ) + τ - j))
        + (-1 : ℝ) ^ j * ((((K + 1 : ℕ) : ℝ) + τ - j) ^ j / j.factorial
        * Real.exp (((K + 1 : ℕ) : ℝ) + τ - j))) τ := by
    intro j _
    have h0 : HasDerivAt (fun τ : ℝ => ((K + 1 : ℕ) : ℝ) + τ - j) 1 τ :=
      ((hasDerivAt_id τ).const_add _).sub_const _
    have := (((h0.pow j).div_const (j.factorial : ℝ)).mul h0.exp).const_mul ((-1 : ℝ) ^ j)
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  have h2 := HasDerivAt.fun_sum h1
  refine h2.congr_deriv ?_
  rw [sum_add_distrib]
  have e : ∑ j ∈ range (K + 1 + 1), (-1 : ℝ) ^ j * ((j * (((K + 1 : ℕ) : ℝ) + τ - j) ^ (j - 1)
      / j.factorial) * Real.exp (((K + 1 : ℕ) : ℝ) + τ - j)) = - renPhi K τ := by
    rw [sum_range_succ', renPhi, ← sum_neg_distrib]
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero]
    refine sum_congr rfl fun j _ => ?_
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    rw [show (K : ℝ) + 1 + τ - (j + 1) = K + τ - j by ring]
    field_simp
    ring
  rw [e]
  simp only [renPhi]
  ring

/-- The conserved quantity: `U(t) = 1 + ∫_{t-1}^t U`. -/
lemma renPhi_conserve (K : ℕ) : ∀ τ : ℝ,
    renPhi (K + 1) τ = 1 + (∫ x in (0 : ℝ)..τ, renPhi (K + 1) x) + ∫ x in τ..1, renPhi K x := by
  -- value at `τ = 1` of the previous function
  have step : ∀ K : ℕ, renPhi K 1 = 1 + ∫ x in (0 : ℝ)..1, renPhi K x → ∀ τ : ℝ,
      renPhi (K + 1) τ = 1 + (∫ x in (0 : ℝ)..τ, renPhi (K + 1) x) + ∫ x in τ..1, renPhi K x := by
    intro K h τ
    have hd : ∀ x, HasDerivAt (fun τ => renPhi (K + 1) τ - (∫ x in (0 : ℝ)..τ, renPhi (K + 1) x)
        - ∫ x in τ..1, renPhi K x) 0 x := by
      intro x
      have h1 := intervalIntegral.integral_hasDerivAt_right
        ((renPhi_continuous (K + 1)).intervalIntegrable 0 x)
        ((renPhi_continuous (K + 1)).stronglyMeasurableAtFilter _ _)
        (renPhi_continuous (K + 1)).continuousAt
      have h2 := intervalIntegral.integral_hasDerivAt_left
        ((renPhi_continuous K).intervalIntegrable x 1)
        ((renPhi_continuous K).stronglyMeasurableAtFilter _ _)
        (renPhi_continuous K).continuousAt
      exact (((renPhi_hasDerivAt K x).sub h1).sub h2).congr_deriv (by ring)
    have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) τ 0
    simp only [intervalIntegral.integral_same, renPhi_succ_zero, h] at hc
    linarith
  have h1 : ∀ K : ℕ, renPhi K 1 = 1 + ∫ x in (0 : ℝ)..1, renPhi K x := by
    intro K
    induction K with
    | zero => simp [renPhi_zero, integral_exp]
    | succ K ih => simpa using step K ih 1
  exact step K (h1 K)

/-- `U(t) ≤ 2t + 1`. -/
lemma renPhi_le (K : ℕ) : ∀ τ ∈ Set.Icc (0 : ℝ) 1, renPhi K τ ≤ 2 * (K + τ) + 1 := by
  induction K with
  | zero =>
    intro τ hτ
    have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at this
    rw [renPhi_zero]
    push_cast
    nlinarith [Real.exp_one_lt_d9, hτ.1]
  | succ K ih =>
    set F : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..τ, renPhi (K + 1) x with hF
    set G : ℝ → ℝ := fun τ => F τ - (2 * K + 3) * τ - τ ^ 2 with hG
    have hF' : ∀ x, HasDerivAt F (renPhi (K + 1) x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right
        ((renPhi_continuous (K + 1)).intervalIntegrable 0 x)
        ((renPhi_continuous (K + 1)).stronglyMeasurableAtFilter _ _)
        (renPhi_continuous (K + 1)).continuousAt
    have hG' : ∀ x, HasDerivAt G (renPhi (K + 1) x - (2 * K + 3) - 2 * x) x := fun x => by
      refine (((hF' x).sub ((hasDerivAt_id x).const_mul (2 * (K : ℝ) + 3))).sub
        ((hasDerivAt_id x).pow 2)).congr_deriv ?_
      simp
    have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, renPhi (K + 1) x - (2 * K + 3) - 2 * x ≤ G x := by
      intro x hx
      have h1 : ∫ y in x..1, renPhi K y ≤ ∫ y in x..1, (2 * ((K : ℝ) + y) + 1) :=
        intervalIntegral.integral_mono_on hx.2 ((renPhi_continuous K).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun y : ℝ => 2 * ((K : ℝ) + y) + 1).intervalIntegrable _ _)
          fun y hy => ih y ⟨hx.1.trans hy.1, hy.2⟩
      have h2 : ∫ y in x..1, (2 * ((K : ℝ) + y) + 1) = (2 * K + 1) * (1 - x) + (1 - x ^ 2) := by
        have : ∀ y ∈ Set.uIcc x 1, HasDerivAt (fun y : ℝ => (2 * (K : ℝ) + 1) * y + y ^ 2)
            (2 * ((K : ℝ) + y) + 1) y := fun y _ => by
          refine (((hasDerivAt_id y).const_mul (2 * (K : ℝ) + 1)).add
            ((hasDerivAt_id y).pow 2)).congr_deriv ?_
          simp; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this
          ((by fun_prop : Continuous fun y : ℝ => 2 * ((K : ℝ) + y) + 1).intervalIntegrable _ _)]
        ring
      have h3 := renPhi_conserve K x
      simp only [hG, hF]
      rw [h3]
      nlinarith
    have hE : ∀ x, HasDerivAt (fun x => G x * Real.exp (-x))
        ((renPhi (K + 1) x - (2 * K + 3) - 2 * x) * Real.exp (-x)
          + G x * (Real.exp (-x) * (-1))) x := fun x => (hG' x).mul (hasDerivAt_neg x).exp
    have hanti : AntitoneOn (fun x => G x * Real.exp (-x)) (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun x _ => (hE x).continuousAt.continuousWithinAt)
        (fun x _ => (hE x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hE x).deriv]
      have := mul_le_mul_of_nonneg_right (hle x ⟨hx.1.le, hx.2.le⟩) (Real.exp_pos (-x)).le
      linarith
    intro τ hτ
    have h0 := hanti ⟨le_rfl, zero_le_one⟩ hτ hτ.1
    simp only [hG, hF, intervalIntegral.integral_same] at h0
    have hG0 : G τ ≤ 0 := by
      by_contra hn
      have := mul_pos (not_le.1 hn) (Real.exp_pos (-τ))
      simp only [hG, hF] at this
      norm_num at h0
      linarith
    have := hle τ hτ
    push_cast
    linarith

lemma renU_zero : renU 0 = 1 := by simp [renU, renPhi_zero]

lemma renU_le (K : ℕ) : renU K ≤ 2 * K + 1 := by
  have := renPhi_le K 0 ⟨le_rfl, zero_le_one⟩
  simpa [renU] using this

/-- The coefficients `c_k` of `(1-w)/(1 - w e^{1-w})`. -/
noncomputable def limC : ℕ → ℝ
  | 0 => 1
  | k + 1 => renU (k + 1) - renU k

lemma sum_limC (K : ℕ) : ∑ k ∈ range (K + 1), limC k = renU K := by
  induction K with
  | zero => simp [limC, renU_zero]
  | succ K ih => rw [sum_range_succ, ih, limC]; ring

/-! ### The limits and the strict gap -/

/-- Poisson weight `π_s(j) = e^{-s} s^j/j!`. -/
noncomputable def poi (s j : ℕ) : ℝ := Real.exp (-s) * s ^ j / j.factorial

/-- `α_s`, the limit of `tr A^s/d`. -/
noncomputable def limA (s : ℕ) : ℝ := poi s s

/-- `β_s`, the limit of `‖A^s‖_F²/d`. -/
noncomputable def limB (s : ℕ) : ℝ := ∑ k ∈ range (s + 1), limC k * poi s (s - k) ^ 2

lemma poi_pos {s : ℕ} (hs : 0 < s) (j : ℕ) : 0 < poi s j := by
  unfold poi; positivity

/-- Abel summation against a decreasing sequence. -/
lemma abel_bound (r : ℕ → ℝ) (n : ℕ) (hr : ∀ k < n, r (k + 1) ≤ r k) (hn : 0 ≤ r n) :
    ∑ k ∈ range (n + 1), limC k * r k ≤ r 0 + 2 * ∑ k ∈ range n, r (k + 1) := by
  have key : ∀ n : ℕ, (∀ k < n, r (k + 1) ≤ r k) →
      ∑ k ∈ range (n + 1), limC k * r k
        ≤ r 0 + 2 * ∑ k ∈ range n, r (k + 1) + (renU n - (2 * n + 1)) * r n := by
    intro n
    induction n with
    | zero => intro _; simp [limC, renU_zero]
    | succ n ih =>
      intro h
      have h1 := ih fun k hk => h k (by omega)
      rw [sum_range_succ, sum_range_succ (fun k => r (k + 1))]
      have h2 := mul_nonneg (sub_nonneg.2 (renU_le n)) (sub_nonneg.2 (h n (by omega)))
      have e : limC (n + 1) = renU (n + 1) - renU n := rfl
      rw [e]
      push_cast
      linarith
  have h1 := key n hr
  have h2 := mul_nonneg (sub_nonneg.2 (renU_le n)) hn
  linarith

/-- `ρ_k = π_s(s-k)/π_s(s) = Π_{l<k} (1 - l/s)`. -/
noncomputable def rhoD (s k : ℕ) : ℝ := ∏ l ∈ range k, (1 - (l : ℝ) / s)

/-- `ρ'_k = π_s(s+k)/π_s(s) = Π_{1≤l≤k} (1 + l/s)⁻¹`. -/
noncomputable def rhoU (s k : ℕ) : ℝ := ∏ l ∈ range k, (1 + ((l : ℝ) + 1) / s)⁻¹

lemma poi_down {s : ℕ} (hs : 0 < s) {k : ℕ} (hk : k ≤ s) :
    poi s (s - k) = poi s s * rhoD s k := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp [rhoD]
  | succ k ih =>
    rw [rhoD, prod_range_succ, ← mul_assoc, ← rhoD, ← ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, s - k = m + 1 := ⟨s - k - 1, by omega⟩
    have hm' : (s : ℝ) - k = m + 1 := by
      rw [← Nat.cast_sub (by omega), hm]; push_cast; ring
    rw [show s - (k + 1) = m by omega, hm, poi, poi, Nat.factorial_succ]
    have : (1 : ℝ) - k / s = (m + 1) / s := by rw [← hm']; field_simp
    rw [this]
    push_cast
    field_simp
    ring

lemma poi_up {s : ℕ} (hs : 0 < s) (k : ℕ) : poi s (s + k) = poi s s * rhoU s k := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp [rhoU]
  | succ k ih =>
    rw [rhoU, prod_range_succ, ← mul_assoc, ← rhoU, ← ih, ← add_assoc, poi, poi,
      Nat.factorial_succ]
    have : (1 + ((k : ℝ) + 1) / s) = (s + k + 1) / s := by field_simp; ring
    rw [this]
    push_cast
    field_simp
    ring

lemma rhoD_nonneg {s k : ℕ} (hs : 0 < s) (hk : k ≤ s) : 0 ≤ rhoD s k :=
  prod_nonneg fun l hl => by
    have h0 : (0 : ℝ) < s := by exact_mod_cast hs
    have : (l : ℝ) ≤ s := by exact_mod_cast ((mem_range.1 hl).le.trans hk)
    rw [sub_nonneg, div_le_one h0]; exact this

lemma rhoU_pos {s : ℕ} (k : ℕ) : 0 < rhoU s k := prod_pos fun l _ => by positivity

/-- `ρ'_k ≥ ρ_{k+1}`. -/
lemma rhoU_ge {s k : ℕ} (hs : 0 < s) (hk : k < s) : rhoD s (k + 1) ≤ rhoU s k := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [rhoD, prod_range_succ', rhoU]
  simp only [Nat.cast_zero, zero_div, sub_zero, mul_one]
  refine prod_le_prod₀ (fun l hl => ?_) fun l _ => ?_
  · have : ((l + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast (by have := mem_range.1 hl; omega)
    rw [sub_nonneg, div_le_one h0]; exact this
  · have hx : 0 ≤ ((l : ℝ) + 1) / s := by positivity
    push_cast
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith

lemma rhoD_succ (s k : ℕ) : rhoD s (k + 1) = rhoD s k * (1 - (k : ℝ) / s) := prod_range_succ _ _

lemma rhoD_antitone {s k : ℕ} (hs : 0 < s) (hk : k < s) : rhoD s (k + 1) ≤ rhoD s k := by
  rw [rhoD_succ]
  exact mul_le_of_le_one_right (rhoD_nonneg hs hk.le) (by
    have : (0 : ℝ) ≤ k / s := by positivity
    linarith)

/-- For `2 ≤ k ≤ s` the `k`-th term has the right sign. -/
lemma term_nonneg {s k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ s) :
    2 * rhoD s k ^ 2 ≤ rhoD s k + rhoU s k := by
  have hs : 0 < s := by omega
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hρ := rhoD_nonneg hs hk
  rcases hk.eq_or_lt with rfl | hlt
  · -- `k = s`
    have h1 : rhoD k k ≤ 1 / 2 := by
      have h2 : ∀ n, 2 ≤ n → n ≤ k → rhoD k n ≤ 1 - ((n : ℝ) - 1) / k := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => intro _; simp [rhoD, prod_range_succ]; norm_num
        | succ n hn ih =>
          intro hnk
          have hn1 : ((n : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
          have hx : (0 : ℝ) ≤ 1 - n / k := by rw [sub_nonneg, div_le_one h0]; exact hn1
          have hD1 : rhoD k n ≤ 1 := by
            have := ih (by omega)
            have h3 : (0 : ℝ) ≤ ((n : ℝ) - 1) / k :=
              div_nonneg (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                             linarith) h0.le
            linarith
          rw [rhoD_succ]
          push_cast
          rw [add_sub_cancel_right]
          exact mul_le_of_le_one_left hx hD1
      have h3 := h2 k hk2 le_rfl
      have h4 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have h5 : 1 - ((k : ℝ) - 1) / k = 1 / k := by field_simp; ring
      rw [h5] at h3
      exact h3.trans (one_div_le_one_div_of_le two_pos h4)
    nlinarith [rhoU_pos (s := k) k]
  · have h1 := rhoU_ge hs hlt
    rw [rhoD_succ] at h1
    -- `ρ_k ≤ 1 - k/(2s)`
    have h2 : rhoD s k ≤ 1 - (k : ℝ) / (2 * s) := by
      have h3 : ∀ n, 2 ≤ n → n ≤ s → rhoD s n ≤ 1 - (n : ℝ) / (2 * s) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base =>
          intro _
          have : (1 : ℝ) - ((2 : ℕ) : ℝ) / (2 * s) = 1 - 1 / s := by push_cast; field_simp
          rw [this]; simp [rhoD, prod_range_succ]
        | succ n hn ih =>
          intro hns
          have h4 := ih (by omega)
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          have hn1 : ((n : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : n ≤ s)
          set y : ℝ := (n : ℝ) / s with hy
          have hy1 : y ≤ 1 := by rw [hy, div_le_one h0]; exact hn1
          have hy0 : 0 ≤ y := by positivity
          have e1 : (n : ℝ) / (2 * s) = y / 2 := by rw [hy]; field_simp
          have hz : 2 * (1 / (s : ℝ)) ≤ y := by
            rw [hy, ← mul_div_assoc, mul_one]; gcongr
          have e2 : ((n + 1 : ℕ) : ℝ) / (2 * s) = y / 2 + 1 / s / 2 := by
            rw [hy]; push_cast; field_simp
          rw [rhoD_succ, e2]
          rw [e1] at h4
          have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hy1)
          nlinarith
      exact h3 k hk2 hk
    have e : (k : ℝ) / (2 * s) = k / s / 2 := by field_simp
    rw [e] at h2
    have := mul_le_mul_of_nonneg_left h2 hρ
    nlinarith

/-- **Strict gap (M4, last part)**: `β_s < α_s` for every `s ≥ 2`. -/
theorem limB_lt_limA {s : ℕ} (hs : 2 ≤ s) : limB s < limA s := by
  have hs0 : 0 < s := by omega
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  set a := poi s s with ha
  have ha0 : 0 < a := poi_pos hs0 s
  -- `limB = a² Σ c_k ρ_k²`
  have h1 : limB s ≤ a ^ 2 * (1 + 2 * ∑ k ∈ range s, rhoD s (k + 1) ^ 2) := by
    have e : limB s = a ^ 2 * ∑ k ∈ range (s + 1), limC k * rhoD s k ^ 2 := by
      rw [limB, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [poi_down hs0 (by have := mem_range.1 hk; omega)]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := abel_bound (fun k => rhoD s k ^ 2) s
      (fun k hk => pow_le_pow_left₀ (rhoD_nonneg hs0 (by omega)) (rhoD_antitone hs0 hk) 2)
      (sq_nonneg _)
    simpa [rhoD] using this
  -- total Poisson mass
  have h2 : a * (1 + ∑ k ∈ range s, (rhoD s (k + 1) + rhoU s (k + 1))) < 1 := by
    have hm : ∑ j ∈ range (s + s + 2), poi s j ≤ 1 := by
      have := Real.sum_le_exp_of_nonneg (x := s) hsr.le (s + s + 2)
      have e : ∑ j ∈ range (s + s + 2), poi s j
          = Real.exp (-s) * ∑ j ∈ range (s + s + 2), (s : ℝ) ^ j / j.factorial := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [poi, mul_div_assoc]
      rw [e]
      calc _ ≤ Real.exp (-s) * Real.exp s := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [sum_range_succ, show s + s + 1 = s + (s + 1) by ring, sum_range_add,
      sum_range_succ' (fun j => poi s (s + j))] at hm
    have h3 : ∑ j ∈ range s, poi s j = ∑ k ∈ range s, a * rhoD s (k + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      rw [ha, ← poi_down hs0 (by have := mem_range.1 hk; omega)]
      congr 1; omega
    have h4 : ∑ j ∈ range s, poi s (s + (j + 1)) = ∑ k ∈ range s, a * rhoU s (k + 1) :=
      sum_congr rfl fun k _ => by rw [poi_up hs0]
    rw [h3, h4, ← mul_sum, ← mul_sum, add_zero, ← ha] at hm
    have := poi_pos hs0 (s + (s + 1))
    rw [sum_add_distrib]
    linarith
  -- term by term
  have h5 : 2 * ∑ k ∈ range s, rhoD s (k + 1) ^ 2
      ≤ ∑ k ∈ range s, (rhoD s (k + 1) + rhoU s (k + 1)) := by
    set t : ℕ → ℝ := fun k => rhoD s (k + 1) + rhoU s (k + 1) - 2 * rhoD s (k + 1) ^ 2 with ht
    suffices h : 0 ≤ ∑ k ∈ range s, t k by
      rw [ht, sum_sub_distrib, ← mul_sum] at h; linarith
    have htn : ∀ k, 1 ≤ k → k < s → 0 ≤ t k := fun k h1 h2 =>
      sub_nonneg.2 (term_nonneg (by omega) (by omega))
    have ht0 : t 0 = -(1 / (s + 1)) := by
      simp only [ht, rhoD, rhoU, prod_range_succ, prod_range_zero]
      field_simp; push_cast; ring
    rcases hs.eq_or_lt with rfl | hs3
    · rw [sum_range_succ, sum_range_succ, sum_range_zero, ht0]
      simp only [ht, rhoD, rhoU, prod_range_succ, prod_range_zero]
      norm_num
    · have h7 : 1 / ((s : ℝ) + 1) ≤ t 2 := by
        have hs3' : (3 : ℝ) ≤ s := by exact_mod_cast hs3
        set x : ℝ := 1 / s with hx
        have hx0 : 0 < x := by positivity
        have hx3 : x ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hs3'
        have e1 : 1 / ((s : ℝ) + 1) = x / (1 + x) := by rw [hx]; field_simp
        have e2 : t 2 = (1 - x) * (1 - 2 * x) - 2 * ((1 - x) * (1 - 2 * x)) ^ 2
            + 1 / ((1 + x) * (1 + 2 * x) * (1 + 3 * x)) := by
          have f1 : (1 : ℝ) / s = x := rfl
          have f2 : (2 : ℝ) / s = 2 * x := by rw [hx]; ring
          have f3 : (3 : ℝ) / s = 3 * x := by rw [hx]; ring
          simp only [ht, rhoD, rhoU, prod_range_succ, prod_range_zero]
          norm_num [f1, f2, f3]
          ring
        rw [e1, e2, ← sub_nonneg]
        have e3 : (1 - x) * (1 - 2 * x) - 2 * ((1 - x) * (1 - 2 * x)) ^ 2
            + 1 / ((1 + x) * (1 + 2 * x) * (1 + 3 * x)) - x / (1 + x)
            = x * (2 + 14 * x - 33 * x ^ 2 - 74 * x ^ 3 + 72 * x ^ 4 + 56 * x ^ 5 - 48 * x ^ 6)
              / ((1 + x) * (1 + 2 * x) * (1 + 3 * x)) := by
          field_simp; ring
        rw [e3]
        have g1 : x ^ 2 ≤ x / 3 := by nlinarith
        have g2 : x ^ 3 ≤ x / 9 := by nlinarith
        have g3 : x ^ 6 ≤ x ^ 5 := pow_le_pow_of_le_one hx0.le (by linarith) (by norm_num)
        have g4 : 0 < x ^ 4 := by positivity
        have g5 : 0 < x ^ 5 := by positivity
        have : 0 ≤ 2 + 14 * x - 33 * x ^ 2 - 74 * x ^ 3 + 72 * x ^ 4 + 56 * x ^ 5
            - 48 * x ^ 6 := by linarith
        positivity
      obtain ⟨n, hn⟩ : ∃ n, s = n + 1 + 1 + 1 := ⟨s - 3, by omega⟩
      rw [show ∑ k ∈ range s, t k = ∑ k ∈ range (n + 1 + 1 + 1), t k by rw [← hn],
        sum_range_succ', sum_range_succ', sum_range_succ']
      have h8 : 0 ≤ ∑ k ∈ range n, t (k + 1 + 1 + 1) := sum_nonneg fun k hk =>
        htn _ (by omega) (by have := mem_range.1 hk; omega)
      have h9 := htn 1 le_rfl (by omega)
      norm_num at h8 h9 ⊢
      simp only [one_div] at ht0 h7
      linarith
  have h6 : a ^ 2 * (1 + 2 * ∑ k ∈ range s, rhoD s (k + 1) ^ 2) < a := by
    calc _ ≤ a * (a * (1 + ∑ k ∈ range s, (rhoD s (k + 1) + rhoU s (k + 1)))) := by
          rw [sq, mul_assoc]; gcongr
      _ < a * 1 := by gcongr
      _ = a := mul_one a
  exact h1.trans_lt h6

end B301

#print axioms B301.limB_lt_limA
