import WidomTree.Interp

/-! Upper bound: trial polynomials `∑ c i m · z^i · T_e(P z)` with `N e = n - i - m`, where
`T_e (t + 1/t) = t^e + 1/t^e`. -/

open Set Filter Topology Polynomial Metric

namespace WidomTree

/-- The polynomials `T_e` with `T_e (t + 1/t) = t^e + 1/t^e`. -/
lemma exists_cheb (e : ℕ) : ∃ T : ℂ[X], T.natDegree ≤ e ∧ (1 ≤ e → T.coeff e = 1) ∧
    ∀ t : ℂ, t ≠ 0 → T.eval (t + t⁻¹) = t ^ e + t⁻¹ ^ e := by
  induction e using Nat.twoStepInduction with
  | zero => exact ⟨C 2, by simp, by simp, fun t _ => by simp; norm_num⟩
  | one => exact ⟨X, by simp, by simp, fun t _ => by simp⟩
  | more e h0 h1 =>
    obtain ⟨S, hS, -, hSe⟩ := h0
    obtain ⟨T, hT, hTc, hTe⟩ := h1
    refine ⟨X * T - S, ?_, fun _ => ?_, fun t ht => ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]; omega
    · rw [coeff_sub, coeff_X_mul, hTc (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    · rw [eval_sub, eval_mul, eval_X, hTe t ht, hSe t ht]
      have h := mul_inv_cancel₀ ht
      linear_combination (t ^ e + t⁻¹ ^ e) * h

/-- A holomorphic function in the disc is close on a smaller circle to a truncated power series,
and a rotation rule for the function gives a rotation rule for the coefficients. -/
lemma exists_series {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∃ h : ℕ → ℂ, h 0 = f 0 ∧
      (∀ a b ω : ℂ, ‖ω‖ = 1 → (∀ v ∈ ball (0 : ℂ) 1, f (ω * v) * a = b * f v) →
        ∀ m, h m * (ω ^ m * a - b) = 0) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ e : ℝ, 0 < e → ∀ᶠ M in atTop, ∀ v : ℂ, ‖v‖ = 1 →
        ‖f (ρ * v) - ∑ m ∈ Finset.range M, h m * (ρ : ℂ) ^ m * v ^ m‖ ≤ e := by
  let h : ℕ → ℂ := fun m => ((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0
  have hs : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun m => h m * z ^ m) (f z) := fun z hz => by
    have := Complex.hasSum_taylorSeries_on_ball hf hz
    convert this using 2 with m
    simp only [h, sub_zero, smul_eq_mul]; ring
  refine ⟨h, by simp [h], ?_, ?_⟩
  · intro a b ω hω hrot m
    have hmaps : MapsTo (fun x => ω * x) (ball (0 : ℂ) 1) (ball 0 1) := fun x hx => by
      rw [mem_ball_zero_iff] at hx ⊢; rwa [norm_mul, hω, one_mul]
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hu : UniqueDiffOn ℂ (ball (0 : ℂ) 1) := isOpen_ball.uniqueDiffOn
    have hc : ContDiffOn ℂ m f (ball 0 1) := hf.contDiffOn isOpen_ball
    have e1 := iteratedDerivWithin_comp_const_smul h0 hu hc ω hmaps
    have e2 := iteratedDerivWithin_congr (n := m) (f := fun v => a * f (ω * v))
      (g := fun v => b * f v) (s := ball (0 : ℂ) 1) (fun v hv => by
        change a * f (ω * v) = b * f v
        rw [← hrot v hv]; ring) h0
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field, e1, mul_zero,
      iteratedDerivWithin_of_isOpen isOpen_ball h0, smul_eq_mul] at e2
    simp only [h]
    linear_combination ((m.factorial : ℂ))⁻¹ * e2
  · intro ρ h0 h1 e he
    have hρ : ((ρ : ℂ)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
    have hsum : Summable fun m => ‖h m * (ρ : ℂ) ^ m‖ := (hs _ hρ).summable.norm
    have ht := (tendsto_sum_nat_add fun m => ‖h m * (ρ : ℂ) ^ m‖).eventually_le_const he
    filter_upwards [ht] with M hM v hv
    have hv' : (ρ : ℂ) * v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hv, mul_one]; simpa using hρ
    have h2 := (hs _ hv')
    simp only [mul_pow, ← mul_assoc] at h2
    have h3 := h2.summable.sum_add_tsum_nat_add M
    rw [h2.tsum_eq] at h3
    rw [← h3, add_sub_cancel_left]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_trans (le_of_eq ?_) hM)
    · exact (summable_nat_add_iff M).2 h2.summable.norm
    · refine tsum_congr fun m => ?_
      rw [norm_mul, norm_pow, hv, one_pow, mul_one]

namespace Dat
variable {P : ℂ[X]} (D : Dat P)
include D

/-- Solutions over the circle are close to solutions slightly inside. -/
lemma near_root {σ : ℝ} (hσ : 0 < σ) : ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 1 - δ < ρ → 0 < ρ → ρ < 1 →
    ∀ v y : ℂ, ‖v‖ = 1 → Sol P v y → ∃ ω ∈ U P, ‖y - D.x ω (ρ * v)‖ ≤ σ := by
  obtain ⟨B, -, hB⟩ := D.exists_bound
  let g : ℂ × ℂ → ℂ := fun p => hom P p.1 p.2 - (1 + p.1 ^ (2 * P.natDegree))
  have hg : Continuous g := (continuous_hom P).sub (by fun_prop)
  have huc := ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) B)
    ).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (σ ^ P.natDegree) (by positivity)
  refine ⟨δ, hδ0, fun ρ h1 h2 h3 v y hv hy => ?_⟩
  have hρv : ‖(ρ : ℂ) * v‖ = ρ := by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg h2.le]
  have hyB := hB v y hv.le hy
  have hmem : (ρ : ℂ) * v ∈ D.dom := D.ball_sub (by rw [mem_ball_zero_iff, hρv]; exact h3)
  have hd := hδ (v, y) ⟨by simpa using hv.le, by simpa using hyB⟩ (ρ * v, y)
    ⟨by rw [mem_closedBall_zero_iff, hρv]; exact h3.le, by simpa using hyB⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have : v - ρ * v = ((1 - ρ : ℝ) : ℂ) * v := by push_cast; ring
      change ‖v - ρ * v‖ < δ
      rw [this, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
  have hg0 : g (v, y) = 0 := sub_eq_zero.2 hy
  rw [hg0, dist_zero_left] at hd
  by_contra hcon
  push Not at hcon
  have h5 : g (ρ * v, y) = ∏ ω ∈ U P, (y - D.x ω (ρ * v)) := D.hom_factor hmem y
  rw [h5, norm_prod] at hd
  have : σ ^ P.natDegree ≤ ∏ ω ∈ U P, ‖y - D.x ω (ρ * v)‖ := by
    rw [← D.card_U, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hσ.le) fun ω hω => (hcon ω hω).le
  linarith

/-- The finite set of coefficients of the trial polynomials, for one residue class. -/
theorem exists_fin {r : ℕ} (hr : r < P.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : ℕ → ℕ → ℂ), 1 ≤ M ∧ (∀ i, c i 0 = if i = r then 1 else 0) ∧
      (∀ i m, c i m ≠ 0 → m + i ≡ r [MOD P.natDegree]) ∧
      ∀ v y : ℂ, ‖v‖ = 1 → Sol P v y →
        ‖∑ i ∈ Finset.range P.natDegree, ∑ m ∈ Finset.range M, c i m * v ^ m * y ^ i‖ ≤ 1 + ε := by
  obtain ⟨H, hHd, hH0, hHr, ⟨K, hK0, hK⟩, hHb⟩ := D.exists_coef hr (ε := ε / 3) (by positivity)
  obtain ⟨B, hB1, hB⟩ := D.exists_bound
  set N := P.natDegree with hN
  -- the point `ρ`
  set A := ∑ i ∈ Finset.range N, K * (i * B ^ i) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ A * σ ≤ ε / 3 := by
    refine ⟨ε / 3 / (A + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨δ, hδ0, hδ⟩ := D.near_root hσ0
  obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, max (1 - δ) 0 < ρ ∧ ρ < 1 :=
    exists_between (max_lt (by linarith) one_pos)
  have hρ0 : 0 < ρ := (le_max_right _ _).trans_lt hρ1
  have hρδ : 1 - δ < ρ := (le_max_left _ _).trans_lt hρ1
  -- the series
  choose h hh0 hhr hhs using fun i => exists_series (hHd i)
  set A' := ∑ i ∈ Finset.range N, B ^ i with hA'
  have hA'0 : 0 ≤ A' := Finset.sum_nonneg fun i _ => by positivity
  have hev : ∀ᶠ M in atTop, ∀ i ∈ Finset.range N, ∀ v : ℂ, ‖v‖ = 1 →
      ‖H i (ρ * v) - ∑ m ∈ Finset.range M, h i m * (ρ : ℂ) ^ m * v ^ m‖ ≤ ε / 3 / (A' + 1) :=
    (Filter.eventually_all_finset _).2 fun i _ => hhs i ρ hρ0 hρ2 _ (by positivity)
  obtain ⟨M, hM, hM1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hprim := Complex.isPrimitiveRoot_exp N D.ne0
  refine ⟨M, fun i m => h i m * (ρ : ℂ) ^ m, hM1, fun i => by simp [hh0, hH0], ?_, ?_⟩
  · intro i m hne
    set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
    have hζ : ζ ∈ U P := D.mem_U.2 hprim.pow_eq_one
    have h1 := hhr i (ζ ^ i) (ζ ^ r) ζ (D.norm_root (D.mem_U.1 hζ)) (hHr i ζ hζ) m
    have h2 := (mul_eq_zero.1 h1).resolve_left fun h0 => hne (by simp only [h0, zero_mul])
    rw [← pow_add, sub_eq_zero] at h2
    have hfin : IsOfFinOrder ζ :=
      isOfFinOrder_iff_pow_eq_one.2 ⟨N, D.one_le, hprim.pow_eq_one⟩
    have h3 := hfin.pow_eq_pow_iff_modEq.1 h2
    rwa [← hprim.eq_orderOf] at h3
  · intro v y hv hy
    have hyB := hB v y hv.le hy
    obtain ⟨ω, hω, hωy⟩ := hδ ρ hρδ hρ0 hρ2 v y hv hy
    have hρv : (ρ : ℂ) * v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      exact hρ2
    have hxB := hB _ _ (mem_ball_zero_iff.1 hρv).le (D.x_sol (D.mem_U.1 hω) (D.ball_sub hρv))
    have e : ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range M, h i m * (ρ : ℂ) ^ m * v ^ m * y ^ i
        = ∑ i ∈ Finset.range N, H i (ρ * v) * D.x ω (ρ * v) ^ i
          + ∑ i ∈ Finset.range N, H i (ρ * v) * (y ^ i - D.x ω (ρ * v) ^ i)
          - ∑ i ∈ Finset.range N,
            (H i (ρ * v) - ∑ m ∈ Finset.range M, h i m * (ρ : ℂ) ^ m * v ^ m) * y ^ i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]; ring
    rw [e]
    have b1 := hHb _ hρv ω hω
    have b2 : ‖∑ i ∈ Finset.range N, H i (ρ * v) * (y ^ i - D.x ω (ρ * v) ^ i)‖ ≤ ε / 3 := by
      refine (norm_sum_le _ _).trans (le_trans ?_ hσ)
      rw [hA, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, mul_assoc]
      refine mul_le_mul (hK i _ hρv) ((norm_pow_sub_le hB1 hyB hxB i).trans ?_) (norm_nonneg _) hK0
      exact mul_le_mul_of_nonneg_left hωy (by positivity)
    have b3 : ‖∑ i ∈ Finset.range N,
        (H i (ρ * v) - ∑ m ∈ Finset.range M, h i m * (ρ : ℂ) ^ m * v ^ m) * y ^ i‖ ≤ ε / 3 := by
      refine (norm_sum_le _ _).trans (le_trans (b := ε / 3 / (A' + 1) * A') ?_ ?_)
      · rw [hA', Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hM i hi v hv) (pow_le_pow_left₀ (norm_nonneg _) hyB i) (by positivity)
          (by positivity)
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (∑ i ∈ Finset.range N, H i (ρ * v) * D.x ω (ρ * v) ^ i)
      (∑ i ∈ Finset.range N, H i (ρ * v) * (y ^ i - D.x ω (ρ * v) ^ i))
    linarith

lemma upper_class {r : ℕ} (hr : r < P.natDegree) {ε : ℝ} (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → n % P.natDegree = r → ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧
      ∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ 2 * (1 + ε) := by
  obtain ⟨M, c, hM, hc0, hcm, hcb⟩ := D.exists_fin hr hε
  choose T hTd hTc hTe using exists_cheb
  set N := P.natDegree with hN
  have hN1 : 1 ≤ N := D.one_le
  refine ⟨M + N, fun n hn hnr => ?_⟩
  -- exponents
  have hexp : ∀ i ∈ Finset.range N, ∀ m ∈ Finset.range M, c i m ≠ 0 →
      N * ((n - i - m) / N) = n - i - m ∧ i + m < n := fun i hi m hm h0 => by
    have hi := Finset.mem_range.1 hi
    have hm := Finset.mem_range.1 hm
    refine ⟨Nat.mul_div_cancel' ?_, by omega⟩
    have h1 : m + i ≡ n [MOD N] := (hcm i m h0).trans (by rw [Nat.ModEq, hnr, Nat.mod_eq_of_lt hr])
    have := (Nat.modEq_iff_dvd' (by omega : m + i ≤ n)).1 h1
    rwa [show n - i - m = n - (m + i) by omega]
  let term : ℕ → ℕ → ℂ[X] := fun i m => C (c i m) * (X ^ i * (T ((n - i - m) / N)).comp P)
  let Q : ℂ[X] := ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range M, term i m
  have hdeg : ∀ i ∈ Finset.range N, ∀ m ∈ Finset.range M, (term i m).natDegree ≤ n - m := by
    intro i hi m hm
    by_cases h0 : c i m = 0
    · simp [term, h0]
    obtain ⟨h1, h2⟩ := hexp i hi m hm h0
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow, natDegree_comp]
    have := Nat.mul_le_mul_right N (hTd ((n - i - m) / N))
    rw [mul_comm (_ / N) N, h1] at this
    change i + (T ((n - i - m) / N)).natDegree * N ≤ _
    omega
  have hcoef : ∀ i ∈ Finset.range N, ∀ m ∈ Finset.range M,
      (term i m).coeff n = if m = 0 then (if i = r then 1 else 0) else 0 := by
    intro i hi m hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [ite_eq_left rfl]
      have h00 := hc0 i
      by_cases hir : i = r
      · rw [ite_eq_left hir] at h00 ⊢
        obtain ⟨h1, h2⟩ := hexp i hi 0 hm (by rw [h00]; exact one_ne_zero)
        set e := (n - i - 0) / N
        have he : 1 ≤ e := by
          rcases Nat.eq_zero_or_pos e with h | h
          · rw [h] at h1; omega
          · exact h
        have hTm : (T e).Monic := monic_of_natDegree_le_of_coeff_eq_one e (hTd e) (hTc e he)
        have hTn : (T e).natDegree = e := le_antisymm (hTd e)
          (le_natDegree_of_ne_zero (by rw [hTc e he]; exact one_ne_zero))
        have hcm : ((T e).comp P).Monic := hTm.comp D.monic D.ne0
        have hm2 := (monic_X_pow (R := ℂ) i).mul hcm
        have hd2 : (X ^ i * (T e).comp P).natDegree = n := by
          rw [(monic_X_pow (R := ℂ) i).natDegree_mul hcm, natDegree_X_pow, natDegree_comp, hTn, mul_comm]
          change i + N * e = n
          omega
        change (C (c i 0) * (X ^ i * (T e).comp P)).coeff n = 1
        rw [h00, C_1, one_mul]
        conv_lhs => rw [← hd2]
        exact hm2.coeff_natDegree
      · rw [ite_eq_right hir] at h00 ⊢
        simp [term, h00]
    · rw [ite_eq_right hm0]
      refine coeff_eq_zero_of_natDegree_lt ((hdeg i hi m hm).trans_lt ?_)
      have := Finset.mem_range.1 hm
      omega
  have hQd : Q.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    natDegree_sum_le_of_forall_le _ _ fun m hm => (hdeg i hi m hm).trans (Nat.sub_le _ _)
  have hQc : Q.coeff n = 1 := by
    simp only [Q, finsetSum_coeff]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun m hm => hcoef i hi m hm]
    have : ∀ i ∈ Finset.range N, ∑ m ∈ Finset.range M,
        (if m = 0 then (if i = r then (1 : ℂ) else 0) else 0) = if i = r then 1 else 0 := fun i _ => by
      rw [Finset.sum_ite_eq' _ 0 fun _ => if i = r then (1 : ℂ) else 0,
        ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ r, ite_eq_left (Finset.mem_range.2 hr)]
  have hQm : Q.Monic := monic_of_natDegree_le_of_coeff_eq_one n hQd hQc
  refine ⟨Q, hQm, le_antisymm hQd (le_natDegree_of_ne_zero (by rw [hQc]; exact one_ne_zero)), ?_⟩
  intro z t ht hz
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq t (by omega : 0 < N)
  have hvn : ‖v‖ = 1 := by
    have h := congrArg norm hv
    rw [norm_pow, ht] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
  have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hvn; norm_num at hvn
  have hvn' : ‖v⁻¹‖ = 1 := by rw [norm_inv, hvn, inv_one]
  have hsol : ∀ u : ℂ, u ≠ 0 → P.eval z = u ^ N + (u ^ N)⁻¹ → Sol P u (z * u) := fun u hu h => by
    rw [Sol, hom_mul, h]
    change u ^ N * _ = 1 + u ^ (2 * N)
    have := pow_ne_zero N hu
    field_simp; ring
  have s1 := hcb v _ hvn (hsol v hv0 (by rw [hv, hz]))
  have s2 := hcb v⁻¹ _ hvn' (hsol v⁻¹ (inv_ne_zero hv0) (by rw [inv_pow, hv, hz, inv_inv, add_comm]))
  have e : Q.eval z
      = v ^ n * ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range M, c i m * v⁻¹ ^ m * (z * v⁻¹) ^ i
        + v⁻¹ ^ n * ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range M, c i m * v ^ m * (z * v) ^ i := by
    simp only [Q, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun m hm => ?_
    by_cases h0 : c i m = 0
    · simp [term, h0]
    obtain ⟨h1, h2⟩ := hexp i hi m hm h0
    have ht0 : t ≠ 0 := by rw [← hv]; exact pow_ne_zero _ hv0
    simp only [term]
    rw [eval_mul, eval_C, eval_mul, eval_pow, eval_X, eval_comp, hz, hTe _ t ht0, ← hv, ← inv_pow,
      ← pow_mul, ← pow_mul, h1]
    obtain ⟨k, hk⟩ : ∃ k, n = k + i + m := ⟨n - i - m, by omega⟩
    rw [show n - i - m = k by omega, hk]
    simp only [mul_pow, inv_pow, pow_add]
    field_simp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hvn, hvn', one_pow, one_mul, one_mul]
  linarith

/-- **Upper bound.** For all large `n` some monic polynomial of degree `n` is at most `2 + 2ε` on
the tree. -/
theorem upper {ε : ℝ} (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧
      ∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ 2 * (1 + ε) := by
  have : ∀ r : ℕ, ∃ n0 : ℕ, r < P.natDegree → ∀ n, n0 ≤ n → n % P.natDegree = r →
      ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = n ∧
        ∀ z t : ℂ, ‖t‖ = 1 → P.eval z = t + t⁻¹ → ‖Q.eval z‖ ≤ 2 * (1 + ε) := fun r => by
    by_cases hr : r < P.natDegree
    · obtain ⟨n0, h⟩ := D.upper_class hr hε
      exact ⟨n0, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose f hf using this
  refine ⟨∑ r ∈ Finset.range P.natDegree, f r, fun n hn => ?_⟩
  have hr : n % P.natDegree < P.natDegree := Nat.mod_lt _ (by have := D.one_le; omega)
  exact hf _ hr n ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr)).trans hn) rfl

end Dat

end WidomTree
