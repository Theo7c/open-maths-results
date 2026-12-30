import Nufft.PaleyWiener
/-!
# The trivial case, kept separate

With `N` fixed and `k`, `n` integers, once `w ≥ n` there is a kernel with error exactly 0.
This is not the main result; the main theorems cover every `w ≥ 1` and every real `k`.
The kernel is `(1 + cos x)^D` on `[-π, π]`.
-/
open MeasureTheory Finset Complex
open scoped ENNReal

namespace Nufft

/-- `(1 + cos x)^D` -/
noncomputable def ph (D : ℕ) (x : ℝ) : ℝ := (1 + Real.cos x)^D

lemma ph_lipschitz (D : ℕ) : ∃ K : NNReal, LipschitzWith K (ph D) := by
  have hd : ∀ x, HasDerivAt (ph D) (D * (1 + Real.cos x)^(D-1) * (-Real.sin x)) x := fun x =>
    ((Real.hasDerivAt_cos x).const_add 1).pow D
  refine ⟨Real.toNNReal (D * 2^(D-1)),
    lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt) fun x => ?_⟩
  rw [(hd x).deriv, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), coe_nnnorm]
  rw [norm_mul, norm_mul, norm_neg, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 : 0 ≤ 1 + Real.cos x := by linarith [Real.neg_one_le_cos x]
  have h1 : 1 + Real.cos x ≤ 2 := by linarith [Real.cos_le_one x]
  rw [abs_of_nonneg h0, abs_of_nonneg (by positivity : (0:ℝ) ≤ D)]
  calc _ ≤ (D:ℝ) * 2^(D-1) * 1 := by gcongr; exact Real.abs_sin_le_one x
    _ = _ := mul_one _

lemma integral_exp_int (l : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, exp (l * I * x) = if l = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (l : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : exp (l * I * (Real.pi : ℝ)) = exp (l * I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨l, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

lemma ph_expand (D : ℕ) (j : ℤ) (x : ℝ) : (ph D x : ℂ) * exp (I * (j : ℝ) * x) =
    ∑ i ∈ range (2 * D + 1), ((2 * D).choose i / 2^D : ℂ) * exp (((i : ℤ) - D + j : ℤ) * I * x) := by
  have h1 : (1 + Complex.cos x) = (exp (I * x) + 1)^2 * exp (-(I * x)) / 2 := by
    rw [Complex.cos]
    have e1 : exp (x * I) = exp (I * x) := by rw [mul_comm]
    have e2 : exp (-x * I) = exp (-(I * x)) := by congr 1; ring
    have e3 : exp (I * x) * exp (-(I * x)) = 1 := by rw [← exp_add]; simp
    rw [e1, e2]
    linear_combination (-(exp (I * x)) / 2 - 1) * e3
  unfold ph
  push_cast
  rw [h1, div_pow, mul_pow, ← pow_mul, add_pow, sum_mul, sum_div, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, ← exp_nat_mul, ← exp_nat_mul]
  have : exp (((i:ℂ) - D + j) * I * x) = exp (i * (I * x)) * exp (D * -(I * x)) * exp (I * j * x) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [this]
  ring

lemma ph_coeff (D : ℕ) (j : ℤ) : ∫ x in (-Real.pi)..Real.pi, (ph D x : ℂ) * exp (I * (j : ℝ) * x) =
    ∑ i ∈ range (2 * D + 1), ((2 * D).choose i / 2^D : ℂ) *
      (if (i : ℤ) - D + j = 0 then (2 * Real.pi : ℂ) else 0) := by
  simp_rw [ph_expand]
  rw [intervalIntegral.integral_finsetSum fun i _ => by
    apply Continuous.intervalIntegrable; fun_prop]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_exp_int]

theorem trivial_case {N w : ℝ} {n : ℕ} (hN : 0 < N) (hn : 2 ≤ n) (hNn : N < n) (hw : n ≤ w) :
    ∃ ψ : ℝ → ℝ, IsKernel ψ (Real.pi * w / n) ∧ Continuous ψ ∧ IsProper (intBand N) ψ n ∧
      aliasErr (intBand N) ψ n = 0 := by
  have hpi := Real.pi_pos
  have hn0 : (0:ℝ) < n := by positivity
  set M := ⌊N/2⌋₊
  have hM : (M:ℝ) ≤ N/2 := Nat.floor_le (by positivity)
  have hMn : 2 * M < n := by
    have : (2:ℝ) * M < n := by linarith
    exact_mod_cast this
  set D := max M 1 with hD
  have hDn : D + M < n := by omega
  have hpp : -Real.pi ≤ Real.pi := by linarith
  obtain ⟨K, hK⟩ := ph_lipschitz D
  set ψ : ℝ → ℝ := fun x => ph D (Set.projIcc (-Real.pi) Real.pi hpp x) with hψ
  have hlip : LipschitzWith (K * (1 * 1)) ψ :=
    hK.comp ((LipschitzWith.subtype_val _).comp (LipschitzWith.projIcc hpp))
  have hsupp : ∀ x, Real.pi ≤ |x| → ψ x = 0 := by
    intro x hx
    have hz : ph D Real.pi = 0 ∧ ph D (-Real.pi) = 0 := by
      have : D ≠ 0 := by omega
      simp [ph, this]
    simp only [hψ]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      rw [Set.projIcc_of_right_le hpp hx]; exact hz.1
    · rw [abs_of_nonpos h] at hx
      rw [Set.projIcc_of_le_left hpp (by linarith)]; exact hz.2
  have hL : Real.pi ≤ Real.pi * w / n := by
    rw [le_div_iff₀ hn0]; gcongr
  have hcs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -Real.pi) (b := Real.pi)) fun y hy =>
      hsupp y ?_
    by_contra hc
    push Not at hc
    exact hy (abs_le.mp hc.le)
  have hker : IsKernel ψ (Real.pi * w / n) :=
    ⟨hlip.continuous.integrable_of_hasCompactSupport hcs,
      boundedVariation_of_lipschitz hlip hpi.le fun x hx => hsupp x hx.le,
      fun x hx => hsupp x (hL.trans hx.le)⟩
  have hft : ∀ j : ℤ, ft ψ (j : ℝ) = ∑ i ∈ range (2 * D + 1), ((2 * D).choose i / 2^D : ℂ) *
      (if (i : ℤ) - D + j = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro j
    rw [← ph_coeff, intervalIntegral.integral_of_le hpp, ← integral_Icc_eq_integral_Ioc]
    unfold ft
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-Real.pi) Real.pi)]
    · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      simp only [hψ]
      rw [Set.projIcc_of_mem hpp hx]
    · intro x hx
      have : ψ x = 0 := hsupp x (by
        by_contra hc
        push Not at hc
        exact hx (abs_le.mp hc.le))
      simp [this]
  have hzero : ∀ j : ℤ, (D:ℤ) < |j| → ft ψ (j : ℝ) = 0 := by
    intro j hj
    rw [hft]
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [ite_eq_right, mul_zero]
    intro h
    rcases abs_cases j with h' | h' <;> omega
  have hne : ∀ j : ℤ, |j| ≤ D → ft ψ (j : ℝ) ≠ 0 := by
    intro j hj
    have hj' := abs_le.mp hj
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = D - j := ⟨(D - j).toNat, by omega⟩
    rw [hft, sum_eq_single i]
    · rw [ite_eq_left (by omega)]
      have hc : ((2 * D).choose i : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : i ≤ 2 * D)).ne'
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      simp [hc, this]
    · intro i' _ hi'
      rw [ite_eq_right (by omega), mul_zero]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have hband : ∀ k ∈ intBand N, ∃ j : ℤ, k = j ∧ |j| ≤ M := by
    rintro k ⟨hk, j, rfl⟩
    refine ⟨j, rfl, ?_⟩
    have : (j.natAbs : ℝ) ≤ N/2 := by
      have e : ((j.natAbs : ℕ) : ℝ) = |(j:ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [e]; exact hk
    have := Nat.le_floor this
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  have halias : ∀ k ∈ intBand N, ∀ m : {m : ℤ // m ≠ 0}, ft ψ (k + (m : ℤ) * (n:ℝ)) = 0 := by
    intro k hk m
    obtain ⟨j, rfl, hj⟩ := hband k hk
    have e : (j:ℝ) + ((m:ℤ):ℝ) * (n:ℝ) = ((j + m * n : ℤ) : ℝ) := by push_cast; ring
    rw [e]
    refine hzero _ ?_
    have h1 : (n:ℤ) ≤ |(m:ℤ) * n| := by
      rw [abs_mul, Nat.abs_cast]
      have : 1 ≤ |(m:ℤ)| := Int.one_le_abs m.2
      nlinarith
    have h2 := abs_sub_abs_le_abs_sub ((m:ℤ) * n) (-j)
    rw [abs_neg, sub_neg_eq_add, add_comm ((m:ℤ) * (n:ℤ)) j] at h2
    omega
  have hmin : 0 < bandMin (intBand N) ψ := by
    -- finitely many positive values
    have hfin : (intBand N).Finite := by
      refine ((Set.finite_Icc (-(M:ℤ)) M).image (fun j : ℤ => (j:ℝ))).subset fun k hk => ?_
      obtain ⟨j, rfl, hj⟩ := hband k hk
      exact ⟨j, abs_le.mp hj, rfl⟩
    have h0 : (0:ℝ) ∈ intBand N := ⟨by simp; positivity, 0, by simp⟩
    obtain ⟨k, hk, hk'⟩ := hfin.exists_minimalFor (fun k => ‖ft ψ k‖ₑ) _ ⟨0, h0⟩
    have hle : ‖ft ψ k‖ₑ ≤ bandMin (intBand N) ψ := le_iInf₂ fun k' hk2 => by
      rcases le_total (‖ft ψ k‖ₑ) (‖ft ψ k'‖ₑ) with h | h
      · exact h
      · exact hk' hk2 h
    refine lt_of_lt_of_le ?_ hle
    obtain ⟨j, rfl, hj⟩ := hband k hk
    exact enorm_pos.mpr (hne j (hj.trans (by exact_mod_cast le_max_left M 1)))
  refine ⟨ψ, hker, hlip.continuous, ⟨fun k hk => ?_, hmin⟩, ?_⟩
  · simp only [halias k hk, norm_zero]; exact summable_zero
  · unfold aliasErr
    have : (⨆ k ∈ intBand N, ⨆ x : ℝ, ‖aliasSum ψ n k x‖ₑ) = 0 := by
      simp only [ENNReal.iSup_eq_zero]
      intro k hk x
      unfold aliasSum
      simp [halias k hk]
    rw [this, ENNReal.zero_div]

end Nufft
