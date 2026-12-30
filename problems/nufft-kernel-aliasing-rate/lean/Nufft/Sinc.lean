import Nufft.CosSqrt
/-!
# The decaying factor `S(t) = (sin(πt/3) / (πt/3))³`
-/
open Filter Topology Complex

namespace Nufft

/-- `sin z / z` as an entire function. -/
noncomputable def sincC : ℂ → ℂ := dslope Complex.sin 0

lemma differentiable_sincC : Differentiable ℂ sincC := by
  have := (Complex.differentiableOn_dslope (f := Complex.sin) (s := Set.univ) (c := 0)
    univ_mem).mpr Complex.differentiable_sin.differentiableOn
  exact differentiableOn_univ.mp this

lemma sincC_of_ne {z : ℂ} (hz : z ≠ 0) : sincC z = Complex.sin z / z := by
  rw [sincC, dslope_of_ne _ hz, slope_def_field]; simp

lemma sincC_real (x : ℝ) : sincC x = Real.sinc x := by
  by_cases hx : x = 0
  · subst hx
    simp [sincC, dslope_same]
  · rw [sincC_of_ne (by exact_mod_cast hx), Real.sinc_of_ne_zero hx]; push_cast; rfl

lemma sincC_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖sincC z‖ ≤ C * Real.exp |z.im| * (1 + ‖z‖)⁻¹ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    differentiable_sincC.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨2 * M + 2, by positivity, fun z => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : 1 ≤ Real.exp |z.im| := Real.one_le_exp (abs_nonneg _)
  rcases le_total ‖z‖ 1 with h | h
  · have := hM z (by simpa using h)
    calc _ ≤ M * (1 + 1) := by gcongr
      _ ≤ (2 * M + 2) * 1 := by linarith
      _ ≤ _ := by gcongr
  · have hz : z ≠ 0 := by rintro rfl; norm_num at h
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [sincC_of_ne hz, norm_div]
    calc _ ≤ Real.exp |z.im| / ‖z‖ * (‖z‖ + ‖z‖) := by gcongr; exact norm_sin_le z
      _ = 2 * Real.exp |z.im| := by field_simp; ring
      _ ≤ _ := by gcongr; linarith

/-- `S(z) = sinc(πz/3)³`. -/
noncomputable def SC (z : ℂ) : ℂ := sincC ((Real.pi / 3 : ℝ) * z) ^ 3

/-- `S` on the real line. -/
noncomputable def SR (t : ℝ) : ℝ := Real.sinc (Real.pi / 3 * t) ^ 3

lemma SC_real (t : ℝ) : SC t = SR t := by
  unfold SC SR
  rw [← ofReal_mul, sincC_real]; push_cast; rfl

lemma differentiable_SC : Differentiable ℂ SC := by
  unfold SC
  exact (differentiable_sincC.comp (differentiable_id.const_mul _)).pow 3

lemma SR_neg (t : ℝ) : SR (-t) = SR t := by
  unfold SR; rw [mul_neg, Real.sinc_neg]

lemma SC_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    ‖SC z‖ ≤ C * Real.exp (Real.pi * |z.im|) * (1 + z.re^2)⁻¹ * (1 + |z.re|)⁻¹ := by
  obtain ⟨C, hC, h⟩ := sincC_bound
  refine ⟨C^3, by positivity, fun z => ?_⟩
  have hp : 1 ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have h1 := h ((Real.pi / 3 : ℝ) * z)
  rw [im_ofReal_mul, abs_mul, abs_of_pos (by linarith), norm_mul, norm_real,
    Real.norm_of_nonneg (by linarith)] at h1
  have h2 : (1 + Real.pi / 3 * ‖z‖)⁻¹ ≤ (1 + |z.re|)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    nlinarith [abs_re_le_norm z, norm_nonneg z]
  have h3 : ((1 + |z.re|)⁻¹)^2 ≤ (1 + z.re^2)⁻¹ := by
    rw [inv_pow]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [abs_nonneg z.re, sq_abs z.re]
  unfold SC
  rw [norm_pow]
  calc _ ≤ (C * Real.exp (Real.pi / 3 * |z.im|) * (1 + |z.re|)⁻¹)^3 := by
        gcongr; exact h1.trans (by gcongr)
    _ = C^3 * Real.exp (Real.pi / 3 * |z.im|)^3 * ((1 + |z.re|)⁻¹)^2 * (1 + |z.re|)⁻¹ := by ring
    _ ≤ C^3 * Real.exp (Real.pi / 3 * |z.im|)^3 * (1 + z.re^2)⁻¹ * (1 + |z.re|)⁻¹ := by gcongr
    _ = _ := by
        rw [← Real.exp_nat_mul]; congr 4; push_cast; ring

lemma abs_SR_le_one (t : ℝ) : |SR t| ≤ 1 := by
  unfold SR
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

lemma abs_SR_le {t v : ℝ} (hv : 0 < v) (ht : v ≤ |t|) : |SR t| ≤ 0.871 / v^3 := by
  have hp := Real.pi_gt_d4
  have ht0 : 0 < |t| := hv.trans_le ht
  have ht' : Real.pi / 3 * t ≠ 0 := mul_ne_zero (by positivity) (abs_pos.mp ht0)
  unfold SR
  rw [Real.sinc_of_ne_zero ht', abs_pow, abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 3)]
  have h1 : |Real.sin (Real.pi / 3 * t)| / (Real.pi / 3 * |t|) ≤ 1 / (3.1415 / 3 * v) := by
    gcongr
    exact Real.abs_sin_le_one _
  calc _ ≤ (1 / (3.1415 / 3 * v))^3 := by gcongr
    _ = (3/3.1415)^3 / v^3 := by field_simp
    _ ≤ _ := by gcongr; norm_num

lemma SR_ge {t b : ℝ} (hb : |t| ≤ b) (hb2 : b ≤ 1/2) : (1 - (1.0472 * b)^2 / 4)^3 ≤ SR t := by
  have hp := Real.pi_lt_d4
  have h0 : 0 ≤ b := (abs_nonneg t).trans hb
  have hs : ∀ x : ℝ, 0 < x → x ≤ 1 → 1 - x^2/4 ≤ Real.sinc x := by
    intro x hx hx1
    rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
    have := (Real.sin_gt_sub_cube hx).le
    nlinarith [pow_pos hx 3]
  have ht : SR t = SR |t| := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [SR_neg]
  rw [ht]
  unfold SR
  have hx : Real.pi / 3 * |t| ≤ 1.0472 * b := by
    have : Real.pi / 3 ≤ 1.0472 := by linarith
    gcongr
  have hx0 : 0 ≤ Real.pi / 3 * |t| := by positivity
  have h1 : 1 - (1.0472 * b)^2/4 ≤ Real.sinc (Real.pi / 3 * |t|) := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h, Real.sinc_zero]; nlinarith [sq_nonneg (1.0472 * b)]
    · refine le_trans ?_ (hs _ h (by linarith))
      gcongr
  gcongr
  nlinarith

/-! ### A summable bound for the shifted values -/

/-- Bound for `|S(t+m)|` with `|m| = k`, `|t| ≤ 1/2`. -/
noncomputable def shiftBound (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1 else 0.581 * (1 / ((k:ℝ) - 1) - 1 / k)

lemma hasSum_shiftBound : HasSum shiftBound 1.581 := by
  have hn : ∀ n : ℕ, shiftBound (n + 2) = 0.581 * (1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 2)) := by
    intro n
    unfold shiftBound
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast
    congr 3
    ring
  have h : HasSum (fun n => shiftBound (n + 2)) 0.581 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have : ∀ n : ℕ, ∑ i ∈ Finset.range n, shiftBound (i + 2) = 0.581 * (1 - 1 / ((n:ℝ) + 1)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, hn]; push_cast; ring
      simp_rw [this]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1 |>.const_mul 0.581
    · intro n
      rw [hn]
      have : 1 / ((n:ℝ) + 2) ≤ 1 / ((n:ℝ) + 1) := by gcongr; norm_num
      exact mul_nonneg (by norm_num) (by linarith)
  have := (hasSum_nat_add_iff 2).mp h
  convert this using 1
  simp [Finset.sum_range_succ, shiftBound]
  norm_num

lemma hasSum_shiftBound_int : HasSum (fun m : ℤ => shiftBound m.natAbs) 3.162 := by
  have h1 := hasSum_shiftBound
  have h2 : HasSum (fun n => shiftBound (n + 1)) 1.581 := by
    have := (hasSum_nat_add_iff (f := shiftBound) 1 (g := 1.581)).mpr (by
      simpa [shiftBound] using h1)
    exact this
  have := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => shiftBound m.natAbs)
    (by simpa using h1) (by
      convert h2 using 2 with n
      congr 1)
  convert this using 1
  norm_num

lemma hasSum_shiftBound_ne :
    HasSum (fun m : {m : ℤ // m ≠ 0} => shiftBound (m : ℤ).natAbs) 3.162 := by
  have h0 : ∀ m : ℤ, m ∉ Set.range (Subtype.val : {m : ℤ // m ≠ 0} → ℤ) →
      shiftBound m.natAbs = 0 := by
    intro m hm
    have : m = 0 := by
      by_contra h
      exact hm ⟨⟨m, h⟩, rfl⟩
    simp [this, shiftBound]
  exact (Subtype.val_injective.hasSum_iff h0).mpr hasSum_shiftBound_int

lemma SR_shift_le {t : ℝ} (ht : |t| ≤ 1/2) {m : ℤ} (hm : m ≠ 0) :
    |SR (t + m)| ≤ shiftBound m.natAbs := by
  unfold shiftBound
  rw [ite_eq_right (by omega)]
  split_ifs with h
  · exact abs_SR_le_one _
  · have h2 : 2 ≤ m.natAbs := by omega
    have hk : (2:ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast h2
    have habs : ((m.natAbs : ℕ) : ℝ) = |(m:ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    set k : ℝ := (m.natAbs : ℝ)
    have hv : k - 1/2 ≤ |t + m| := by
      have := abs_sub_abs_le_abs_sub (m:ℝ) (-t)
      rw [abs_neg, sub_neg_eq_add, add_comm (m:ℝ) t] at this
      rw [habs]; linarith
    refine (abs_SR_le (by linarith) hv).trans ?_
    have e : 1 / (k - 1) - 1 / k = 1 / ((k - 1) * k) := by
      have : k - 1 ≠ 0 := by linarith
      have : k ≠ 0 := by linarith
      field_simp; ring
    rw [e, mul_one_div, div_le_div_iff₀ (by have : 0 < k - 1/2 := by linarith
                                            positivity) (mul_pos (by linarith) (by linarith))]
    have h3 : (k - 1) * k ≤ (k - 1/2)^2 := by nlinarith
    have h4 : 1.5 * (k - 1/2)^2 ≤ (k - 1/2)^3 := by
      have : (k - 1/2)^3 = (k - 1/2) * (k - 1/2)^2 := by ring
      rw [this]; gcongr; linarith
    nlinarith

end Nufft
