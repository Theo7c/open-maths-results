import TCHSH.CornerPos
import TCHSH.CovI
import TCHSH.CovIr0
import TCHSH.CovIr1
import TCHSH.CovIIA
import TCHSH.CovIIB
import TCHSH.CovIIBt
import TCHSH.CovIICn
import TCHSH.CovIICt
/-! The determinant is positive for all angles in the open quarter. -/
open Matrix Real
noncomputable section
namespace TCHSH
theorem be_lower {t t0 β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (h0 : 0 < t0) (ht : t0 ≤ t) (h1 : t < π / 2)
    (h : 1.41421357 * (β - β ^ 3 / 6 + β ^ 5 / 100) ≤ t0 - t0 ^ 3 / 6) : β ≤ be t := by
  have a1 := abs_le.mp (Real.sin_bound (x := β) (by rw [abs_of_pos hβ]; exact hβ1)); rw [abs_of_pos hβ] at a1
  have a2 := Real.sin_gt_sub_cube h0
  have a3 : Real.sin t0 ≤ Real.sin t := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1.le ht
  have a4 := sqrt2_hi; have a5 := sqrt2_lo; have a6 := r2_sq
  have p3 := Real.pi_gt_three
  have s0 : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have a7 : √2 * Real.sin β ≤ Real.sin t := by nlinarith
  rw [← Real.arcsin_sin (x := β) (by linarith) (by linarith)]; unfold be
  refine Real.monotone_arcsin ?_
  rw [half2]; nlinarith
theorem sin_ge {t t0 : ℝ} (h0 : 0 < t0) (ht : t0 ≤ t) (h1 : t < π / 2) : t0 - t0 ^ 3 / 6 ≤ Real.sin t :=
  (Real.sin_gt_sub_cube h0).le.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1.le ht)
section
variable {t a b : ℝ} (h1 : t < π / 2) (ha0 : 0 < a) (ha1 : a < π / 4) (hb1 : b < π / 2)
include h1 ha0 ha1 hb1
/-- small `a` near the second zero curve -/
theorem patch_2' {t0 a0 : ℝ} (h00 : 1 / 2 ≤ t0) (ht : t0 ≤ t) (ht' : t ≤ 139 / 100) (hb : be t < b) (haa : a ≤ a0) (hq : 2 * a0 ≤ 29 / 200 * (t0 - t0 ^ 3 / 6) ^ 2) (hc : 0 ≤ t0 - t0 ^ 3 / 6)
    (hy : (π / 2 - b) * (π / 2 - be t)⁻¹ ≤ 29 / 128) : 0 < (RR t a b).det := by
  have t0' : 0 < t := by linarith
  have hbe := be_lower (β := 0.3437) (t0 := 1 / 2) (t := t) (by norm_num) (by norm_num) (by norm_num) (by linarith) h1 (by norm_num)
  have pi4 := Real.pi_lt_d4; have p3 := Real.pi_gt_three
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hr := rh_pos (b := b) t0' h1 hsb
  have hD : 0 < π / 2 - be t := by linarith [(be_facts t0' h1).2.1]
  refine patch_2 t0' h1 ht' ha0 ha1.le hb hb1.le ?_ ?_
  · rw [div_le_iff₀ hr]
    have k1 := Real.sin_le ha0.le; have k2 := Real.cos_le_one a; have k3 : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    have k4 : 2 * Real.cos a * Real.sin a ≤ 2 * a0 := by nlinarith
    have k5 := sin_ge (t := t) (t0 := t0) (by linarith) ht h1
    have k6 := rho_sq (t := t) (b := b) t0' hsb
    have k7 : Real.sin t ^ 2 / 2 ≤ rh t b := by rw [← k6]; unfold rh; nlinarith [Real.sin_sq_le_one b, sq_nonneg (Real.sin t * (1 / √2) * (Real.sin b)⁻¹)]
    have k8 : (t0 - t0 ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 := by gcongr
    linarith
  · rw [← div_eq_mul_inv, div_le_iff₀ hD] at hy; linarith
theorem det_right_low (h0 : 0 < t) (ht : t ≤ 1 / 2) (hb : be t < b) : 0 < (RR t a b).det := by
  obtain ⟨b0, b2, bs⟩ := be_facts h0 h1
  have pi4 := Real.pi_lt_d4; have p3 := Real.pi_gt_d4
  have ga : a ∈ Set.Icc (0 : ℝ) (3217 / 4096) := ⟨ha0.le, by linarith⟩
  have gt : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨h0.le, ht⟩
  have u0 : 0 ≤ b / be t - 1 := by rw [sub_nonneg, one_le_div b0]; exact hb.le
  rcases le_total b (2 * be t) with hb2 | hb2
  · rcases covIr0 ga (y := b / be t - 1) ⟨u0, by rw [sub_le_iff_le_add, div_le_iff₀ b0]; linarith⟩ gt with h | ⟨ka, ky, -⟩
    · exact pos_Ir h0 h1 hb hb1.le h
    · exact patch_R h0 h1 ⟨by linarith, by linarith [ka.1]⟩ hb (by linarith [ky.2])
  · have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hst := sg_pos h0 h1.le
    have z0 : 0 < Real.sin t * (1 / √2) * (Real.sin b)⁻¹ := by positivity
    have z1 : Real.sin t * (1 / √2) * (Real.sin b)⁻¹ ≤ 69 / 128 := by
      have k1 : Real.sin (2 * be t) ≤ Real.sin b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb1.le hb2
      rw [Real.sin_two_mul] at k1
      have k2 : 0 < Real.cos (be t) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have k3 : Real.sin (be t) ^ 2 ≤ 1 / 8 := by rw [bs, mul_pow, half_sq]; nlinarith [Real.sin_le h0.le]
      have k4 : 93 / 100 ≤ Real.cos (be t) := by nlinarith [Real.sin_sq_add_cos_sq (be t)]
      rw [← bs, ← div_eq_mul_inv, div_le_iff₀ hsb]
      have k5 : 0 < Real.sin (be t) := by rw [bs]; positivity
      nlinarith
    have hr := rh_pos (b := b) h0 h1 hsb
    have hr2 : rh t b ≤ 1 / 2 := by unfold rh; nlinarith
    have n0 : 0 ≤ 2 * Real.cos a * Real.sin a / rh t b := by
      have : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0.le (by linarith)
      have : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      positivity
    have gz : Real.sin t * (1 / √2) * (Real.sin b)⁻¹ ∈ Set.Icc (0 : ℝ) (69 / 128) := ⟨z0.le, z1⟩
    rcases le_total b (45 / 64) with hb3 | hb3
    · have gb : b ∈ Set.Icc (0 : ℝ) (45 / 64) := ⟨by linarith, hb3⟩
      rcases le_total (2 * Real.cos a * Real.sin a / rh t b) 3 with n3 | n3
      · exact pos_IICn h0 h1 ha0.le ha1.le hb hb1.le (covIICn ⟨n0, n3⟩ gz gb)
      · exact pos_IICt h0 h1 hb hb1.le n3 hr2 (covIICt ga gz gb)
    · have gy : π / 2 - b ∈ Set.Icc (0 : ℝ) (7 / 8) := ⟨by linarith, by linarith⟩
      rcases le_total (2 * Real.cos a * Real.sin a / rh t b) 3 with n3 | n3
      · rcases covIIB ⟨n0, n3⟩ gy gt with h | ⟨k1, k2, -⟩
        · exact pos_IIB h0 h1 ha0.le ha1.le hb hb1.le h
        · exact patch_2 h0 h1 (by linarith) ha0 ha1.le hb hb1.le (by linarith [k1.2]) (by linarith [k2.2])
      · exact pos_IIBt h0 h1 hb hb1.le n3 hr2 (covIIBt ga gy gt)
theorem det_right_high (ht : 1 / 2 ≤ t) (hb : be t < b) : 0 < (RR t a b).det := by
  have h0 : 0 < t := by linarith
  obtain ⟨b0, b2, bs⟩ := be_facts h0 h1
  have pi4 := Real.pi_lt_d4; have p3 := Real.pi_gt_d4
  have ga : a ∈ Set.Icc (0 : ℝ) (3217 / 4096) := ⟨ha0.le, by linarith⟩
  have gt : t ∈ Set.Icc (1 / 2 : ℝ) (3217 / 2048) := ⟨ht, by linarith⟩
  have u0 : 0 ≤ b / be t - 1 := by rw [sub_nonneg, one_le_div b0]; exact hb.le
  rcases le_total (b / be t - 1) (25 / 256) with hu | hu
  · rcases le_total a (377 / 512) with hA | hA
    · exact pos_Ir h0 h1 hb hb1.le (covIr1 ⟨ha0.le, hA⟩ ⟨u0, hu⟩ gt)
    · exact patch_R h0 h1 ⟨by linarith, by linarith⟩ hb (by linarith)
  · rw [le_sub_iff_add_le, le_div_iff₀ b0] at hu
    have hD : 0 < π / 2 - be t := by linarith
    have y0 : 0 ≤ (π / 2 - b) * (π / 2 - be t)⁻¹ := mul_nonneg (by linarith) (inv_pos.mpr hD).le
    have ey : (π / 2 - b) * (π / 2 - be t)⁻¹ * (π / 2 - be t) = π / 2 - b := by linear_combination (π / 2 - b) * (mul_inv_cancel₀ hD.ne')
    have y1 : (π / 2 - b) * (π / 2 - be t)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hD]; linarith
    -- a point with `y ≥ c` would be too close to the ideal angle
    have far : ∀ c β : ℝ, c ≤ (π / 2 - b) * (π / 2 - be t)⁻¹ → β ≤ be t → (1 - c) * (π / 2) < β * (281 / 256 - c) → c ≤ 1 → False := by
      intro c β hc hβ h2 hc1
      have := mul_le_mul_of_nonneg_right hc hD.le; rw [ey] at this
      nlinarith [mul_le_mul_of_nonneg_right hβ (by linarith : (0 : ℝ) ≤ 281 / 256 - c)]
    rcases covIIA ga ⟨y0, y1⟩ gt with h | h | h | h | h | h | h | h | h | h | h
    · exact pos_IIA h0 h1 hb hb1.le h
    · exact (far _ _ h.2.1.1 (be_lower (β := 0.3437) (t0 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) h.2.2.1 h1 (by norm_num)) (by linarith) (by norm_num)).elim
    · exact (far _ _ h.2.1.1 (be_lower (β := 0.4159) (t0 := 21 / 32) (by norm_num) (by norm_num) (by norm_num) h.2.2.1 h1 (by norm_num)) (by linarith) (by norm_num)).elim
    · exact (far _ _ h.2.1.1 (be_lower (β := 0.5095) (t0 := 13 / 16) (by norm_num) (by norm_num) (by norm_num) h.2.2.1 h1 (by norm_num)) (by linarith) (by norm_num)).elim
    · exact (far _ _ h.2.1.1 (be_lower (β := 0.6131) (t0 := 1) (by norm_num) (by norm_num) (by norm_num) h.2.2.1 h1 (by norm_num)) (by linarith) (by norm_num)).elim
    · exact (far _ _ h.2.1.1 (be_lower (β := 0.6982) (t0 := 77 / 64) (by norm_num) (by norm_num) (by norm_num) h.2.2.1 h1 (by norm_num)) (by linarith) (by norm_num)).elim
    · exact patch_2' h1 ha0 ha1 hb1 (by norm_num) h.2.2.1 (by linarith [h.2.2.2]) hb h.1.2 (by norm_num) (by norm_num) h.2.1.2
    · exact patch_2' h1 ha0 ha1 hb1 (by norm_num) h.2.2.1 (by linarith [h.2.2.2]) hb h.1.2 (by norm_num) (by norm_num) h.2.1.2
    · exact patch_2' h1 ha0 ha1 hb1 (by norm_num) h.2.2.1 (by linarith [h.2.2.2]) hb h.1.2 (by norm_num) (by norm_num) h.2.1.2
    · exact patch_2' h1 ha0 ha1 hb1 (by norm_num) h.2.2.1 (by linarith [h.2.2.2]) hb h.1.2 (by norm_num) (by norm_num) h.2.1.2
    · have hb' := be_lower (β := 0.6982) (t0 := 77 / 64) (by norm_num) (by norm_num) (by norm_num) h.2.2.1 h1 (by norm_num)
      refine (corner2 h.2.2.1 h1 ha0 h.1.2 hb1 hb ?_).det_pos
      have := mul_le_mul_of_nonneg_right h.2.1.2 hD.le; rw [ey] at this; linarith
theorem det_left (h0 : 0 < t) (hb0 : 0 < b) (hb : b ≤ be t) : 0 < (RR t a b).det := by
  obtain ⟨b0, b2, bs⟩ := be_facts h0 h1
  have pi4 := Real.pi_lt_d4; have p3 := Real.pi_gt_d4
  have y1 : b / be t ≤ 1 := by rw [div_le_one b0]; exact hb
  rcases covI (a := a) (y := b / be t) (g := t) ⟨ha0.le, by linarith⟩ ⟨by positivity, y1⟩ ⟨h0.le, by linarith⟩ with h | h | h
  · exact pos_I h0 h1 hb0.le hb h
  · exact patch_L h0 h1 ⟨by linarith, by linarith [h.1.1]⟩ ⟨by linarith, by linarith [h.2.1.1]⟩
  · have := h.2.1.2; rw [div_le_iff₀ b0] at this
    exact (corner3 h.2.2.1 h1 ha0 h.1.2 hb0 hb (by linarith)).det_pos
/-- **The determinant is positive for all angles in the open quarter.** -/
theorem det_pos_all (h0 : 0 < t) (hb0 : 0 < b) : 0 < (RR t a b).det := by
  rcases le_or_gt b (be t) with hb | hb
  · exact det_left h1 ha0 ha1 hb1 h0 hb0 hb
  · rcases le_total t (1 / 2) with ht | ht
    · exact det_right_low h1 ha0 ha1 hb1 h0 ht hb
    · exact det_right_high h1 ha0 ha1 hb1 ht hb
end
end TCHSH
#print axioms TCHSH.det_pos_all
