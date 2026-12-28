import MSM.Params
import MSM.Norms

/-! The matrices of Theorem D: inverse, norms, condition number. -/

namespace MSM

open Matrix

variable {p k : ℕ}

theorem B_eq : B₀ p k = !![h k, 1, 1; 3 * δ p k, 1, 1; 3, 0, h k] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, upd, A₀, u₀, v₀, mul_comm]

theorem B_e1 : B₀ p k *ᵥ ![1, 0, 0] = b₀ p k := by
  rw [B_eq]; ext i; fin_cases i <;> simp [b₀, mulVec, dotProduct, Fin.sum_univ_three]

/-- `1 / det B`. -/
noncomputable def DD (p k : ℕ) : ℝ := KK k ^ 2 / (1 - 15 / 8 * mm p k)

/-- The adjugate of `B`. -/
noncomputable def Badj (p k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![h k, -h k, 0; 3 - 3 * δ p k * h k, h k ^ 2 - 3, 3 * δ p k - h k; -3, 3, h k - 3 * δ p k]

theorem DD_det (R : Rel p k) : DD p k * (h k ^ 2 - 3 * δ p k * h k) = 1 := by
  have h1 : 1 - 15 / 8 * mm p k ≠ 0 := by have := R.m16; have := R.mpos; intro; linarith
  have h2 : h k ^ 2 - 3 * δ p k * h k = h k ^ 2 * (1 - 15 / 8 * mm p k) := by
    rw [δ_eq, ← R.mh]; ring
  have h3 : KK k ^ 2 * h k ^ 2 = 1 := by rw [← mul_pow, mul_comm, R.hK, one_pow]
  rw [DD, h2, div_mul_eq_mul_div, ← mul_assoc, h3, one_mul, div_self h1]

theorem B_mul (R : Rel p k) : B₀ p k * (DD p k • Badj p k) = 1 := by
  have e := DD_det R
  rw [B_eq, Badj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination e

theorem B_inv (R : Rel p k) : (B₀ p k)⁻¹ = DD p k • Badj p k := inv_eq_right_inv (B_mul R)

theorem B_unit (R : Rel p k) : IsUnit (B₀ p k).det := isUnit_det_of_right_inverse (B_mul R)

theorem A_unit (R : Rel p k) : IsUnit (A₀ k).det := by
  have : (A₀ k).det = h k * h k := by simp [A₀, det_fin_three]
  rw [this]; exact (mul_pos R.hpos R.hpos).ne'.isUnit

theorem B_sol (R : Rel p k) : (B₀ p k)⁻¹ *ᵥ b₀ p k = ![1, 0, 0] := by
  rw [← B_e1, mulVec_mulVec, nonsing_inv_mul _ (B_unit R), one_mulVec]

/-- Small quantities. -/
theorem Rel.small (R : Rel p k) : 0 < δ p k ∧ δ p k ≤ 1 / 2048 ∧ h k ≤ 1 / 128 := by
  have := R.spos; have := R.s1; have := R.h128
  rw [δ_eq]; refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem B_norm (R : Rel p k) : mnorm (B₀ p k) ≤ 3.7 := by
  obtain ⟨d0, d1, h1⟩ := R.small
  have h0 := R.hpos
  refine mnorm_le (by norm_num) ?_
  rw [B_eq]; simp [Fin.sum_univ_three]
  nlinarith

theorem Binv_norm (R : Rel p k) : mnorm (B₀ p k)⁻¹ ≤ 6.1 * DD p k := by
  obtain ⟨d0, d1, h1⟩ := R.small
  have h0 := R.hpos
  have hD : 0 < DD p k := by
    have := R.m16; have := R.mpos
    exact div_pos (pow_pos R.Kpos 2) (by linarith)
  refine mnorm_le (by positivity) ?_
  have a1 : h k ^ 2 ≤ 1 / 16384 := by nlinarith
  have a2 : 0 < 3 * δ p k * h k := by positivity
  have a3 : 3 * δ p k * h k ≤ 1 := by nlinarith
  have a4 : (h k - 3 * δ p k) ^ 2 ≤ 1 / 1000 := by nlinarith
  have a5 : (3 - 3 * δ p k * h k) ^ 2 ≤ 9 := by nlinarith
  have a6 : (h k ^ 2 - 3) ^ 2 ≤ 9 := by nlinarith [sq_nonneg (h k)]
  have e : ∑ i, ∑ j, ((B₀ p k)⁻¹ i j) ^ 2 = DD p k ^ 2 * (2 * h k ^ 2 + (3 - 3 * δ p k * h k) ^ 2 +
      (h k ^ 2 - 3) ^ 2 + 2 * (h k - 3 * δ p k) ^ 2 + 18) := by
    rw [B_inv R]; simp [Badj, Fin.sum_univ_three]; ring
  rw [e, mul_pow, mul_comm (6.1 ^ 2)]
  exact mul_le_mul_of_nonneg_left (by norm_num; linarith) (sq_nonneg _)

theorem cond_lt (R : Rel p k) : eps p * cond (B₀ p k) < 30 * mm p k := by
  have m16 := R.m16; have mp := R.mpos
  have hd : 0 < 1 - 15 / 8 * mm p k := by linarith
  have hD : eps p * DD p k ≤ mm p k * (128 / 113) := by
    have : eps p * KK k ^ 2 = mm p k := by rw [sq, ← mul_assoc, R.eK, R.sK]
    rw [DD, ← mul_div_assoc, this, div_le_iff₀ hd]
    nlinarith
  have h1 : cond (B₀ p k) ≤ 3.7 * (6.1 * DD p k) :=
    mul_le_mul (B_norm R) (Binv_norm R) (mnorm_nonneg _) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h1 R.epos.le
  linarith

theorem vnorm_e1 : vnorm (![1, 0, 0] : Fin 3 → ℝ) = 1 := by
  have h := vnorm_sq (![1, 0, 0] : Fin 3 → ℝ)
  have h0 := vnorm_nonneg (![1, 0, 0] : Fin 3 → ℝ)
  simp [Fin.sum_univ_three] at h
  rcases h with h | h <;> linarith

theorem b_pos : 0 < vnorm (b₀ p k) := vnorm_pos (i := 2) (by simp [b₀])

theorem cond_pos (R : Rel p k) : 0 < cond (B₀ p k) := by
  have h1 := vnorm_mulVec_le (B₀ p k) ![1, 0, 0]
  have h2 := vnorm_mulVec_le (B₀ p k)⁻¹ (b₀ p k)
  rw [B_e1, vnorm_e1, mul_one] at h1
  rw [B_sol R, vnorm_e1] at h2
  have hb := b_pos (p := p) (k := k)
  refine mul_pos (hb.trans_le h1) ?_
  by_contra hc
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hb.le
  linarith

theorem A_norm_ge : 2 ≤ mnorm (A₀ k) := by
  have h1 := vnorm_mulVec_le (A₀ k) ![0, 1, 1]
  have h2 := vnorm_sq (![0, 1, 1] : Fin 3 → ℝ)
  have h3 := vnorm_sq (A₀ k *ᵥ ![0, 1, 1])
  simp [A₀, mulVec, dotProduct, Fin.sum_univ_three] at h2 h3 h1
  have h4 := pow_le_pow_left₀ (vnorm_nonneg _) h1 2
  rw [mul_pow, h2, h3] at h4
  have := mnorm_nonneg (A₀ k)
  change _ ≤ mnorm (A₀ k) ^ 2 * _ at h4
  nlinarith [sq_nonneg (h k)]

theorem A_norm_le (R : Rel p k) : mnorm (A₀ k) ≤ 2.01 := by
  obtain ⟨d0, d1, h1⟩ := R.small
  have h0 := R.hpos
  refine mnorm_le (by norm_num) ?_
  simp [A₀, Fin.sum_univ_three]; nlinarith

theorem Ainv_norm (R : Rel p k) : mnorm (A₀ k)⁻¹ ≤ 2.01 * KK k := by
  have hK := R.hK; have K1 := R.K128
  have e : (A₀ k)⁻¹ = !![KK k, -KK k, 0; 0, 1, -KK k; 0, 0, KK k] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀, Matrix.mul_apply, Fin.sum_univ_three, hK]
  refine mnorm_le (by linarith) ?_
  rw [e]; simp [Fin.sum_univ_three]; nlinarith

/-- Condition number of `A`, as in the written proof. -/
theorem condA_lt (R : Rel p k) : cond (A₀ k) < 6.1 / h k := by
  have h1 : cond (A₀ k) ≤ 2.01 * (2.01 * KK k) :=
    mul_le_mul (A_norm_le R) (Ainv_norm R) (mnorm_nonneg _) (by norm_num)
  have h2 : 6.1 / h k = 6.1 * KK k := by
    rw [div_eq_iff R.hpos.ne']; linear_combination -6.1 * R.hK
  rw [h2]; linarith [R.Kpos]

theorem epsA_lt (R : Rel p k) : eps p * cond (A₀ k) < 30 * mm p k := by
  have h1 := mul_lt_mul_of_pos_left (condA_lt R) R.epos
  have h2 : eps p * (6.1 / h k) = 6.1 * sg p k := by
    rw [← mul_div_assoc, div_eq_iff R.hpos.ne', ← R.eK]; linear_combination -6.1 * eps p * R.hK
  have h3 : mm p k * h k ≤ mm p k * 1 := mul_le_mul_of_nonneg_left (by linarith [R.h128, R.hpos]) R.mpos.le
  rw [R.mh] at h3
  linarith [R.mpos]

theorem u_norm_le (R : Rel p k) : vnorm (u₀ p k) ≤ 1.01 := by
  obtain ⟨d0, d1, h1⟩ := R.small
  refine vnorm_le (by norm_num) ?_
  simp [u₀, Fin.sum_univ_three]; nlinarith

theorem v_norm_le : vnorm v₀ ≤ 3 := vnorm_le (by norm_num) (by simp [v₀, Fin.sum_univ_three])

theorem b_norm_le (R : Rel p k) : vnorm (b₀ p k) ≤ 3.2 := by
  obtain ⟨d0, d1, h1⟩ := R.small
  have h0 := R.hpos
  refine vnorm_le (by norm_num) ?_
  simp [b₀, Fin.sum_univ_three]; nlinarith

end MSM
