import MSM.Trace

/-! Steps 7 and 8, stored or fused. -/

namespace MSM

variable {p k : ℕ} {y z d w : Fin 3 → ℝ} {θ₁ q t T : ℝ}

/-- `(T - t)K` is a float. -/
theorem Facts.fD (G : Good p k) (F : Facts p k y z d w θ₁ q t T) :
    Grid (4 + 3 * (k : ℤ) - 2 * p) (t * KK k) ∧ Grid (4 + 3 * (k : ℤ) - 2 * p) (T * KK k) ∧
      IsFloat p (T * KK k - t * KK k) := by
  have R := G.rel; have mp := R.mpos; have Kp := R.Kpos
  have mK : 0 < mm p k * KK k := mul_pos mp Kp
  have b1 : 9 * mm p k * KK k < t * KK k := mul_lt_mul_of_pos_right F.t1 Kp
  have b2 : t * KK k < 11.1 * mm p k * KK k := mul_lt_mul_of_pos_right F.t2 Kp
  have b3 : 9 * mm p k * KK k < T * KK k := mul_lt_mul_of_pos_right F.T1 Kp
  have b4 : T * KK k < 13.7 * mm p k * KK k := mul_lt_mul_of_pos_right F.T2 Kp
  have g1 := grid_U (isFloat_mulK (k := k) F.ft) (by rw [abs_of_pos (by linarith)]; linarith)
  have g2 := grid_U (isFloat_mulK (k := k) F.fT) (by rw [abs_of_pos (by linarith)]; linarith)
  exact ⟨g1, g2, isFloat_U (g2.sub g1) (by rw [abs_lt]; constructor <;> linarith)⟩

theorem Facts.x0 (G : Good p k) (F : Facts p k y z d w θ₁ q t T) :
    |fl p (1 - mm p k * T) - (1 - mm p k * T)| ≤ eps p := by
  have R := G.rel; have mp := R.mpos; have := R.m16
  have h1 := F.T1; have h2 := F.T2
  have a1 : 0 < mm p k * T := mul_pos mp (by linarith)
  have a2 : mm p k * T ≤ 1 / 16 * 1 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  refine (fl_err p _).trans ?_
  rw [abs_of_pos (by linarith)]
  nlinarith [R.epos]

/-- `Tσ` is small against `(T - t)K`. -/
theorem Facts.Ts (G : Good p k) (F : Facts p k y z d w θ₁ q t T) :
    0 < T * sg p k ∧ 9 * (mm p k * sg p k) < T * sg p k ∧ T * sg p k < 13.7 * (mm p k * sg p k) ∧
      26 * (mm p k * mm p k * KK k) < T * KK k - t * KK k ∧
      T * KK k - t * KK k < 41.2 * (mm p k * mm p k * KK k) ∧
      mm p k * sg p k ≤ mm p k * mm p k * KK k / 128 := by
  have R := G.rel; have mp := R.mpos; have Kp := R.Kpos; have sp := R.spos
  have h1 : 9 * mm p k * sg p k < T * sg p k := mul_lt_mul_of_pos_right F.T1 sp
  have h2 : T * sg p k < 13.7 * mm p k * sg p k := mul_lt_mul_of_pos_right F.T2 sp
  have h3 : 26 * (mm p k * mm p k) * KK k < (T - t) * KK k := mul_lt_mul_of_pos_right F.D1 Kp
  have h4 : (T - t) * KK k < 41.2 * (mm p k * mm p k) * KK k := mul_lt_mul_of_pos_right F.D2 Kp
  have ms : 0 < mm p k * sg p k := mul_pos mp sp
  have h5 : 128 * sg p k ≤ mm p k * KK k := by
    have h6 : mm p k * (128 * h k) ≤ mm p k * 1 := mul_le_mul_of_nonneg_left R.h128 mp.le
    have h7 : mm p k * 1 ≤ mm p k * KK k := mul_le_mul_of_nonneg_left (by linarith [R.K128]) mp.le
    have := R.mh
    linarith
  have h8 : mm p k * (128 * sg p k) ≤ mm p k * (mm p k * KK k) := mul_le_mul_of_nonneg_left h5 mp.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Steps 7 and 8 with the vector of Step 7 stored. -/
theorem Facts.stored (G : Good p k) (F : Facts p k y z d w θ₁ q t T) :
    |fl p (w 0 - fl p (z 0 * θ₁)) - (1 - mm p k * T)| ≤ eps p ∧
    fl p (w 1 - fl p (z 1 * θ₁)) = 16 * (mm p k * sg p k) - (T * KK k - t * KK k) ∧
    fl p (w 2 - fl p (z 2 * θ₁)) = T * KK k - t * KK k := by
  obtain ⟨g1, g2, fD⟩ := F.fD G
  have R := G.rel; have mp := R.mpos; have Kp := R.Kpos; have sp := R.spos
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := F.Ts G
  have hx := F.x0 G
  have ms : 0 < mm p k * sg p k := mul_pos mp sp
  have mK : 0 < mm p k * KK k := mul_pos mp Kp
  have b1 : 9 * mm p k * KK k < t * KK k := mul_lt_mul_of_pos_right F.t1 Kp
  have b2 : t * KK k < 11.1 * mm p k * KK k := mul_lt_mul_of_pos_right F.t2 Kp
  have b3 : 9 * mm p k * KK k < T * KK k := mul_lt_mul_of_pos_right F.T1 Kp
  have b4 : T * KK k < 13.7 * mm p k * KK k := mul_lt_mul_of_pos_right F.T2 Kp
  have b5 : mm p k * sg p k ≤ mm p k * KK k / 256 := by
    have : mm p k * (256 * sg p k) ≤ mm p k * KK k :=
      mul_le_mul_of_nonneg_left (by linarith [R.s1, R.K128]) mp.le
    linarith
  have gU : Grid (4 + 3 * (k : ℤ) - 2 * p) (16 * (mm p k * sg p k)) := by rw [← U_eq]; exact grid_zpow le_rfl
  rw [F.w0, F.w1, F.w2, F.z0, F.z1, F.z2, F.hθ]
  refine ⟨?_, ?_, ?_⟩
  · have fm : IsFloat p (T * mm p k) := F.fT.mul_zpow _
    rw [show -mm p k * -T = T * mm p k by ring, fl_float fm, mul_comm T]; exact hx
  · have e : fl p (-(KK k - sg p k) * -T) = T * KK k - 16 * (mm p k * sg p k) := by
      rw [show -(KK k - sg p k) * -T = T * KK k - T * sg p k by ring]
      refine fl_U (g2.sub gU) ?_ ?_ ?_ ?_
      · linarith
      · linarith
      · linarith
      · rw [abs_lt]; constructor <;> linarith
    rw [e, show t * KK k - (T * KK k - 16 * (mm p k * sg p k)) =
      16 * (mm p k * sg p k) - (T * KK k - t * KK k) by ring]
    refine fl_float (isFloat_U (gU.sub (g2.sub g1)) ?_)
    rw [abs_lt]; constructor <;> linarith
  · rw [show KK k * -T = -(T * KK k) by ring, fl_float (isFloat_mulK F.fT).neg,
      show -(t * KK k) - -(T * KK k) = T * KK k - t * KK k by ring, fl_float fD]

/-- Steps 7 and 8 as one fused multiply-add. -/
theorem Facts.fma (G : Good p k) (F : Facts p k y z d w θ₁ q t T) :
    |fl p (w 0 - z 0 * θ₁) - (1 - mm p k * T)| ≤ eps p ∧
    |fl p (w 1 - z 1 * θ₁) - (T * sg p k - (T * KK k - t * KK k))| ≤ eps p * (T * KK k - t * KK k) ∧
    fl p (w 2 - z 2 * θ₁) = T * KK k - t * KK k := by
  obtain ⟨g1, g2, fD⟩ := F.fD G
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := F.Ts G
  have hx := F.x0 G
  have R := G.rel; have mp := R.mpos; have sp := R.spos
  have ms : 0 < mm p k * sg p k := mul_pos mp sp
  rw [F.w0, F.w1, F.w2, F.z0, F.z1, F.z2, F.hθ]
  refine ⟨?_, ?_, ?_⟩
  · rw [show -mm p k * -T = mm p k * T by ring]; exact hx
  · rw [show t * KK k - -(KK k - sg p k) * -T = T * sg p k - (T * KK k - t * KK k) by ring]
    refine (fl_err p _).trans (mul_le_mul_of_nonneg_left ?_ R.epos.le)
    rw [abs_le]; constructor <;> linarith
  · rw [show -(t * KK k) - KK k * -T = T * KK k - t * KK k by ring, fl_float fD]

end MSM
