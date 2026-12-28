import MSM.Data
import MSM.Final

/-! Solver assumption, forward error and residual of every run. -/

namespace MSM

open Matrix

variable {p k : ℕ}

theorem solverOK_mid (R : Rel p k) {c x : Fin 3 → ℝ} (h0 : c 0 = h k * x 0 + x 1 + x 2)
    (h2 : c 2 = h k * x 2) (h1 : |c 1 - (x 1 + x 2)| ≤ 2 * (eps p * |x 2|)) (hx : x 2 ≠ 0) :
    SolverOK 1 (eps p) (A₀ k) c x := by
  have ep := R.epos
  have a1 := A_norm_ge (k := k)
  have a2 : |x 2| ≤ vnorm x := abs_le_vnorm x 2
  have a3 : eps p * |x 2| ≤ eps p * vnorm x := mul_le_mul_of_nonneg_left a2 ep.le
  have a4 : 0 ≤ eps p * vnorm x := mul_nonneg ep.le (vnorm_nonneg _)
  have a5 : 2 * (eps p * vnorm x) ≤ mnorm (A₀ k) * (eps p * vnorm x) := mul_le_mul_of_nonneg_right a1 a4
  refine solverOK_of (by linarith) (vnorm_pos hx) ?_
  have : vnorm (c - A₀ k *ᵥ x) ≤ |c 1 - (x 1 + x 2)| := by
    refine vnorm_le (abs_nonneg _) (le_of_eq ?_)
    rw [sq_abs]
    have e0 : (c - A₀ k *ᵥ x) 0 = 0 := by
      simp [A₀, dotProduct, Fin.sum_univ_three, h0]
    have e1 : (c - A₀ k *ᵥ x) 1 = c 1 - (x 1 + x 2) := by
      simp [A₀, dotProduct, Fin.sum_univ_three]
    have e2 : (c - A₀ k *ᵥ x) 2 = 0 := by
      simp [A₀, dotProduct, Fin.sum_univ_three, h2]
    rw [Fin.sum_univ_three, e0, e1, e2]; ring
  linarith

variable {y z d w x : Fin 3 → ℝ} {θ₁ q t T : ℝ}

theorem Facts.solves (G : Good p k) (F : Facts p k y z d w θ₁ q t T) :
    SolverOK 1 (eps p) (A₀ k) (b₀ p k) y ∧ SolverOK 1 (eps p) (A₀ k) (u₀ p k) z ∧
      SolverOK 1 (eps p) (A₀ k) d w := by
  have R := G.rel
  have hK := R.hK; have mh := R.mh; have eK := R.eK; have sp := R.spos; have Kp := R.Kpos; have mp := R.mpos
  have tK : 0 < t * KK k := mul_pos (by linarith [F.t1]) Kp
  refine ⟨solverOK_mid R ?_ ?_ ?_ ?_, solverOK_mid R ?_ ?_ ?_ ?_, solverOK_mid R ?_ ?_ ?_ ?_⟩
  · rw [F.y0, F.y1, F.y2, show b₀ p k 0 = h k from rfl]; ring
  · rw [F.y2, show b₀ p k 2 = 3 from rfl]; linear_combination -3 * hK
  · rw [F.y1, F.y2, show b₀ p k 1 = 3 * δ p k from rfl, δ_eq, abs_of_pos (by linarith : 0 < 3 * KK k), abs_le]
    constructor <;> linarith
  · rw [F.y2]; intro; linarith
  · rw [F.z0, F.z1, F.z2, show u₀ p k 0 = 0 from rfl]; linear_combination mh
  · rw [F.z2, show u₀ p k 2 = 1 from rfl, hK]
  · rw [F.z1, F.z2, show u₀ p k 1 = δ p k from rfl, δ_eq, abs_of_pos Kp, abs_le]; constructor <;> linarith
  · rw [F.z2]; exact Kp.ne'
  · rw [F.d0, F.w0, F.w1, F.w2]; ring
  · rw [F.d2, F.w2]; linear_combination t * hK
  · have h1 : 9 * mm p k * sg p k < t * sg p k := mul_lt_mul_of_pos_right F.t1 sp
    have h2 : eps p * (t * KK k) = t * sg p k := by rw [← eK]; ring
    have := F.q1; have := F.q2; have ms := mul_pos mp sp
    rw [F.d1, F.w1, F.w2, abs_neg, abs_of_pos tK, h2, abs_le]; constructor <;> linarith
  · rw [F.w2]; intro; linarith

/-- Forward error from the last component. -/
theorem relErr_ge (R : Rel p k) (x : Fin 3 → ℝ) : x 2 ≤ relErr (B₀ p k) (b₀ p k) x := by
  rw [relErr, B_sol R, vnorm_e1, div_one]
  refine le_trans ?_ (abs_le_vnorm _ 2)
  simpa using le_abs_self (x 2)

/-- Residual bound from the second component. -/
theorem omegaS_gt (R : Rel p k) {c : ℝ} (hc : 0 ≤ c) (x0 : |x 0| ≤ 1) (x1 : |x 1| ≤ 41.2) (x2 : |x 2| ≤ 41.2)
    (hr : c * 321.2 < |3 * δ p k * (1 - x 0) - (x 1 + x 2)|) :
    c < omegaS (A₀ k) (u₀ p k) v₀ (b₀ p k) x := by
  have hx : vnorm x ≤ 60 := by
    refine vnorm_le (by norm_num) ?_
    have a0 : x 0 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) x0
    have a1 := sq_le_sq' (abs_le.1 x1).1 (abs_le.1 x1).2
    have a2 := sq_le_sq' (abs_le.1 x2).1 (abs_le.1 x2).2
    rw [Fin.sum_univ_three]; norm_num at a1 a2 ⊢; linarith
  have huv : vnorm (u₀ p k) * vnorm v₀ ≤ 1.01 * 3 :=
    mul_le_mul (u_norm_le R) v_norm_le (vnorm_nonneg _) (by norm_num)
  have hA := A_norm_le R
  have h1 : (mnorm (A₀ k) + vnorm (u₀ p k) * vnorm v₀) * vnorm x ≤ 5.3 * 60 :=
    mul_le_mul (by linarith) hx (vnorm_nonneg _) (by norm_num)
  have h2 : 0 ≤ (mnorm (A₀ k) + vnorm (u₀ p k) * vnorm v₀) * vnorm x :=
    mul_nonneg (add_nonneg (mnorm_nonneg _) (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))) (vnorm_nonneg _)
  have hb := b_norm_le R
  have hb0 := b_pos (p := p) (k := k)
  have e1 : (b₀ p k - upd (A₀ k) (u₀ p k) v₀ *ᵥ x) 1 = 3 * δ p k * (1 - x 0) - (x 1 + x 2) := by
    change (b₀ p k - B₀ p k *ᵥ x) 1 = _
    rw [B_eq]; simp [b₀, dotProduct, Fin.sum_univ_three]; ring
  have h3 := abs_le_vnorm (b₀ p k - upd (A₀ k) (u₀ p k) v₀ *ᵥ x) 1
  rw [e1] at h3
  rw [omegaS, lt_div_iff₀ (by linarith)]
  have : c * ((mnorm (A₀ k) + vnorm (u₀ p k) * vnorm v₀) * vnorm x + vnorm (b₀ p k)) ≤ c * 321.2 :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  linarith

/-- The first component. -/
theorem Facts.first (G : Good p k) (F : Facts p k y z d w θ₁ q t T) {a : ℝ}
    (ha : |a - (1 - mm p k * T)| ≤ eps p) :
    |a| ≤ 1 ∧ 0 ≤ 1 - a ∧ sg p k * (1 - a) ≤ 13.71 * (mm p k * (mm p k * sg p k)) := by
  have R := G.rel
  have mp := R.mpos; have em := R.em; have ep := R.epos; have m16 := R.m16
  have h1 : mm p k * (9 * mm p k) < mm p k * T := mul_lt_mul_of_pos_left F.T1 mp
  have h2 : mm p k * T < mm p k * (13.7 * mm p k) := mul_lt_mul_of_pos_left F.T2 mp
  have h3 : mm p k * mm p k ≤ mm p k * (1 / 16) := mul_le_mul_of_nonneg_left (by linarith) mp.le
  obtain ⟨h4, h5⟩ := abs_le.1 ha
  have h6 : 1 - a ≤ 13.71 * (mm p k * mm p k) := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 R.spos.le
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem Facts.resid (G : Good p k) (F : Facts p k y z d w θ₁ q t T) {a c g : ℝ}
    (h0 : |x 0 - (1 - mm p k * T)| ≤ eps p) (h2 : x 2 = T * KK k - t * KK k)
    (h1 : a * (mm p k * sg p k) - g * (mm p k * (mm p k * sg p k)) ≤ x 1 + x 2) (hx1 : |x 1| ≤ 41.2)
    (hg : 0 ≤ g) (hc : 0 ≤ c) (hacg : c * 321.2 + (25.71 + g) / 16 < a) :
    c * (mm p k * sg p k) < omegaS (A₀ k) (u₀ p k) v₀ (b₀ p k) x := by
  have R := G.rel
  have mp := R.mpos; have sp := R.spos; have m16 := R.m16
  have ms : 0 < mm p k * sg p k := mul_pos mp sp
  obtain ⟨b1, b2, b3⟩ := F.first G h0
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := F.Ts G
  have hX := R.X1
  have hX0 : 0 < mm p k * mm p k * KK k := mul_pos (mul_pos mp mp) R.Kpos
  refine omegaS_gt R (mul_nonneg hc ms.le) b1 hx1 ?_ ?_
  · rw [h2, abs_le]; constructor <;> linarith
  · have e1 : 0 ≤ sg p k * (1 - x 0) := mul_nonneg sp.le b2
    have e2 : mm p k * (mm p k * sg p k) ≤ 1 / 16 * (mm p k * sg p k) :=
      mul_le_mul_of_nonneg_right (by linarith) ms.le
    have e3 := mul_le_mul_of_nonneg_left e2 hg
    have e4 := mul_lt_mul_of_pos_right hacg ms
    rw [abs_sub_comm, δ_eq]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith

end MSM
