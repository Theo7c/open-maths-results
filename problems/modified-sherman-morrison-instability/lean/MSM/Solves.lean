import MSM.Params

/-! Steps 1 and 2: the solves with `b` and `u`, in every summation order. -/

namespace MSM

open Matrix

variable {p k : ℕ}

theorem A_upper (i j : Fin 3) (hij : j < i) : A₀ k i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd hij (by decide))

theorem A_diag (i : Fin 3) : A₀ k i i ≠ 0 := by
  have : h k ≠ 0 := (two_zpow_pos _).ne'
  fin_cases i
  · exact this
  · exact one_ne_zero
  · exact this

/-- A solve with the factorisation of `A₀`. -/
theorem solveA (G : Good p k) {c x : Fin 3 → ℝ} (hc : ∀ i, IsFloat p (c i)) (H : IsSolve p 1 (A₀ k) c x) :
    x 2 = fl p (c 2 * KK k) ∧ x 1 = fl p (c 1 + -x 2) ∧
      ∃ s, FlSum p {c 0, -x 1, -x 2} s ∧ x 0 = fl p (s * KK k) := by
  have hp : 1 ≤ p := by have := G.a; omega
  obtain ⟨t0, t1, t2, s0, s1, s2, a0, a1, a2, b2, e2, b1, e1, b0, e0⟩ := (isSolve3 _ _ _ _).1 H
  have m10 : A₀ k 1 0 = 0 := rfl
  have m20 : A₀ k 2 0 = 0 := rfl
  have m21 : A₀ k 2 1 = 0 := rfl
  have m22 : A₀ k 2 2 = h k := rfl
  have m12 : A₀ k 1 2 = 1 := rfl
  have m11 : A₀ k 1 1 = 1 := rfl
  have m01 : A₀ k 0 1 = 1 := rfl
  have m02 : A₀ k 0 2 = 1 := rfl
  have m00 : A₀ k 0 0 = h k := rfl
  simp only [Equiv.Perm.one_apply] at a0 a1 a2
  rw [m10, zero_mul, fl_zero, neg_zero] at a1
  rw [m20, m21, zero_mul, zero_mul, fl_zero, neg_zero] at a2
  have a0 := a0.one rfl
  have a1 := a1.z1 hp (hc 1)
  have a2 := a2.z2 hp (hc 2)
  have b2 := b2.one rfl
  subst a0 a1 a2 b2
  rw [m22, div_h G] at e2
  have f2 : IsFloat p (x 2) := by rw [e2]; exact isFloat_fl hp _
  rw [m12, one_mul, fl_float f2] at b1
  have b1 := b1.two rfl
  rw [m11, div_one, b1, fl_float (isFloat_fl hp _)] at e1
  have f1 : IsFloat p (x 1) := by rw [e1]; exact isFloat_fl hp _
  rw [m01, m02, one_mul, one_mul, fl_float f1, fl_float f2] at b0
  rw [m00, div_h G] at e0
  exact ⟨e2, e1, s0, b0, e0⟩

theorem isFloat_mulK {x : ℝ} (hx : IsFloat p x) : IsFloat p (x * KK k) := hx.mul_zpow _

theorem solve_y (G : Good p k) {y : Fin 3 → ℝ} (H : IsSolve p 1 (A₀ k) (b₀ p k) y) :
    y 0 = 1 ∧ y 1 = -(3 * KK k) ∧ y 2 = 3 * KK k := by
  obtain ⟨e2, e1, s, hs, e0⟩ := solveA G (isFloat_b G.a) H
  have R := G.rel
  have b2 : b₀ p k 2 = 3 := rfl
  have b1 : b₀ p k 1 = 3 * δ p k := rfl
  have b0 : b₀ p k 0 = h k := rfl
  have := R.spos; have := R.s1; have := R.K128; have := R.hpos; have := R.h128; have := G.b; have := G.c; have := G.a
  rw [b2, fl_float (isFloat_mulK (isFloat_three G.a))] at e2
  have g3 : Grid (k : ℤ) (3 * KK k) := by simpa [KK] using grid_mk 3 (k : ℤ)
  have gh : Grid (-(k : ℤ)) (h k) := grid_zpow le_rfl
  have q1 : (2 : ℝ) ^ ((k : ℤ) + 2 - p + p - 1) = 2 * KK k := by
    rw [show (k : ℤ) + 2 - p + p - 1 = k + 1 by ring, two_mul_zpow]; rfl
  have q2 : (2 : ℝ) ^ ((k : ℤ) + 2 - p + p) = 4 * KK k := by
    rw [show (k : ℤ) + 2 - p + p = k + 1 + 1 by ring, two_mul_zpow, two_mul_zpow]; unfold KK; ring
  have q3 : (2 : ℝ) ^ ((k : ℤ) + 2 - p) = 4 * sg p k := by
    rw [show (k : ℤ) + 2 - p = k - p + 1 + 1 by ring, two_mul_zpow, two_mul_zpow]; unfold sg; ring
  have e1 : y 1 = -(3 * KK k) := by
    rw [e1, b1, e2, δ_eq]
    refine fl_near ((k : ℤ) + 2 - p) (g3.neg.mono (by omega)) ?_ ?_ ?_
    · rw [q1, abs_of_neg (by linarith)]; linarith
    · rw [q2, abs_of_neg (by linarith)]; linarith
    · rw [q3, abs_lt]; constructor <;> linarith
  refine ⟨?_, e1, e2⟩
  rw [e1, e2, b0, neg_neg] at hs
  have q4 : (4 : ℝ) * KK k ≤ 2 ^ (-(k : ℤ) + p) := by
    rw [← q2]; exact two_zpow_le.2 (by omega)
  have F : ∀ x, Grid (-(k : ℤ)) x → |x| < 4 * KK k → IsFloat p x := fun x hx hb => hx.isFloat (hb.trans_le q4)
  have g3' := g3.mono (show -(k : ℤ) ≤ k by omega)
  have hs := hs.three_exact (by simpa using isFloat_zero)
    (F _ (gh.add g3'.neg) (by rw [abs_lt]; constructor <;> linarith))
    (F _ (gh.add g3') (by rw [abs_lt]; constructor <;> linarith))
    (F _ ((gh.add g3').add g3'.neg) (by rw [abs_lt]; constructor <;> linarith))
  rw [e0, hs, show (h k + 3 * KK k + -(3 * KK k)) * KK k = h k * KK k by ring, R.hK, fl_float (isFloat_one G.a)]

theorem solve_z (G : Good p k) {z : Fin 3 → ℝ} (H : IsSolve p 1 (A₀ k) (u₀ p k) z) :
    z 0 = -mm p k ∧ z 1 = -(KK k - sg p k) ∧ z 2 = KK k := by
  obtain ⟨e2, e1, s, hs, e0⟩ := solveA G (isFloat_u G.a) H
  have R := G.rel
  have b2 : u₀ p k 2 = 1 := rfl
  have b1 : u₀ p k 1 = δ p k := rfl
  have b0 : u₀ p k 0 = 0 := rfl
  have := R.spos; have := R.s1; have := R.K128; have := G.b; have := G.c; have := G.a
  have fK : IsFloat p (KK k) := isFloat_zpow G.a _
  have fs : IsFloat p (sg p k) := isFloat_zpow G.a _
  rw [b2, one_mul, fl_float fK] at e2
  have gK : Grid ((k : ℤ) - p) (KK k) := grid_zpow (by omega)
  have gs : Grid ((k : ℤ) - p) (sg p k) := grid_zpow le_rfl
  have q1 : (2 : ℝ) ^ ((k : ℤ) - p + p - 1) = KK k / 2 := by
    have := two_mul_zpow ((k : ℤ) - p + p - 1)
    rw [show (k : ℤ) - p + p - 1 + 1 = k by ring] at this
    unfold KK; linarith
  have q2 : (2 : ℝ) ^ ((k : ℤ) - p + p) = KK k := by
    rw [show (k : ℤ) - p + p = k by ring]; rfl
  have e1 : z 1 = -(KK k - sg p k) := by
    rw [e1, b1, e2, δ_eq]
    refine fl_near ((k : ℤ) - p) (gK.sub gs).neg ?_ ?_ ?_
    · rw [q1, abs_of_neg (by linarith)]; linarith
    · rw [q2, abs_of_neg (by linarith)]; linarith
    · change _ < sg p k / 2
      rw [abs_lt]; constructor <;> linarith
  refine ⟨?_, e1, e2⟩
  rw [e1, e2, b0, neg_neg] at hs
  have fKs : IsFloat p (KK k - sg p k) :=
    (gK.sub gs).isFloat (by rw [q2, abs_of_pos (by linarith)]; linarith)
  have hs := hs.three_exact (by rw [show KK k - sg p k + -KK k = -sg p k by ring]; exact fs.neg)
    (by rw [zero_add]; exact fK.neg) (by rw [zero_add]; exact fKs)
    (by rw [show 0 + (KK k - sg p k) + -KK k = -sg p k by ring]; exact fs.neg)
  rw [e0, hs, show (0 + (KK k - sg p k) + -KK k) * KK k = -(sg p k * KK k) by ring, R.sK]
  exact fl_float (IsFloat.neg (x := mm p k) (isFloat_zpow G.a _))

end MSM
