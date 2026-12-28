import H2ALG.PiDef

/-! # `piA` respects products -/

namespace H2ALG
universe u
variable {F : Type u} [Field F]
open A16

variable [NeZero (2 : F)]

/-- Coordinates of a symmetric element of `A16`. -/
theorem sym_coords {x : A16 F} (h : A16.invFun x = x) :
    x 3 = 0 ∧ x 5 = x 4 ∧ x 7 = -x 6 ∧ x 9 = -x 8 ∧ x 15 = -x 10 ∧ x 13 = -x 11 ∧
      x 14 = -x 12 := by
  have c := fun i => congrFun h i
  have h3 := c 3
  rw [inv_3] at h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 2 * x 3 = 0 := by linear_combination -h3
    exact (mul_eq_zero.1 this).resolve_left (NeZero.ne _)
  · have := c 4; rw [inv_4] at this; exact this
  · have := c 7; rw [inv_7] at this; exact this.symm
  · have := c 9; rw [inv_9] at this; exact this.symm
  · have := c 15; rw [inv_15] at this; exact this.symm
  · have := c 13; rw [inv_13] at this; exact this.symm
  · have := c 14; rw [inv_14] at this; exact this.symm

set_option maxHeartbeats 2000000 in
theorem piA_mul (X Y : Herm (A16.inv (F := F))) : piA (X * Y) = piA X * piA Y := by
  have two : (2 : F) ≠ 0 := NeZero.ne _
  have four : (4 : F) ≠ 0 := JA.four_ne
  have e : ∀ i j, (X * Y).val i j = (2 : F)⁻¹ • (X.val i 0 * Y.val 0 j + X.val i 1 * Y.val 1 j
      + (Y.val i 0 * X.val 0 j + Y.val i 1 * X.val 1 j)) := fun i j => by
    rw [Herm.val_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
  change JA.of (ev ((X * Y).val 0 0)) (ev ((X * Y).val 1 1)) (ev ((X * Y).val 0 1))
      (od ((X * Y).val 0 1))
    = JA.of (ev (X.val 0 0)) (ev (X.val 1 1)) (ev (X.val 0 1)) (od (X.val 0 1))
      * JA.of (ev (Y.val 0 0)) (ev (Y.val 1 1)) (ev (Y.val 0 1)) (od (Y.val 0 1))
  rw [e, e, e]
  have hx : X.val 1 0 = A16.invFun (X.val 0 1) := (X.herm 1 0).symm
  have hy : Y.val 1 0 = A16.invFun (Y.val 0 1) := (Y.herm 1 0).symm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := sym_coords (X.herm 0 0)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := sym_coords (X.herm 1 1)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := sym_coords (Y.herm 0 0)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := sym_coords (Y.herm 1 1)
  rw [hx, hy]
  generalize X.val 0 0 = x0 at *
  generalize X.val 1 1 = x1 at *
  generalize X.val 0 1 = x2 at *
  generalize Y.val 0 0 = y0 at *
  generalize Y.val 1 1 = y1 at *
  generalize Y.val 0 1 = y2 at *
  apply JA.ext <;>
  simp only [JA.mul_p, JA.mul_s, JA.mul_q, JA.mul_r, JA.mk_p, JA.mk_s, JA.mk_q, JA.mk_r,
    dot₀, dot₁, br₀, br₁, ev, od, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val, A16.add_apply, A16.smul_apply, mul_0, mul_1, mul_2, mul_3, mul_6, mul_7,
    mul_8, mul_9, mul_10, mul_11, mul_12, mul_13, mul_14, mul_15, inv_0, inv_1, inv_2, inv_3,
    inv_4, inv_5, inv_6, inv_7, inv_8, inv_9, inv_10, inv_11, inv_12, inv_13, inv_14, inv_15,
    a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, c1, c2, c3, c4, c5, c6, c7,
    d1, d2, d3, d4, d5, d6, d7] <;>
  field_simp <;> try ring

end H2ALG
