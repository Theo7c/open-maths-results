import H2ALG.Obstruction
import H2ALG.Table

/-! # `JA` is not special -/

namespace H2ALG
universe u w
variable {F : Type u} [Field F] [NeZero (2 : F)]

namespace JA
set_option maxHeartbeats 1000000 in
/-- `JA` is not special. -/
theorem not_special : ¬ IsSpecial.{u, u, w} F (JA F) := by
  intro hs
  have two : (2 : F) ≠ 0 := NeZero.ne _
  have four : (4 : F) ≠ 0 := four_ne
  let e : JA F := of ![1, 0, 0, 0] 0 0 0
  let h : JA F := of 0 0 ![1, 0, 0, 0] 0
  let z₁ : JA F := of ![0, 1, 0, 0] ![0, 1, 0, 0] 0 0
  let z₂ : JA F := of ![0, 0, 1, 0] ![0, 0, 1, 0] 0 0
  let y : JA F := of 0 0 0 ![1, 0, 0]
  have key := obstruction (F := F) hs (e := e) (h := h) (z₁ := z₁) (z₂ := z₂) (y := y)
    (by simp only [e]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [h]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [e, h]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [e, z₁]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [e, z₂]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [h, z₁]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [h, z₂]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [h, y]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [e, h, z₁, z₂]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [e, h, z₁, z₂]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [y, z₁]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
    (by simp only [h, y, z₂]; ja_ext <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
  have h2 := congrArg (fun z : JA F => z.r 2) key
  simp only [h, y, z₁, z₂, mul_p, mul_s, mul_q, mul_r, mk_p, mk_s, mk_q, mk_r, zero_r,
    dot₀, dot₁, br₀, br₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.cons_val] at h2
  field_simp at h2
  ring_nf at h2
  have h1024 : (2 : F) ^ 10 = 0 := by
    first
      | linear_combination h2
      | linear_combination -h2
  exact pow_ne_zero 10 two h1024
end JA
end H2ALG
