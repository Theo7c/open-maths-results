import H2ALG.PiDef

/-! # `piA` is onto -/

namespace H2ALG
universe u
variable {F : Type u} [Field F]
open A16

/-- A preimage in `A16` of an even and an odd element. -/
def pre (p : Fin 4 → F) (r : Fin 3 → F) : A16 F := ![p 0, p 1, p 2, r 0, 0, 0, p 3, -p 3, r 1, r 1, r 2, 0, 0, 0, 0, r 2]
theorem pre_0 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 0 = p 0 := rfl
theorem pre_1 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 1 = p 1 := rfl
theorem pre_2 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 2 = p 2 := rfl
theorem pre_3 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 3 = r 0 := rfl
theorem pre_4 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 4 = 0 := rfl
theorem pre_5 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 5 = 0 := rfl
theorem pre_6 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 6 = p 3 := rfl
theorem pre_7 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 7 = -p 3 := rfl
theorem pre_8 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 8 = r 1 := rfl
theorem pre_9 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 9 = r 1 := rfl
theorem pre_10 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 10 = r 2 := rfl
theorem pre_11 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 11 = 0 := rfl
theorem pre_12 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 12 = 0 := rfl
theorem pre_13 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 13 = 0 := rfl
theorem pre_14 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 14 = 0 := rfl
theorem pre_15 (p : Fin 4 → F) (r : Fin 3 → F) : pre p r 15 = r 2 := rfl

theorem pre_sym (p : Fin 4 → F) : A16.inv.toFun (pre p 0) = pre p 0 := by
  change A16.invFun (pre p 0) = pre p 0
  apply A16.ext <;> simp only [inv_0, inv_1, inv_2, inv_3, inv_4, inv_5, inv_6, inv_7, inv_8, inv_9, inv_10, inv_11, inv_12, inv_13, inv_14, inv_15,
    pre_0, pre_1, pre_2, pre_3, pre_4, pre_5, pre_6, pre_7, pre_8, pre_9, pre_10, pre_11, pre_12, pre_13, pre_14, pre_15,
    Pi.zero_apply, neg_zero, neg_neg]

variable [NeZero (2 : F)]

theorem ev_pre (p : Fin 4 → F) (r : Fin 3 → F) : ev (pre p r) = p := by
  have two : (2 : F) ≠ 0 := NeZero.ne _
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change (2 : F)⁻¹ * (p 3 - -p 3) = p 3
    field_simp; ring

theorem od_pre (p : Fin 4 → F) (r : Fin 3 → F) : od (pre p r) = r := by
  have two : (2 : F) ≠ 0 := NeZero.ne _
  funext i
  fin_cases i
  · rfl
  · change (2 : F)⁻¹ * (r 1 + r 1) = r 1
    field_simp; ring
  · change (2 : F)⁻¹ * (r 2 + r 2 - 0 - 0 + 0 + 0) = r 2
    field_simp; ring

theorem piA_surjective : Function.Surjective (piA (F := F)) := by
  intro x
  refine ⟨⟨!![pre x.p 0, pre x.q x.r; A16.inv.toFun (pre x.q x.r), pre x.s 0],
    fun i j => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact pre_sym _
    · exact A16.inv.invol _
    · rfl
    · exact pre_sym _
  · change JA.of (ev (pre x.p 0)) (ev (pre x.s 0)) (ev (pre x.q x.r)) (od (pre x.q x.r)) = x
    rw [ev_pre, ev_pre, ev_pre, od_pre]; rfl

end H2ALG
