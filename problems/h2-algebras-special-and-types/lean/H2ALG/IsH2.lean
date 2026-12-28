import H2ALG.HermId
import H2ALG.PiMul
import H2ALG.PiSurj

/-! # `JA` is an `H_2`-algebra -/

namespace H2ALG
universe u w
variable {F : Type u} [Field F] [NeZero (2 : F)]

namespace JA
theorem isCommJordan : IsCommJordan (JA F) := ⟨fun x y => by
  obtain ⟨X, rfl⟩ := piA_surjective x
  obtain ⟨Y, rfl⟩ := piA_surjective y
  simp only [← piA_mul]
  rw [IsCommJordan.lmul_comm_rmul_rmul]⟩

theorem isH2 : IsH2Algebra F (JA F) := by
  refine ⟨⟨inferInstance, inferInstance, isCommJordan⟩, ?_⟩
  refine ⟨{ toFun := fun X =>
              of ![X.val 0 0, 0, 0, 0] ![X.val 1 1, 0, 0, 0] ![X.val 0 1, 0, 0, 0] 0
            map_add' := fun X Y => ?_
            map_smul' := fun c X => ?_ }, ?_, ?_, ?_⟩
  · ja_ext <;> simp [Matrix.add_apply]
  · ja_ext <;> simp [Matrix.smul_apply]
  · intro X Y h
    have h0 : X.val 0 0 = Y.val 0 0 := congrArg (fun z : JA F => z.p 0) h
    have h1 : X.val 1 1 = Y.val 1 1 := congrArg (fun z : JA F => z.s 0) h
    have h2 : X.val 0 1 = Y.val 0 1 := congrArg (fun z : JA F => z.q 0) h
    apply Herm.val_injective
    ext i j
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h2
    · change X.val 1 0 = Y.val 1 0
      rw [← X.herm, ← Y.herm, h2]
    · exact h1
  · have e1 : (1 : Herm (Involution.id F)).val 0 0 = 1 := rfl
    have e2 : (1 : Herm (Involution.id F)).val 1 1 = 1 := rfl
    have e3 : (1 : Herm (Involution.id F)).val 0 1 = 0 := rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e1, e2, e3]
    ja_ext
  · intro X Y
    have two : (2 : F) ≠ 0 := NeZero.ne _
    have four : (4 : F) ≠ 0 := four_ne
    have hx : X.val 1 0 = X.val 0 1 := (X.herm 1 0).symm
    have hy : Y.val 1 0 = Y.val 0 1 := (Y.herm 1 0).symm
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Herm.mul_apply, smul_eq_mul, hx, hy]
    ja_ext <;> field_simp <;> try ring

end JA
end H2ALG
