import H2ALG.Table
import H2ALG.A16

/-! # The homomorphism `H_2(A16,*) → JA` -/

namespace H2ALG
universe u w
variable {F : Type u} [Field F]

namespace A16
/-- Image of an element of `A16` in the even part `S₀`. -/
def ev (x : A16 F) : Fin 4 → F := ![x 0, x 1, x 2, 2⁻¹ * (x 6 - x 7)]
/-- Image of an element of `A16` in the odd part `S₁`: `[z1,z2]`, `z1.m`, `P+Q`, `P-R` go
to 0. -/
def od (x : A16 F) : Fin 3 → F :=
  ![x 3, 2⁻¹ * (x 8 + x 9), 2⁻¹ * (x 10 + x 15 - x 12 - x 14 + x 11 + x 13)]
end A16
open A16

/-- The map `H_2(A16,*) → JA`. -/
def piA : Herm (A16.inv (F := F)) →ₗ[F] JA F where
  toFun X := JA.of (ev (X.val 0 0)) (ev (X.val 1 1)) (ev (X.val 0 1)) (od (X.val 0 1))
  map_add' X Y := by
    apply JA.ext <;>
    simp only [JA.add_p, JA.add_s, JA.add_q, JA.add_r, JA.mk_p, JA.mk_s, JA.mk_q, JA.mk_r,
      map_add, Matrix.add_apply, ev, od, A16.add_apply, Pi.add_apply, Matrix.cons_val] <;> ring
  map_smul' c X := by
    apply JA.ext <;>
    simp only [JA.smul_p, JA.smul_s, JA.smul_q, JA.smul_r, JA.mk_p, JA.mk_s, JA.mk_q, JA.mk_r,
      map_smul, Matrix.smul_apply, ev, od, A16.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Matrix.cons_val] <;> ring

end H2ALG
