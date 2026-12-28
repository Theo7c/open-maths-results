import H2ALG.IsH2
import H2ALG.NotSpecial

/-! # Theorem A -/

namespace H2ALG
universe u w
variable {F : Type u} [Field F] [NeZero (2 : F)]

theorem theoremA (F : Type u) [Field F] [NeZero (2 : F)] : TheoremA.{u, w} F :=
  ⟨JA F, inferInstance, inferInstance, JA.isH2, JA.finrank, JA.not_special,
    A16 F, inferInstance, inferInstance, A16.inv, A16.finrank, piA, piA_surjective, piA_mul⟩

end H2ALG
