import H2ALG.ThmB

/-! # Final theorems (statements in `H2ALG/Defs.lean`) -/

namespace H2ALG
universe u w

theorem main_A (F : Type u) [Field F] [NeZero (2 : F)] : TheoremA.{u, w} F := theoremA F
theorem main_B (F : Type u) [Field F] [NeZero (2 : F)] : TheoremB.{u, w} F := theoremB F

end H2ALG

#print axioms H2ALG.main_A
#print axioms H2ALG.main_B
