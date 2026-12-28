import SKETCH.PartA
import SKETCH.PartB
import SKETCH.CounterC
import SKETCH.Sanity

/-! Final statements. -/

namespace SKETCH

/-- Conjecture 7.1(a), real and complex. -/
theorem partA : SketchAndSolveOptimal ℝ ∧ SketchAndSolveOptimal ℂ :=
  ⟨sketchAndSolveOptimal ℝ, sketchAndSolveOptimal ℂ⟩

/-- Conjecture 7.1(b), real and complex. -/
theorem partB : RandomizedSVDOptimal ℝ ∧ RandomizedSVDOptimal ℂ :=
  ⟨randomizedSVDOptimal ℝ, randomizedSVDOptimal ℂ⟩

/-- Conjecture 7.1(c) is false as stated (complex case). -/
theorem partC : ¬ NystromOptimal.{0} ℂ := not_nystromOptimal

end SKETCH

#print axioms SKETCH.partA
#print axioms SKETCH.partB
#print axioms SKETCH.partC
#print axioms SKETCH.lsq_pos
#print axioms SKETCH.tailSq_pos
