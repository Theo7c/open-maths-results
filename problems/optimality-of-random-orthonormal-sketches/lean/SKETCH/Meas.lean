import SKETCH.Mat

/-! Measurability of the matrix operations used. -/

open MeasureTheory Matrix

namespace SKETCH
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] {X : Type*} [MeasurableSpace X]

theorem meas_mul {f : X → Matrix ι κ 𝕜} {g : X → Matrix κ ρ 𝕜} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x * g x := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [mul_apply]
  exact Finset.measurable_sum _ fun k _ => hf.eval_matrix.mul hg.eval_matrix

theorem meas_star {f : X → Matrix ι κ 𝕜} (hf : Measurable f) : Measurable fun x => (f x)ᴴ := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact RCLike.continuous_conj.measurable.comp hf.eval_matrix

theorem meas_sub {f g : X → Matrix ι κ 𝕜} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x - g x := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact hf.eval_matrix.sub hg.eval_matrix

theorem meas_det {f : X → Matrix κ κ 𝕜} (hf : Measurable f) : Measurable fun x => (f x).det :=
  (Continuous.matrix_det continuous_id).measurable.comp hf

theorem meas_inv {f : X → Matrix κ κ 𝕜} (hf : Measurable f) : Measurable fun x => (f x)⁻¹ := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact (meas_det hf).inv.mul
    ((Continuous.matrix_adjugate continuous_id).measurable.comp hf).eval_matrix

theorem meas_trace {f : X → Matrix κ κ 𝕜} (hf : Measurable f) : Measurable fun x => (f x).trace :=
  Finset.measurable_sum _ fun _ _ => hf.eval_matrix

theorem meas_frob {f : X → Matrix ι κ 𝕜} (hf : Measurable f) : Measurable fun x => frobSq (f x) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => hf.eval_matrix.norm.pow_const 2

theorem meas_unitary : Measurable (fun U : unitaryGroup ι 𝕜 => U.1) := measurable_subtype_coe

theorem meas_unitary_inv : Measurable (fun U : unitaryGroup ι 𝕜 => (U⁻¹).1) :=
  meas_star meas_unitary

end SKETCH
