/-
The exponential martingale used in (E1) for the triangular part.
-/
import Mathlib
import GaussianTools

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Metric
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

/-! ### The triangular exponential martingale -/

section Martingale

variable {n d : ℕ}

/-- `Y_{a-1} = ∑_{b<a} v_b x_b`. -/
def partialSum (v : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (a : Fin n) : Fin d → ℝ :=
  ∑ b, if b < a then v b • x b else 0

/-- `∑_a (λ u_a ⟨x_a,Y_{a-1}⟩ - λ² u_a² |Y_{a-1}|² / 2)`. -/
noncomputable def expo (l : ℝ) (u v : Fin n → ℝ) (x : Fin n → Fin d → ℝ) : ℝ :=
  ∑ a, (l * (u a * (x a ⬝ᵥ partialSum v x a))
    - l ^ 2 / 2 * (u a ^ 2 * (partialSum v x a ⬝ᵥ partialSum v x a)))

lemma continuous_expo (l : ℝ) :
    Continuous fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → Fin d → ℝ) =>
      expo l p.1.1 p.1.2 p.2 := by
  have h : ∀ a : Fin n, Continuous fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → Fin d → ℝ) =>
      partialSum p.1.2 p.2 a := by
    intro a
    refine continuous_finsetSum _ fun b _ => ?_
    split_ifs <;> fun_prop
  unfold expo dotProduct
  fun_prop

lemma expo_succ (l : ℝ) (u v : Fin (n + 1) → ℝ) (x : Fin (n + 1) → Fin d → ℝ) :
    expo l u v x
      = expo l (fun j => u j.castSucc) (fun j => v j.castSucc) (fun j => x j.castSucc)
        + (l * (u (Fin.last n) * (x (Fin.last n) ⬝ᵥ ∑ j : Fin n, v j.castSucc • x j.castSucc))
          - l ^ 2 / 2 * (u (Fin.last n) ^ 2 * ((∑ j : Fin n, v j.castSucc • x j.castSucc)
              ⬝ᵥ ∑ j : Fin n, v j.castSucc • x j.castSucc))) := by
  have h1 : ∀ a : Fin n, partialSum v x a.castSucc
      = partialSum (fun j => v j.castSucc) (fun j => x j.castSucc) a := by
    intro a
    simp [partialSum, Fin.sum_univ_castSucc, (Fin.castSucc_lt_last a).not_gt]
  have h2 : partialSum v x (Fin.last n) = ∑ j : Fin n, v j.castSucc • x j.castSucc := by
    simp [partialSum, Fin.sum_univ_castSucc, Fin.castSucc_lt_last]
  rw [expo, Fin.sum_univ_castSucc, h2]
  simp only [h1, expo]

/-- The exponential martingale has mean one. -/
theorem lint_expo (l : ℝ) (u v : Fin n → ℝ) :
    ∫⁻ x, ex (expo l u v x) ∂(Measure.pi fun _ : Fin n => gv d) = 1 := by
  induction n with
  | zero => simp [expo, ex_zero]
  | succ n ih =>
    set u' := fun j : Fin n => u j.castSucc
    set v' := fun j : Fin n => v j.castSucc
    set U := u (Fin.last n)
    let G : (Fin d → ℝ) × (Fin n → Fin d → ℝ) → ℝ≥0∞ := fun p =>
      ex (expo l u' v' p.2 + (l * (U * (p.1 ⬝ᵥ ∑ j, v' j • p.2 j))
        - l ^ 2 / 2 * (U ^ 2 * ((∑ j, v' j • p.2 j) ⬝ᵥ ∑ j, v' j • p.2 j))))
    have hc : Continuous fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) => expo l u' v' p.2 :=
      (continuous_expo l).comp (f := fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) =>
        ((u', v'), p.2)) (by fun_prop)
    have hG : Measurable G := by
      refine measurable_ex.comp (Continuous.measurable ?_)
      refine hc.add ?_
      unfold dotProduct
      fun_prop
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gv d) (Fin.last n)
    have e : ∀ x : Fin (n + 1) → Fin d → ℝ, ex (expo l u v x)
        = G (MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) (Fin.last n) x) := by
      intro x
      have h0 : MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) (Fin.last n) x
          = (x (Fin.last n), fun j => x j.castSucc) := by
        refine Prod.ext rfl (funext fun j => ?_)
        change x ((Fin.last n).succAbove j) = _
        rw [Fin.succAbove_last]
      rw [expo_succ, h0]
    simp_rw [e]
    rw [hmp.lintegral_comp hG, lintegral_prod_symm' _ hG]
    calc _ = ∫⁻ y, ex (expo l u' v' y) ∂(Measure.pi fun _ : Fin n => gv d) := by
          refine lintegral_congr fun y => ?_
          simp only [G]
          set Z := ∑ j, v' j • y j
          have e2 : ∀ z : Fin d → ℝ, ex (expo l u' v' y + (l * (U * (z ⬝ᵥ Z))
              - l ^ 2 / 2 * (U ^ 2 * (Z ⬝ᵥ Z))))
              = ex (expo l u' v' y - l ^ 2 / 2 * (U ^ 2 * (Z ⬝ᵥ Z))) * ex (z ⬝ᵥ ((l * U) • Z)) := by
            intro z
            rw [← ex_add]; congr 1
            rw [dotProduct_smul, smul_eq_mul]; ring
          simp_rw [e2]
          rw [lintegral_const_mul _ (by unfold dotProduct; fun_prop), lint_dot, ← ex_add]
          congr 1
          rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      _ = 1 := ih u' v'

end Martingale

end B301
