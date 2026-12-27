/-
The matrix with independent Gaussian columns, and operator-norm witnesses.
-/
import Mathlib
import EnergyLemma
import NashLemma
import GaussianTools

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Metric
open scoped Matrix.Norms.L2Operator ENNReal RealInnerProductSpace

/-! ### The matrix with given columns, and operator-norm witnesses -/

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The law of `d` independent standard Gaussian columns in `ℝ^d`. -/
noncomputable abbrev colLaw (d : ℕ) : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ => gv d

/-- The matrix with columns `x_1,…,x_d`. -/
def mat (x : Fin d → Fin d → ℝ) : Mat := of fun i j => x j i

/-- Strictly lower triangular part of `XᵀX`. -/
def lowerPart (x : Fin d → Fin d → ℝ) : Mat := of fun a b => if b < a then x a ⬝ᵥ x b else 0

lemma inner_dot (a b : Eu d) : ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

lemma exists_witness (M : Mat) {s : ℝ} (hs : 0 ≤ s) (h : s < ‖M‖) :
    ∃ v : Eu d, ‖v‖ = 1 ∧ s < ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ := by
  by_contra! hc
  refine absurd h (not_lt.2 ?_)
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hs fun x => ?_
  change ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ s * ‖x‖
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have := hc (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne'])
  rw [WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_le_iff₀ hx'] at this
  linarith

lemma exists_bilinear_witness (M : Mat) {s : ℝ} (hs : 0 ≤ s) (h : s < ‖M‖) :
    ∃ u v : Eu d, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ s < u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  obtain ⟨v, hv, h1⟩ := exists_witness M hs h
  set y : Eu d := WithLp.toLp 2 (M *ᵥ v.ofLp)
  have hy : 0 < ‖y‖ := hs.trans_lt h1
  refine ⟨‖y‖⁻¹ • y, v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne'], hv, ?_⟩
  have e : (‖y‖⁻¹ • y).ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ‖y‖ := by
    change (‖y‖⁻¹ • y).ofLp ⬝ᵥ y.ofLp = ‖y‖
    rw [← inner_dot, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rwa [e]

end B301
