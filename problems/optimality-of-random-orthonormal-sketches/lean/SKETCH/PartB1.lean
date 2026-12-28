import SKETCH.Haar
import SKETCH.Common

/-! Conjecture 7.1(b): algebra of the reflection and the limit of large leading singular values. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter
open scoped ENNReal Topology

namespace SKETCH
set_option linter.unusedSectionVars false

section
variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {pc : ℕ}

/-- The singular values: `c` on the first block, `1` on the second. -/
def Dg (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (c : 𝕜) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 :=
  diagonal (Sum.elim (fun _ => c) fun _ => 1)

theorem Dg_mul_inl (c : 𝕜) (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) (a j) :
    (Dg ι κ c * B) (Sum.inl a) j = c * B (Sum.inl a) j := by simp [Dg, diagonal_mul]

theorem Dg_mul_inr (c : 𝕜) (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) (a j) :
    (Dg ι κ c * B) (Sum.inr a) j = B (Sum.inr a) j := by simp [Dg, diagonal_mul]

theorem Dg_inv {c : 𝕜} (hc : c ≠ 0) : Dg ι κ c * Dg ι κ c⁻¹ = 1 := by
  rw [Dg, Dg, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; rcases i with a | b <;> simp [hc]

theorem Dg_star {c : 𝕜} (hc : c ≠ 0) (hs : star c = c) : (Dg ι κ c⁻¹)ᴴ * Dg ι κ c = 1 := by
  have hs' : (starRingEnd 𝕜) c = c := hs
  rw [Dg, Dg, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; rcases i with a | b <;> simp [hc, hs']

/-- The quantity bounding the loss, for leading singular value `c`. -/
noncomputable def chik (c : 𝕜) (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) : ℝ :=
  RCLike.re (B * ((Dg ι κ c⁻¹ * B)ᴴ * (Dg ι κ c⁻¹ * B))⁻¹ * Bᴴ).trace

theorem meas_chik (c : 𝕜) : Measurable (chik c : Matrix (ι ⊕ κ) (Fin pc) 𝕜 → ℝ) := by
  have h : Measurable fun B : Matrix (ι ⊕ κ) (Fin pc) 𝕜 => Dg ι κ c⁻¹ * B :=
    meas_mul measurable_const measurable_id
  exact RCLike.measurable_re.comp (meas_trace (meas_mul (meas_mul measurable_id
    (meas_inv (meas_mul (meas_star h) h))) (meas_star measurable_id)))

theorem frobSq_double (M : Matrix ι κ 𝕜) : frobSq (M + M) = 4 * frobSq M := by
  simp only [frobSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.add_apply, ← two_mul, norm_mul, RCLike.norm_ofNat]; ring

theorem prj_frob {c : 𝕜} (hc : c ≠ 0) (hs : star c = c) (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) :
    frobSq (prj (Dg ι κ c⁻¹ * B) * Dg ι κ c) = chik c B := by
  have h1 : (Dg ι κ c⁻¹ * B)ᴴ * Dg ι κ c = Bᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, Dg_star hc hs, Matrix.mul_one]
  rw [prj, Matrix.mul_assoc _ _ (Dg ι κ c), h1, frob_quot]
  rfl

theorem refl_inv {ν : Type} [Fintype ν] [DecidableEq ν] (E : Matrix ν (Fin pc) 𝕜)
    (U : unitaryGroup ν 𝕜) :
    ((refl E * U)⁻¹).1 = (U⁻¹).1 - ((U⁻¹).1 * prj E + (U⁻¹).1 * prj E) := by
  rw [_root_.mul_inv_rev]
  change (U⁻¹).1 * (1 - (prj E + prj E))ᴴ = _
  rw [conjTranspose_sub, conjTranspose_add, prj_star, conjTranspose_one, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_one]

theorem gram_split (a : 𝕜) (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) :
    (Dg ι κ a * B)ᴴ * (Dg ι κ a * B) = (star a * a) • ((top B)ᴴ * top B) + (bot B)ᴴ * bot B := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, mul_apply, mul_apply, mul_apply, Fintype.sum_sum_type,
    smul_eq_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, conjTranspose_apply, Dg_mul_inl, Dg_mul_inl, star_mul]
    simp only [top, submatrix_apply, id]; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, conjTranspose_apply, Dg_mul_inr, Dg_mul_inr]
    rfl

theorem trace_split (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) (X : Matrix (Fin pc) (Fin pc) 𝕜) :
    (B * X * Bᴴ).trace = (top B * X * (top B)ᴴ).trace + (bot B * X * (bot B)ᴴ).trace := by
  rw [trace, Fintype.sum_sum_type]; rfl

theorem chik_tendsto (B : Matrix (ι ⊕ κ) (Fin pc) 𝕜) (h : IsUnit ((bot B)ᴴ * bot B).det) :
    Tendsto (fun k : ℕ => chik ((k : 𝕜) + 1) B) atTop (𝓝 (pc + chi B)) := by
  set P := (top B)ᴴ * top B
  set N := (bot B)ᴴ * bot B with hN
  let F : 𝕜 → ℝ := fun z => RCLike.re (B * (z • P + N)⁻¹ * Bᴴ).trace
  have hF0 : F 0 = pc + chi B := by
    simp only [F, zero_smul, zero_add]
    rw [trace_split, map_add, add_comm]
    congr 1
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← hN, mul_nonsing_inv _ h, trace_one]
    simp
  have hc : ContinuousAt F 0 := by
    have hM : Continuous fun z : 𝕜 => z • P + N := by fun_prop
    have hinv : ContinuousAt (fun z : 𝕜 => (z • P + N)⁻¹) 0 := by
      simp only [inv_def, Ring.inverse_eq_inv]
      refine ContinuousAt.smul (ContinuousAt.inv₀ hM.matrix_det.continuousAt ?_)
        hM.matrix_adjugate.continuousAt
      simpa using h.ne_zero
    have hG : Continuous fun X : Matrix (Fin pc) (Fin pc) 𝕜 => RCLike.re (B * X * Bᴴ).trace :=
      RCLike.continuous_re.comp (((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).matrix_trace)
    exact hG.continuousAt.comp hinv
  have hz : Tendsto (fun k : ℕ => star (((k : 𝕜) + 1)⁻¹) * ((k : 𝕜) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : 𝕜) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜)
    simpa using (h1.star).mul h1
  have := (hc.tendsto.comp hz)
  rw [hF0] at this
  refine this.congr fun k => ?_
  simp only [F, chik, Function.comp, gram_split]
  rfl

end
end SKETCH
