/-
The law of `n` independent Gaussian columns is unchanged by an orthogonal change of columns.
-/
import Mathlib
import GaussianTools

set_option autoImplicit false

namespace B301

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {n d : ℕ}

/-- Rows and columns of a Gaussian matrix may be exchanged. -/
lemma swap_law (n d : ℕ) :
    MeasurePreserving (fun (x : Fin n → Fin d → ℝ) a i => x i a)
      (Measure.pi fun _ => gv d) (Measure.pi fun _ => gv n) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 := Measure.infinitePi_map_curry (ι := Fin n) (κ := Fin d) fun _ _ => gaussianReal 0 1
  have h2 := Measure.infinitePi_map_curry (ι := Fin d) (κ := Fin n) fun _ _ => gaussianReal 0 1
  simp only [Measure.infinitePi_eq_pi] at h1 h2
  have h3 := (measurePreserving_arrowCongr' (fun _ : Fin n × Fin d => gaussianReal 0 1)
    (fun _ : Fin d × Fin n => gaussianReal 0 1) (Equiv.prodComm _ _) (MeasurableEquiv.refl ℝ)
    fun _ => MeasurePreserving.id _).map_eq
  rw [← h1, ← h2, ← h3, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma gv_isometry (R : Eu n ≃ₗᵢ[ℝ] Eu n) :
    MeasurePreserving (fun x : Fin n → ℝ => (R (WithLp.toLp 2 x)).ofLp) (gv n) (gv n) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 : (gv n).map (WithLp.toLp 2) = stdGaussian (Eu n) := map_pi_eq_stdGaussian
  have h2 : (stdGaussian (Eu n)).map R = stdGaussian (Eu n) := stdGaussian_map R
  have h3 : (stdGaussian (Eu n)).map WithLp.ofLp = gv n := by
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  calc _ = (((gv n).map (WithLp.toLp 2)).map R).map WithLp.ofLp := by
        rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = gv n := by rw [h1, h2, h3]

/-- New columns `x'_i = ∑_j (R e_i)_j x_j`. -/
noncomputable def rotCols (R : Eu n ≃ₗᵢ[ℝ] Eu n) (x : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun i => ∑ j, R (EuclideanSpace.single i 1) j • x j

theorem rot_law (R : Eu n ≃ₗᵢ[ℝ] Eu n) :
    MeasurePreserving (rotCols (d := d) R) (Measure.pi fun _ => gv d) (Measure.pi fun _ => gv d) := by
  have h := ((swap_law d n).comp (measurePreserving_pi (fun _ : Fin d => gv n)
    (fun _ : Fin d => gv n) fun _ => gv_isometry R.symm)).comp (swap_law n d)
  convert h using 1
  funext x i a
  simp only [rotCols, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have e : (R.symm (WithLp.toLp 2 fun j => x j a)) i
      = ⟪EuclideanSpace.single i (1 : ℝ), R.symm (WithLp.toLp 2 fun j => x j a)⟫ := by
    simp [EuclideanSpace.inner_single_left]
  change _ = (R.symm (WithLp.toLp 2 fun j => x j a)) i
  rw [e, ← R.inner_map_map, R.apply_symm_apply]
  simp [PiLp.inner_apply, mul_comm]

lemma rotCols_comb (R : Eu n ≃ₗᵢ[ℝ] Eu n) (x : Fin n → Fin d → ℝ) (u : Eu n) :
    ∑ i, u i • rotCols R x i = ∑ j, R u j • x j := by
  have e : ∀ j, R u j = ∑ i, u i * R (EuclideanSpace.single i 1) j := by
    intro j
    have : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum]
  simp only [rotCols, Finset.smul_sum, smul_smul, e, Finset.sum_smul]
  exact Finset.sum_comm

end B301

#print axioms B301.rot_law
