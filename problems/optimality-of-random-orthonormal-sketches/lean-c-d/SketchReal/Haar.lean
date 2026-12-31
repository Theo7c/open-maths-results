import SketchReal.GaussM

/-! Copied from `SKETCH/Haar` (Theo7c/open-maths-results, Apache 2.0). Haar measure on the unitary group, compared with Gaussian matrices. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]

instance : CompactSpace (unitaryGroup ι 𝕜) := by
  refine isCompact_iff_compactSpace.1 (?_ : IsCompact (unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)))
  have hK : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι =>
      Metric.closedBall (0 : 𝕜) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (X := Matrix ι ι 𝕜) hK isClosed_unitary fun U hU => ?_
  intro i _ j _
  rw [mem_closedBall_zero_iff]
  exact entry_norm_bound_of_unitary hU i j

/-- Haar probability measure on the unitary group. -/
noncomputable def haarU (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Measure (unitaryGroup ι 𝕜) := Measure.haarMeasure ⊤

instance : (haarU 𝕜 ι).IsMulLeftInvariant := by unfold haarU; infer_instance

instance : IsProbabilityMeasure (haarU 𝕜 ι) :=
  ⟨by have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
        (unitaryGroup ι 𝕜))); simpa [haarU] using this⟩

/-- Haar averages of functions invariant under right multiplication are Gaussian averages. -/
theorem haar_gauss {p : ℕ} (hp : p ≤ Fintype.card ι) (C : Matrix ι (Fin p) 𝕜) (hC : Cᴴ * C = 1)
    (φ : Matrix ι (Fin p) 𝕜 → ℝ≥0∞) (hφ : Measurable φ)
    (hinv : ∀ (B : Matrix ι (Fin p) 𝕜) (T : Matrix (Fin p) (Fin p) 𝕜), IsUnit T.det → φ (B * T) = φ B) :
    ∫⁻ U, φ ((U⁻¹).1 * C) ∂(haarU 𝕜 ι) = ∫⁻ h, φ (col h) ∂(gam 𝕜 ι p) := by
  have h1 : ∀ U : unitaryGroup ι 𝕜, ∫⁻ h, φ ((U⁻¹).1 * col h) ∂(gam 𝕜 ι p) =
      ∫⁻ h, φ (col h) ∂(gam 𝕜 ι p) := by
    intro U
    simp_rw [← col_app]
    exact (gam_unitary (𝕜 := 𝕜) (p := p) (U⁻¹).1 (mem_unitaryGroup_iff.1 (U⁻¹).2)).lintegral_comp
      (f := fun h => φ (col h)) (hφ.comp col_meas)
  have hm : Measurable fun x : unitaryGroup ι 𝕜 × (Fin p → EuclideanSpace 𝕜 ι) =>
      φ ((x.1⁻¹).1 * col x.2) :=
    hφ.comp (meas_mul (meas_unitary_inv.comp measurable_fst) (col_meas.comp measurable_snd))
  have h2 : ∀ᵐ h ∂(gam 𝕜 ι p), ∫⁻ U, φ ((U⁻¹).1 * col h) ∂(haarU 𝕜 ι) =
      ∫⁻ U, φ ((U⁻¹).1 * C) ∂(haarU 𝕜 ι) := by
    filter_upwards [ae_indep (𝕜 := 𝕜) hp] with h hh
    obtain ⟨T, hT, hHT⟩ := exists_orth (col h) hh
    obtain ⟨V, hV⟩ := frame_trans C (col h * T) hC hHT
    rw [← lintegral_mul_left_eq_self (fun U : unitaryGroup ι 𝕜 => φ ((U⁻¹).1 * C)) V⁻¹]
    refine lintegral_congr fun U => ?_
    have e : ((V⁻¹ * U)⁻¹).1 * C = (U⁻¹).1 * col h * T := by
      rw [_root_.mul_inv_rev, inv_inv, Matrix.mul_assoc, ← hV, ← Matrix.mul_assoc]; rfl
    rw [e, hinv _ _ hT]
  calc _ = ∫⁻ _h : Fin p → EuclideanSpace 𝕜 ι, ∫⁻ U, φ ((U⁻¹).1 * C) ∂(haarU 𝕜 ι) ∂(gam 𝕜 ι p) := by
        simp
    _ = ∫⁻ h, ∫⁻ U, φ ((U⁻¹).1 * col h) ∂(haarU 𝕜 ι) ∂(gam 𝕜 ι p) :=
        (lintegral_congr_ae h2).symm
    _ = ∫⁻ U, ∫⁻ h, φ ((U⁻¹).1 * col h) ∂(gam 𝕜 ι p) ∂(haarU 𝕜 ι) :=
        (lintegral_lintegral_swap hm.aemeasurable).symm
    _ = _ := by simp_rw [h1]; simp

end SketchReal
