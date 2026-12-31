import ROBIN.Main
import ROBIN.Affine
open MeasureTheory Set Metric Filter
open scoped Real ENNReal ContDiff Topology Pointwise

/-! `F(Ω;α)` does not change under translation and scaling, so statements about the unit disc hold
for every disc, and domains of any given area can be compared. -/
namespace RobinDisc
variable {Ω : Set ℂ}

lemma map_aff_H (t : ℝ) (ht : 0 < t) (b : ℂ) :
    (μH[1] : Measure ℂ).map (aff t ht.ne' b) = ENNReal.ofReal t⁻¹ • μH[1] := by
  ext s hs
  rw [Measure.map_apply (aff t ht.ne' b).continuous.measurable hs, Measure.smul_apply]
  have e : aff t ht.ne' b ⁻¹' s = t⁻¹ • ((IsometryEquiv.addRight b) ⁻¹' s) := by
    rw [← preimage_smul₀ ht.ne']; rfl
  rw [e, Measure.hausdorffMeasure_smul₀ zero_le_one (inv_ne_zero ht.ne'),
    IsometryEquiv.hausdorffMeasure_preimage, NNReal.rpow_one, ENNReal.smul_def, smul_eq_mul,
    smul_eq_mul, ← enorm_eq_nnnorm, Real.enorm_eq_ofReal (by positivity)]

lemma dom_aff (hΩ : Dom Ω) (t : ℝ) (ht : t ≠ 0) (b : ℂ) : Dom (aff t ht b '' Ω) := by
  refine ⟨(aff t ht b).isOpenMap _ hΩ.isOpen, ?_, ?_, hΩ.nonempty.image _⟩
  · have : aff t ht b '' Ω = (fun z => z + b) '' (t • Ω) := by
      rw [← image_smul, image_image]; rfl
    rw [this]
    exact (hΩ.convex.smul t).translate_preimage_left (-b) |> fun h => by
      convert h using 1
      ext z; simp [sub_eq_add_neg]
  · have hb := (hΩ.bounded.isCompact_closure.image (aff t ht b).continuous).isBounded
    exact hb.subset (image_mono subset_closure)

section
variable (t : ℝ) (ht : 0 < t) (b : ℂ) (Ω)

lemma int_aff (f : ℂ → ℝ) :
    ∫ z in aff t ht.ne' b '' Ω, f z = t ^ 2 * ∫ z in Ω, f (t • z + b) := by
  have h := (aff t ht.ne' b).measurableEmbedding.setIntegral_map (μ := volume) f
    (aff t ht.ne' b '' Ω)
  rw [map_aff, Measure.restrict_smul, integral_smul_measure,
    preimage_image_eq _ (aff t ht.ne' b).injective, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h
  simp only [aff_apply] at h
  rw [← h]; field_simp

lemma int_aff_H (f : ℂ → ℝ) :
    ∫ z in frontier (aff t ht.ne' b '' Ω), f z ∂μH[1] =
      t * ∫ z in frontier Ω, f (t • z + b) ∂μH[1] := by
  have h := (aff t ht.ne' b).measurableEmbedding.setIntegral_map (μ := μH[1]) f
    (aff t ht.ne' b '' frontier Ω)
  rw [map_aff_H t ht b, Measure.restrict_smul, integral_smul_measure,
    preimage_image_eq _ (aff t ht.ne' b).injective, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h
  simp only [aff_apply] at h
  rw [← Homeomorph.image_frontier, ← h]; field_simp

lemma area_aff : area (aff t ht.ne' b '' Ω) = t ^ 2 * area Ω := by
  have := int_aff Ω t ht b fun _ => 1
  simpa [area, Measure.real] using this

lemma perimeter_aff : perimeter (aff t ht.ne' b '' Ω) = t * perimeter Ω := by
  have := int_aff_H Ω t ht b fun _ => 1
  simpa [perimeter, Measure.real] using this

lemma FE_aff_le (α : ℝ) : FE Ω α ≤ FE (aff t ht.ne' b '' Ω) α := by
  refine le_iInf fun u => ?_
  obtain ⟨u, hu, hpos⟩ := u
  have cu : ContDiff ℝ 1 fun z : ℂ => u (t • z + b) := hu.comp (by fun_prop)
  have i1 := int_aff Ω t ht b fun z => u z ^ 2
  have i2 := int_aff Ω t ht b fun z => ‖fderiv ℝ u z‖ ^ 2
  have i3 := int_aff_H Ω t ht b fun z => u z ^ 2
  have pos' : 0 < ∫ z in Ω, u (t • z + b) ^ 2 := by
    rw [i1] at hpos; exact pos_of_mul_pos_right hpos (by positivity)
  have fd : ∀ z, ‖fderiv ℝ (fun z : ℂ => u (t • z + b)) z‖ ^ 2 =
      t ^ 2 * ‖fderiv ℝ u (t • z + b)‖ ^ 2 := by
    intro z
    have h1 : HasFDerivAt (fun z : ℂ => t • z + b) (t • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).const_smul t).add_const b
    have h2 : fderiv ℝ (fun z : ℂ => u (t • z + b)) z = _ :=
      ((hu.differentiable one_ne_zero (t • z + b)).hasFDerivAt.comp z h1).fderiv
    rw [h2, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  refine (iInf_le _ ⟨_, cu, pos'⟩).trans (le_of_eq ?_)
  congr 1
  simp only [quot, energy]
  simp_rw [fd]
  rw [area_aff Ω t ht b, perimeter_aff Ω t ht b, i1, i2, i3, integral_const_mul]
  have hk : ∀ L B : ℝ, α / (t * L) * (t * B) = α / L * B := fun L B => by
    rw [div_mul_eq_mul_div, mul_left_comm, mul_div_mul_left _ _ ht.ne', div_mul_eq_mul_div]
  rw [hk]
  field_simp

/-- `F` is unchanged by scaling and translation. -/
theorem FE_aff (α : ℝ) : FE (aff t ht.ne' b '' Ω) α = FE Ω α := by
  refine le_antisymm ?_ (FE_aff_le Ω t ht b α)
  have h := FE_aff_le (aff t ht.ne' b '' Ω) t⁻¹ (inv_pos.2 ht) (-(t⁻¹ • b)) α
  have e : aff t⁻¹ (inv_pos.2 ht).ne' (-(t⁻¹ • b)) '' (aff t ht.ne' b '' Ω) = Ω := by
    have h2 : (fun z => aff t⁻¹ (inv_pos.2 ht).ne' (-(t⁻¹ • b)) (aff t ht.ne' b z)) = id := by
      funext z
      simp only [aff_apply, id, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      abel
    rw [image_image, h2, image_id]
  rwa [e] at h

end

lemma ball_aff (c : ℂ) {R : ℝ} (hR : 0 < R) : ball c R = aff R hR.ne' c '' ball 0 1 := by
  have : aff R hR.ne' c '' ball 0 1 = (fun z => z + c) '' (R • ball (0:ℂ) 1) := by
    rw [← image_smul, image_image]; rfl
  rw [this, _root_.smul_ball hR.ne']
  simp [Real.norm_eq_abs, abs_of_pos hR]

end RobinDisc
