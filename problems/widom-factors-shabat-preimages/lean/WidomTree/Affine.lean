import WidomJulia.Defs

/-! Affine changes of variable: Widom factors do not go up. The lemmas are those of the sister proof
about Julia sets (`WidomJulia/Hyper.lean` there), copied unchanged. -/

open Set Filter Topology MeasureTheory Polynomial Bornology

namespace WidomTree
open WidomJulia

/-- `z ↦ α z + β`. -/
def aff (α β : ℂ) (z : ℂ) : ℂ := α * z + β

/-- `κ T((w - β)/α)`, as a polynomial in `w`. -/
noncomputable def pull (κ α β : ℂ) (T : ℂ[X]) : ℂ[X] :=
  taylor (-β) (C κ * T.comp (C α⁻¹ * X))

section
variable {α β : ℂ} (hα : α ≠ 0)
include hα

lemma pull_eval (κ : ℂ) (T : ℂ[X]) (z : ℂ) :
    (pull κ α β T).eval (aff α β z) = κ * T.eval z := by
  have e : α⁻¹ * (α * z + β + -β) = z := by field_simp; ring
  rw [pull, taylor_eval, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, aff, e]

lemma pull_natDegree {κ : ℂ} (hκ : κ ≠ 0) (T : ℂ[X]) : (pull κ α β T).natDegree = T.natDegree := by
  rw [pull, natDegree_taylor, natDegree_C_mul hκ, natDegree_comp,
    natDegree_C_mul_X _ (inv_ne_zero hα), mul_one]

lemma pull_leading {κ : ℂ} (hκ : κ ≠ 0) (T : ℂ[X]) :
    (pull κ α β T).coeff T.natDegree = κ * (T.leadingCoeff * α⁻¹ ^ T.natDegree) := by
  have h1 : (C κ * T.comp (C α⁻¹ * X)).natDegree = T.natDegree := by
    have := pull_natDegree (β := β) hα hκ T
    rwa [pull, natDegree_taylor] at this
  rw [pull, taylor_coeff, eval_eq_sum_range' (n := 1) (by
    have := natDegree_hasseDeriv_le (C κ * T.comp (C α⁻¹ * X)) T.natDegree
    omega)]
  rw [Finset.sum_range_one, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    pow_zero, mul_one, coeff_C_mul, comp_C_mul_X_coeff, leadingCoeff]

lemma aff_inj : Function.Injective (aff α β) := fun a b h => by
  simp only [aff, add_left_inj] at h
  exact mul_left_cancel₀ hα h

/-- The affine map as a homeomorphism. -/
lemma exists_homeo : ∃ h : ℂ ≃ₜ ℂ, ∀ z, h z = aff α β z :=
  ⟨(Homeomorph.mulLeft₀ α hα).trans (Homeomorph.addRight β), fun _ => rfl⟩

lemma cheb_aff_le (n : ℕ) (E : Set ℂ) :
    RUBIN55.chebNorm n (aff α β '' E) ≤ ‖α‖ₑ ^ n * RUBIN55.chebNorm n E := by
  have h0 : ‖α‖ₑ ^ n ≠ 0 := pow_ne_zero n (by simpa using hα)
  have ht : ‖α‖ₑ ^ n ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
  simp only [RUBIN55.chebNorm, ENNReal.mul_iInf_of_ne h0 ht]
  refine le_iInf fun T => le_iInf fun hT => le_iInf fun hTn => ?_
  have hκ : α ^ n ≠ 0 := pow_ne_zero n hα
  have hd := pull_natDegree (β := β) hα hκ T
  have hm : (pull (α ^ n) α β T).Monic := by
    rw [Monic, leadingCoeff, hd, pull_leading hα hκ, hT.leadingCoeff, hTn, one_mul, ← mul_pow,
      mul_inv_cancel₀ hα, one_pow]
  refine iInf_le_of_le _ (iInf_le_of_le hm (iInf_le_of_le (hd.trans hTn) ?_))
  refine iSup₂_le ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [pull_eval hα, enorm_mul, enorm_pow]
  exact mul_le_mul_right (le_iSup₂ (f := fun z (_ : z ∈ E) => ‖T.eval z‖ₑ) z hz) _

lemma cap_aff_ge {E : Set ℂ} (hE : IsBounded E) :
    ‖α‖ₑ * RUBIN55.cap E ≤ RUBIN55.cap (aff α β '' E) := by
  obtain ⟨h, hh⟩ := exists_homeo (β := β) hα
  have hh' : (h : ℂ → ℂ) = aff α β := funext hh
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  obtain ⟨B0, hB0⟩ := hE.exists_norm_le
  set B := max B0 1
  have hB : ∀ z ∈ E, ‖z‖ ≤ B := fun z hz => (hB0 z hz).trans (le_max_left _ _)
  have hB1 : 1 ≤ B := le_max_right _ _
  set B' := ‖α‖ * B + ‖β‖ + 1
  have hB' : ∀ z ∈ aff α β '' E, ‖z‖ ≤ B' := by
    rintro _ ⟨z, hz, rfl⟩
    calc ‖α * z + β‖ ≤ ‖α * z‖ + ‖β‖ := norm_add_le _ _
      _ ≤ ‖α‖ * B + ‖β‖ := by
        rw [norm_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (hB z hz) hαn.le) le_rfl
      _ ≤ B' := by simp only [B']; linarith
  have hB'1 : 1 ≤ B' := by
    have : 0 ≤ ‖α‖ * B + ‖β‖ := by positivity
    simp only [B']; linarith
  have ht : ‖α‖ₑ ≠ ⊤ := enorm_ne_top
  rw [RUBIN55.cap, ENNReal.mul_iSup]
  refine iSup_le fun μ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hP => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hnull => ?_
  have hμ : ∀ᵐ z ∂μ, z ∈ E := by rw [ae_iff]; exact hnull
  set ν := μ.map h
  have hνP : IsProbabilityMeasure ν := 
    Measure.isProbabilityMeasure_map_iff h.continuous.measurable.aemeasurable |>.2 hP
  have hνnull : ν (aff α β '' E)ᶜ = 0 := by
    rw [show ν = μ.map h.toMeasurableEquiv from rfl, MeasurableEquiv.map_apply]
    have : h.toMeasurableEquiv ⁻¹' (aff α β '' E)ᶜ = Eᶜ := by
      ext z
      change h z ∉ _ ↔ z ∉ E
      rw [hh, (aff_inj hα).mem_set_image]
    rw [this]; exact hnull
  have hν : ∀ᵐ z ∂ν, z ∈ aff α β '' E := by rw [ae_iff]; exact hνnull
  refine le_trans ?_ (le_iSup_of_le ν (le_iSup_of_le hνP (le_iSup_of_le hνnull le_rfl)))
  refine le_iInf fun M => ?_
  obtain ⟨M', hM'⟩ := exists_nat_ge (M + Real.log ‖α‖)
  refine (mul_le_mul_right (iInf_le _ M') _).trans ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hαn.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have i1 := RUBIN55.integrable_ker hB hB1 hμ M'
  have i2 := RUBIN55.integrable_ker hB' hB'1 hν M
  have e1 : ∫ z, ∫ w, Real.log (max ‖z - w‖ (Real.exp (-(M' : ℝ)))) ∂μ ∂μ
      = ∫ p, RUBIN55.ker M' p ∂(μ.prod μ) := (integral_prod _ i1).symm
  have hmap : ν.prod ν = (μ.prod μ).map (Prod.map h h) :=
    Measure.map_prod_map μ μ h.continuous.measurable h.continuous.measurable
  have hmeas : Measurable (Prod.map h h) :=
    h.continuous.measurable.prodMap h.continuous.measurable
  have i3 : Integrable (fun p => RUBIN55.ker M (Prod.map h h p)) (μ.prod μ) := by
    rw [hmap] at i2
    exact (integrable_map_measure (RUBIN55.continuous_ker M).aestronglyMeasurable
      hmeas.aemeasurable).1 i2
  have e2 : ∫ z, ∫ w, Real.log (max ‖z - w‖ (Real.exp (-(M : ℝ)))) ∂ν ∂ν
      = ∫ p, RUBIN55.ker M (Prod.map h h p) ∂(μ.prod μ) := by
    rw [← integral_map hmeas.aemeasurable (RUBIN55.continuous_ker M).aestronglyMeasurable, ← hmap]
    exact (integral_prod _ i2).symm
  rw [e1, e2, ← Real.exp_log hαn, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e3 : Real.log ‖α‖ + ∫ p, RUBIN55.ker M' p ∂(μ.prod μ)
      = ∫ p, (Real.log ‖α‖ + RUBIN55.ker M' p) ∂(μ.prod μ) := by
    rw [integral_add (integrable_const _) i1, integral_const, probReal_univ, one_smul]
  rw [e3]
  refine integral_mono ((integrable_const _).add i1) i3 fun p => ?_
  change Real.log ‖α‖ + RUBIN55.ker M' p ≤ RUBIN55.ker M (h p.1, h p.2)
  have hsub : ‖h p.1 - h p.2‖ = ‖α‖ * ‖p.1 - p.2‖ := by
    rw [hh, hh, ← norm_mul]; congr 1; simp only [aff]; ring
  have hpos : 0 < max ‖p.1 - p.2‖ (Real.exp (-(M' : ℝ))) :=
    lt_max_of_lt_right (Real.exp_pos _)
  simp only [RUBIN55.ker]
  rw [← Real.log_mul hαn.ne' hpos.ne', hsub, mul_max_of_nonneg _ _ hαn.le]
  refine Real.log_le_log (lt_max_of_lt_right (by positivity)) (max_le_max le_rfl ?_)
  calc ‖α‖ * Real.exp (-(M' : ℝ)) = Real.exp (Real.log ‖α‖ + -(M' : ℝ)) := by
        rw [Real.exp_add, Real.exp_log hαn]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- Widom factors do not go up under an affine change of variable. (They do not change.) -/
lemma widom_aff_le {E : Set ℂ} (hE : IsBounded E) (n : ℕ) :
    widom n (aff α β '' E) ≤ widom n E := by
  obtain ⟨h, hh⟩ := exists_homeo (β := β) hα
  have hE' : IsBounded (aff α β '' E) := by
    have h1 := (hE.isCompact_closure.image h.continuous).isBounded
    refine h1.subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, subset_closure hz, hh z⟩
  have h0 : ‖α‖ₑ ^ n ≠ 0 := pow_ne_zero n (by simpa using hα)
  have ht : ‖α‖ₑ ^ n ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
  rw [widom, widom, ← cap_eq_logCap hE, ← cap_eq_logCap hE']
  calc _ ≤ ‖α‖ₑ ^ n * RUBIN55.chebNorm n E / (‖α‖ₑ * RUBIN55.cap E) ^ n :=
        ENNReal.div_le_div (cheb_aff_le hα n E) (pow_le_pow_left' (cap_aff_ge hα hE) n)
    _ = _ := by rw [mul_pow, ENNReal.mul_div_mul_left _ _ h0 ht]

end

end WidomTree
