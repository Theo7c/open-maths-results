import WidomJulia.CapD

/-! Affine changes of variable, and the theorem for every hyperbolic polynomial. -/

open Set Filter Topology MeasureTheory Polynomial Bornology

namespace WidomJulia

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

/-- Every polynomial of degree at least two is affinely conjugate to a monic centred one. -/
lemma exists_normal {P : ℂ[X]} (hd : 2 ≤ P.natDegree) : ∃ (α β : ℂ) (Q : ℂ[X]), α ≠ 0 ∧ Q.Monic ∧
    Q.natDegree = P.natDegree ∧ Q.coeff (Q.natDegree - 1) = 0 ∧
    ∀ z, Q.eval (aff α β z) = aff α β (P.eval z) := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hd
  have ha : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff
    (by omega : 0 < P.natDegree - 1)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hα
    exact ha hα.symm
  obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m + 2 := ⟨P.natDegree - 2, by omega⟩
  rw [hm, show m + 2 - 1 = m + 1 by omega] at hα
  set β : ℂ := P.coeff (m + 1) * α⁻¹ ^ (m + 1) * α / (m + 2) with hβ
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hlead : P.coeff (m + 2) = α ^ (m + 1) := by rw [hα, leadingCoeff, hm]
  have hQd : (pull α α β P + C β).natDegree = P.natDegree := by
    rw [natDegree_add_C, pull_natDegree hα0 hα0]
  refine ⟨α, β, pull α α β P + C β, hα0, ?_, hQd, ?_, fun z => ?_⟩
  · rw [Monic, leadingCoeff, hQd, coeff_add, pull_leading hα0 hα0, ← hα,
      coeff_C_of_ne_zero (by omega), add_zero, hm, inv_pow, pow_succ α (m + 1)]
    field_simp
  · rw [hQd, hm, show m + 2 - 1 = m + 1 by omega, coeff_add, coeff_C_of_ne_zero (by omega), add_zero,
      pull, taylor_coeff, eval_eq_sum_range' (n := 2) (by
        have h1 := natDegree_hasseDeriv_le (C α * P.comp (C α⁻¹ * X)) (m + 1)
        have h2 := pull_natDegree (β := β) hα0 hα0 P
        rw [pull, natDegree_taylor] at h2
        omega)]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff,
      coeff_C_mul, coeff_C_mul, comp_C_mul_X_coeff, comp_C_mul_X_coeff, zero_add,
      show 1 + (m + 1) = m + 2 by omega, hlead, Nat.choose_self, Nat.choose_succ_self_right, hβ]
    push_cast
    rw [inv_pow, inv_pow, pow_succ α (m + 1)]
    field_simp
    ring
  · rw [eval_add, eval_C, pull_eval hα0, aff]

section conj
variable {α β : ℂ} {P Q : ℂ[X]} (hα : α ≠ 0) (hQ : ∀ z, Q.eval (aff α β z) = aff α β (P.eval z))
include hQ

lemma conj_iter (n : ℕ) (z : ℂ) :
    (fun x => Q.eval x)^[n] (aff α β z) = aff α β ((fun x => P.eval x)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', hQ]

include hα

lemma conj_filled : filled Q = aff α β '' filled P := by
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  have key : ∀ z, aff α β z ∈ filled Q ↔ z ∈ filled P := fun z => by
    rw [mem_filled_iff, mem_filled_iff]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨(C + ‖β‖) / ‖α‖, fun n => ?_⟩
      have h1 := hC n
      rw [conj_iter hQ] at h1
      set y := (fun x => P.eval x)^[n] z
      rw [le_div_iff₀ hαn, mul_comm, ← norm_mul]
      calc ‖α * y‖ = ‖aff α β y - β‖ := by simp only [aff]; congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
    · rintro ⟨C, hC⟩
      refine ⟨‖α‖ * C + ‖β‖, fun n => ?_⟩
      rw [conj_iter hQ, aff]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC n) hαn.le
  ext w
  obtain ⟨h, hh⟩ := exists_homeo (β := β) hα
  obtain ⟨z, rfl⟩ := h.surjective w
  rw [hh, key, (aff_inj hα).mem_set_image]

lemma conj_julia : julia Q = aff α β '' julia P := by
  obtain ⟨h, hh⟩ := exists_homeo (β := β) hα
  rw [julia, julia, conj_filled hα hQ, ← show (h : ℂ → ℂ) = aff α β from funext hh, h.image_frontier]

lemma conj_postcrit : postcrit Q ⊆ aff α β '' postcrit P := by
  obtain ⟨h, hh⟩ := exists_homeo (β := β) hα
  rintro _ ⟨k, n, hk, rfl⟩
  obtain ⟨z, rfl⟩ := h.surjective k
  rw [hh] at hk ⊢
  refine ⟨_, ⟨z, n, ?_, rfl⟩, (conj_iter hQ (n + 1) z).symm⟩
  have ha : HasDerivAt (aff α β) α z := by
    have := ((hasDerivAt_id z).const_mul α).add_const β
    rw [mul_one] at this
    exact this
  have h1 : HasDerivAt (fun z => Q.eval (aff α β z)) (Q.derivative.eval (aff α β z) * α) z :=
    (Q.hasDerivAt (aff α β z)).comp z ha
  have h2 : HasDerivAt (fun z => aff α β (P.eval z)) (α * P.derivative.eval z) z := by
    simpa only [aff] using ((P.hasDerivAt z).const_mul α).add_const β
  have h3 : (fun z => Q.eval (aff α β z)) = fun z => aff α β (P.eval z) := funext hQ
  rw [h3] at h1
  have h4 := h1.unique h2
  rw [hk, zero_mul] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left hα

end conj

/-- **Hyperbolic polynomials.** Let `P` have degree at least two and be hyperbolic: the closure of
the orbits of its critical values does not meet the Julia set. If the Julia set is connected and
not a circle, its Widom factors stay above one by a fixed amount. -/
theorem hyperbolic {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hyp : Disjoint (closure (postcrit P)) (julia P)) (hJ : IsConnected (julia P))
    (hne : ∀ (a : ℂ) (r : ℝ), julia P ≠ Metric.sphere a r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (1 + ε) ≤ widom n (julia P) := by
  obtain ⟨α, β, Q, hα, hQm, hQd, hQc, hQ⟩ := exists_normal hd
  obtain ⟨h, hh⟩ := exists_homeo (β := β) hα
  have hh' : (h : ℂ → ℂ) = aff α β := funext hh
  have hJQ := conj_julia hα hQ
  have hJ' : IsConnected (julia Q) := by
    rw [hJQ, ← hh']; exact hJ.image _ h.continuous.continuousOn
  have hyp' : Disjoint (closure (postcrit Q)) (julia Q) := by
    have h1 : closure (postcrit Q) ⊆ aff α β '' closure (postcrit P) := by
      rw [← hh', h.image_closure, hh']; exact closure_mono (conj_postcrit hα hQ)
    rw [hJQ]
    exact ((disjoint_image_iff (aff_inj hα)).2 hyp).mono_left h1
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hne' : julia Q ≠ Metric.sphere 0 1 := by
    intro hs
    refine hne (-β / α) ‖α‖⁻¹ ?_
    ext z
    rw [← (aff_inj (β := β) hα).mem_set_image (s := julia P), ← hJQ, hs, mem_sphere_zero_iff_norm,
      mem_sphere_iff_norm]
    have e : z - -β / α = aff α β z / α := by simp only [aff]; field_simp; ring
    rw [e, norm_div, div_eq_iff hαn.ne', inv_mul_cancel₀ hαn.ne']
  obtain ⟨ε, hε, hw⟩ := hyperbolic_centred hQm (by omega) hQc hJ' hyp' hne'
  refine ⟨ε, hε, fun n hn => (hw n hn).trans ?_⟩
  rw [hJQ]
  refine widom_aff_le hα ?_ n
  have hb : IsBounded (julia Q) := by
    obtain ⟨R, g⟩ := exists_growth hQm (by omega) hQc
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz => ?_
    exact (closure_minimal (fun y hy => by simpa using (g.lt_of_mem (by omega) hy).le)
      Metric.isClosed_closedBall) hz.1
  have h1 := (hb.isCompact_closure.image h.symm.continuous).isBounded
  refine h1.subset fun z hz => ⟨h z, subset_closure ?_, h.symm_apply_apply z⟩
  rw [hJQ, hh]; exact ⟨z, hz, rfl⟩

/-- The same as a statement about the infimum: `inf_{n ≥ 1} W_n > 1`. -/
theorem hyperbolic_inf {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hyp : Disjoint (closure (postcrit P)) (julia P)) (hJ : IsConnected (julia P))
    (hne : ∀ (a : ℂ) (r : ℝ), julia P ≠ Metric.sphere a r) :
    1 < ⨅ (n : ℕ) (_ : 1 ≤ n), widom n (julia P) := by
  obtain ⟨ε, hε, h⟩ := hyperbolic hd hyp hJ hne
  refine lt_of_lt_of_le ?_ (le_iInf₂ h)
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

end WidomJulia

#print axioms WidomJulia.hyperbolic
#print axioms WidomJulia.hyperbolic_inf
