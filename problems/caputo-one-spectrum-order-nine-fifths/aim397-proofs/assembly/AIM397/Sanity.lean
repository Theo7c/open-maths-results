import AIM397.Interface

/-!
# AIM 397: checks on the definitions of the interface

NOT CERTIFIED.  Checks that the measures and the density formula (5.3) are what the paper means in
the smallest case: `E_1(p) = Lp` (the first clause of `Sec5`), for every `p`.
-/

open MeasureTheory Set

namespace AIM397.Assembly

open NonrealZero (alpha c d b N_B)

/-- For one index the simplex measure is a point mass `1`. -/
lemma simplex_singleton {N : ℕ} (i : Fin N) :
    simplex {i} = Measure.dirac (Pi.single i (1 : ℝ)) := by
  have hpi : (Measure.pi fun _ : Fin N => (Measure.dirac (0 : ℝ))) = Measure.dirac 0 := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [Measure.dirac_apply' _ (hs _)]
    by_cases h : ∀ i, (0 : ℝ) ∈ s i
    · have h' : (0 : Fin N → ℝ) ∈ univ.pi s := fun i _ => h i
      simp [h, h']
    · have h' : (0 : Fin N → ℝ) ∉ univ.pi s := fun H => h fun i => H i trivial
      rw [indicator_of_notMem h']
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  rw [simplex, dif_pos (Finset.singleton_nonempty i)]
  simp only [Finset.min'_singleton, Finset.erase_singleton, Finset.notMem_empty, if_false,
    Finset.sum_empty, sub_zero, zero_le_one, and_true, hpi]
  have hmem : (0 : Fin N → ℝ) ∈ {x : Fin N → ℝ | ∀ i, 0 ≤ x i} := fun _ => le_rfl
  have hms : MeasurableSet {x : Fin N → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have hr : (Measure.dirac (0 : Fin N → ℝ)).restrict {x : Fin N → ℝ | ∀ i, 0 ≤ x i} =
      Measure.dirac 0 := Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff hms).2 hmem)
  rw [hr, Measure.map_dirac' (by fun_prop)]
  rfl

lemma measurable_a : Measurable a := by unfold a d; fun_prop

lemma measurable_b : Measurable b := by unfold b d; fun_prop

lemma measurable_cutKer {n : ℕ} (i : Fin (n + 1)) : Measurable (cutKer i) := by
  unfold cutKer; split_ifs
  exacts [measurable_b, measurable_a]

lemma cutKer_nonneg {n : ℕ} (i : Fin (n + 1)) {r : ℝ} (hr : 0 < r) : 0 ≤ cutKer i r := by
  have hd : 0 ≤ d r := by
    have hG : NonrealZero.G ≤ 2 := by
      unfold NonrealZero.G; linarith [Real.cos_le_one (Real.pi / 5)]
    have h0 : 0 < r ^ alpha := Real.rpow_pos_of_pos hr _
    have h2 : r ^ (2 * alpha) = (r ^ alpha) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hr.le]; norm_num
    unfold d; rw [h2]; nlinarith [sq_nonneg (r ^ alpha - 1)]
  unfold cutKer; split_ifs
  · exact div_nonneg (Real.rpow_nonneg hr.le _) hd
  · exact div_nonneg (Real.rpow_nonneg hr.le _) hd

lemma integral_cut (n : ℕ) (i : Fin (n + 1)) (g : ℝ → ℝ) :
    ∫ r, g r ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
        fun r => ENNReal.ofReal (cutKer i r / (1 + r))) =
      ∫ r in Ioi (0 : ℝ), g r * (cutKer i r / (1 + r)) := by
  have hm : Measurable fun r => ENNReal.ofReal (cutKer i r / (1 + r)) := by
    have := measurable_cutKer i
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (cutKer_nonneg i hr') (by linarith)), mul_comm]

lemma integral_pi_two (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν] (F : (Fin 2 → ℝ) → ℝ)
    (m : Fin 2 → Measure ℝ) (h0 : m 0 = μ) (h1 : m 1 = ν) :
    ∫ r, F r ∂(Measure.pi m) = ∫ z, F ![z.1, z.2] ∂(μ.prod ν) := by
  subst h0 h1
  have : ∀ i, SigmaFinite (m i) := by intro i; fin_cases i <;> assumption
  rw [← (measurePreserving_piFinTwo m).integral_comp' (fun z => F ![z.1, z.2])]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [MeasurableEquiv.piFinTwo_apply]
  congr 1; ext i; fin_cases i <;> rfl

lemma dens_one (p : ℝ → ℝ) (i j : Fin 2) (hij : ({i} : Finset (Fin 2))ᶜ = {j}) (v : ℝ) :
    Dens p 1 {i} v = c * ∫ r,
      p (tail (cutLen {i} (Pi.single i 1) (Pi.single j 1) r v) 0) ∂(cutMeasure {i}) := by
  have : SFinite (cutMeasure ({i} : Finset (Fin (1 + 1)))) := by
    have : ∀ k : Fin (1 + 1), SigmaFinite (if k ∈ ({i} : Finset (Fin (1 + 1))) then
        (volume.restrict (Ioi (0 : ℝ))).withDensity
          fun r => ENNReal.ofReal (cutKer k r / (1 + r))
        else Measure.dirac 0) := by
      intro k; split_ifs
      · exact SigmaFinite.withDensity_ofReal _
      · infer_instance
    unfold cutMeasure; infer_instance
  unfold Dens
  rw [hij, simplex_singleton, simplex_singleton, Measure.dirac_prod, Measure.dirac_prod,
    MeasurableEmbedding.integral_map (measurableEmbedding_prodMk_left _),
    MeasurableEmbedding.integral_map (measurableEmbedding_prodMk_left _)]
  simp

/-- `E_1(p) = Lp`, for every function `p` and every `v`. -/
theorem E_one (p : ℝ → ℝ) (v : ℝ) : E 1 p v = Lfun p v := by
  have hf : (Finset.univ.filter fun S : Finset (Fin (1 + 1)) => S.Nonempty ∧ S ≠ Finset.univ) =
      {{0}, {1}} := by decide
  have ha : alpha ≠ 0 := by unfold alpha; norm_num
  have hc : c ≠ 0 := by
    unfold c
    exact (div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos])) Real.pi_pos).ne'
  have h0 : Dens p 1 {0} v = c * TA (J p) v := by
    have := SigmaFinite.withDensity_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun r => cutKer (0 : Fin (1 + 1)) r / (1 + r))
    have hemb : MeasurableEmbedding fun x : ℝ => (x, (0 : ℝ)) :=
      MeasurableEmbedding.prodMk_right MeasurableEmbedding.id 0
    rw [dens_one p 0 1 (by decide), cutMeasure,
      integral_pi_two _ (Measure.dirac 0) _ _ (if_pos (by decide)) (if_neg (by decide)),
      Measure.prod_dirac, hemb.integral_map,
      integral_cut]
    unfold TA J
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have h2 : Finset.Ici (Fin.succ (0 : Fin 1)) = {(1 : Fin (1 + 1))} := by decide
    simp only [tail, h2, Finset.sum_singleton]
    simp [cutLen, Lam, cutKer, div_eq_mul_inv]
  have h1 : Dens p 1 {1} v = c * TB p v := by
    have := SigmaFinite.withDensity_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun r => cutKer (1 : Fin (1 + 1)) r / (1 + r))
    rw [dens_one p 1 0 (by decide), cutMeasure,
      integral_pi_two (Measure.dirac 0) _ _ _ (if_neg (by decide)) (if_pos (by decide)),
      Measure.dirac_prod, MeasurableEmbedding.integral_map (measurableEmbedding_prodMk_left _),
      integral_cut]
    unfold TB
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have h2 : Finset.Ici (Fin.succ (0 : Fin 1)) = {(1 : Fin (1 + 1))} := by decide
    simp only [tail, h2, Finset.sum_singleton]
    simp [cutLen, cutKer, Fin.last]
  have c0 : (({0} : Finset (Fin (1 + 1)))ᶜ).card = 1 := by decide
  have c1 : (({1} : Finset (Fin (1 + 1)))ᶜ).card = 1 := by decide
  rw [E, hf, Finset.sum_pair (by decide), h0, h1, c0, c1, Lfun]
  simp only [Finset.card_singleton, pow_one]
  field_simp
  ring

end AIM397.Assembly
