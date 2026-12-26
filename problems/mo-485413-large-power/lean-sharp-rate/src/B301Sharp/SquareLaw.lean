/- Bridge A5: the squares of independent standard Gaussians, as product densities.
The sum of `m+1` squares has the Gamma((m+1)/2, 1/2) law; one square is the case `m = 0`. -/
import Mathlib

open MeasureTheory ProbabilityTheory Set Module
open scoped ENNReal BigOperators

namespace B301Sharp

/-- A product of one-variable functions integrates to the product of the integrals. -/
theorem lintegral_pi_prod : ∀ {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {f : Fin n → ℝ → ℝ≥0∞}, (∀ i, Measurable (f i)) →
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ t, f i t ∂μ i
  | 0, μ, _, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one, Measure.pi_univ]
  | n + 1, μ, _, f, hf => by
    have h1 := (measurePreserving_piFinSuccAbove μ 0).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)
      (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ i, f (Fin.succAbove 0 i) (p.2 i))
    have h2 := lintegral_pi_prod (fun i => μ (Fin.succAbove 0 i))
      (f := fun i => f (Fin.succAbove 0 i)) fun i => hf _
    have hm : Measurable fun x : Fin n → ℝ => ∏ i, f (Fin.succAbove 0 i) (x i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
    have h3 := lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun i => μ (Fin.succAbove 0 i))
      (hf 0).aemeasurable hm.aemeasurable
    rw [Fin.prod_univ_succAbove _ 0, ← h2, ← h3, ← h1]
    refine lintegral_congr fun x => ?_
    rw [Fin.prod_univ_succAbove _ 0]
    rfl

/-- A product of densities is the density of the product. -/
theorem pi_withDensity {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_pi_prod _ hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- `n` independent standard Gaussians. -/
noncomputable def gaussN (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (gaussN n) := by
  unfold gaussN
  infer_instance

/-- The density of `gaussN` depends only on the sum of squares. -/
lemma gaussN_eq (n : ℕ) : gaussN n = volume.withDensity fun x : Fin n → ℝ =>
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(∑ i, x i ^ 2) / 2)) := by
  have h1 : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  haveI : SigmaFinite (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← h1]
    infer_instance
  unfold gaussN
  rw [h1, pi_withDensity (fun _ => volume) (fun _ => measurable_gaussianPDF 0 1), ← volume_pi]
  congr 1
  funext x
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The radial integrand. -/
noncomputable def radG (m : ℕ) (s : Set ℝ) (r : ℝ) : ℝ :=
  s.indicator (fun _ => (√(2 * Real.pi))⁻¹ ^ (m + 1) * Real.exp (-(r ^ 2) / 2)) (r ^ 2)

lemma radG_nonneg (m : ℕ) (s : Set ℝ) (r : ℝ) : 0 ≤ radG m s r :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

lemma measurable_radG (m : ℕ) {s : Set ℝ} (hs : MeasurableSet s) : Measurable (radG m s) := by
  have h1 : radG m s = ((fun r : ℝ => r ^ 2) ⁻¹' s).indicator
      fun r => (√(2 * Real.pi))⁻¹ ^ (m + 1) * Real.exp (-(r ^ 2) / 2) := by
    funext r
    rfl
  rw [h1]
  exact Measurable.indicator (by fun_prop) ((measurable_id.pow_const 2) hs)

/-- The sum of squares, as a radial integral. -/
lemma map_sumSq_apply (m : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussN (m + 1)).map (fun g => ∑ i, g i ^ 2) s =
      ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)), ENNReal.ofReal (radG m s ‖x‖) := by
  have hT : Measurable fun g : Fin (m + 1) → ℝ => ∑ i, g i ^ 2 := by fun_prop
  rw [Measure.map_apply hT hs, gaussN_eq, withDensity_apply _ (hT hs),
    ← lintegral_indicator (hT hs),
    ← (PiLp.volume_preserving_ofLp (Fin (m + 1))).lintegral_comp
      (Measurable.indicator (by fun_prop) (hT hs))]
  refine lintegral_congr fun x => ?_
  have h1 : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  by_cases h : ‖x‖ ^ 2 ∈ s
  · have h2 : (WithLp.ofLp x) ∈ (fun g : Fin (m + 1) → ℝ => ∑ i, g i ^ 2) ⁻¹' s := by
      change ∑ i, x i ^ 2 ∈ s
      rwa [h1]
    rw [Set.indicator_of_mem h2, radG, Set.indicator_of_mem h]
    change ENNReal.ofReal (_ * Real.exp (-(∑ i, x i ^ 2) / 2)) = _
    rw [h1]
  · have h2 : (WithLp.ofLp x) ∉ (fun g : Fin (m + 1) → ℝ => ∑ i, g i ^ 2) ⁻¹' s := by
      change ¬ ∑ i, x i ^ 2 ∈ s
      rwa [h1]
    rw [Set.indicator_of_notMem h2, radG, Set.indicator_of_notMem h, ENNReal.ofReal_zero]

/-- The same integral in one variable; the constant does not depend on `s`. -/
lemma radial_lintegral (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : Set ℝ, MeasurableSet s →
    ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)), ENNReal.ofReal (radG m s ‖x‖) =
      ENNReal.ofReal K * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * radG m s r) := by
  refine ⟨((m + 1 : ℕ) : ℝ) *
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (Metric.ball 0 1),
    by positivity, fun s hs => ?_⟩
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => radG m s ‖x‖) := by
    refine ⟨((measurable_radG m hs).comp measurable_norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => radG_nonneg m s _),
      ← map_sumSq_apply m hs]
    haveI : IsProbabilityMeasure ((gaussN (m + 1)).map fun g => ∑ i, g i ^ 2) :=
      Measure.isProbabilityMeasure_map
        (show Measurable fun g : Fin (m + 1) → ℝ => ∑ i, g i ^ 2 by fun_prop).aemeasurable
    exact measure_lt_top _ _
  have h1 := (integrable_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (f := radG m s)).1 hint
  have h2 := integral_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (radG m s)
  rw [hd, Nat.add_sub_cancel] at h1 h2
  simp only [smul_eq_mul, nsmul_eq_mul] at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => radG_nonneg m s _), h2, ← mul_assoc,
    ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal h1]
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
  exact mul_nonneg (pow_nonneg (le_of_lt hr) m) (radG_nonneg m s r)

/-- The Gamma law in the variable `r = √y`. -/
lemma gamma_sq_apply (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ s : Set ℝ, MeasurableSet s →
    gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2) s =
      ENNReal.ofReal K * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * radG m s r) := by
  set A : ℝ := ((m : ℝ) + 1) / 2 with hA
  have hA0 : 0 < A := by positivity
  set c : ℝ := (√(2 * Real.pi))⁻¹ ^ (m + 1) with hc
  have hc0 : 0 < c := by positivity
  set G : ℝ := (1 / 2 : ℝ) ^ A / Real.Gamma A with hG
  have hG0 : 0 < G := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos hA0)
  refine ⟨2 * G / c, by positivity, fun s hs => ?_⟩
  have hsq : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact pow_pos (mem_Ioi.1 hr) 2
    · intro hy
      exact ⟨√y, Real.sqrt_pos.2 hy, Real.sq_sqrt (le_of_lt hy)⟩
  have h1 : gammaMeasure A (1 / 2) s =
      ∫⁻ y in Ioi (0 : ℝ), s.indicator (gammaPDF A (1 / 2)) y := by
    have h2 : ∀ y ∉ Ioi (0 : ℝ), y ≠ 0 → s.indicator (gammaPDF A (1 / 2)) y = 0 := by
      intro y hy hy0
      have h3 : y < 0 := lt_of_le_of_ne (not_lt.1 hy) hy0
      by_cases h : y ∈ s
      · rw [Set.indicator_of_mem h, gammaPDF_of_neg h3]
      · rw [Set.indicator_of_notMem h]
    rw [gammaMeasure, withDensity_apply _ hs, ← lintegral_indicator hs,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    have h4 : ∀ᵐ y : ℝ, y ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h4] with y hy0
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, h2 y hy hy0]
  rw [h1]
  conv_lhs => rw [← hsq]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun r => 2 * r)
      (fun r _ => by simpa using ((hasDerivAt_pow 2 r).hasDerivWithinAt))
      (fun r hr r' hr' h => (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hr')).1 h),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  change ENNReal.ofReal |2 * r| * s.indicator (gammaPDF A (1 / 2)) (r ^ 2) = _
  rw [abs_of_pos (by positivity)]
  by_cases h : r ^ 2 ∈ s
  · rw [Set.indicator_of_mem h, radG, Set.indicator_of_mem h, gammaPDF_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : (r ^ 2) ^ (A - 1) * r = r ^ m := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
      nth_rewrite 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0, ← Real.rpow_natCast r m]
      congr 1
      rw [hA]
      push_cast
      ring
    have h4 : Real.exp (-(1 / 2 * r ^ 2)) = Real.exp (-(r ^ 2) / 2) := by
      congr 1
      ring
    rw [h4, ← h3, ← hG, ← hc]
    field_simp
  · rw [Set.indicator_of_notMem h, radG, Set.indicator_of_notMem h]
    simp

/-- **Law of a sum of squares.** `m + 1` independent standard Gaussians. -/
theorem map_sumSq (m : ℕ) : (gaussN (m + 1)).map (fun g => ∑ i, g i ^ 2) =
    gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2) := by
  obtain ⟨K, _, hK⟩ := radial_lintegral m
  obtain ⟨L, _, hL⟩ := gamma_sq_apply m
  haveI : IsProbabilityMeasure ((gaussN (m + 1)).map fun g => ∑ i, g i ^ 2) :=
    Measure.isProbabilityMeasure_map
      (show Measurable fun g : Fin (m + 1) → ℝ => ∑ i, g i ^ 2 by fun_prop).aemeasurable
  haveI : IsProbabilityMeasure (gammaMeasure (((m : ℝ) + 1) / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have h1 : ∀ s, MeasurableSet s → (gaussN (m + 1)).map (fun g => ∑ i, g i ^ 2) s =
      ENNReal.ofReal K * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m * radG m s r) :=
    fun s hs => (map_sumSq_apply m hs).trans (hK s hs)
  -- both are probability measures, so the two constants agree
  have hP := h1 univ MeasurableSet.univ
  have hQ := hL univ MeasurableSet.univ
  rw [measure_univ] at hP hQ
  have hKL : ENNReal.ofReal K = ENNReal.ofReal L :=
    (ENNReal.eq_inv_of_mul_eq_one_left hP.symm).trans
      (ENNReal.eq_inv_of_mul_eq_one_left hQ.symm).symm
  refine Measure.ext fun s hs => ?_
  rw [h1 s hs, hL s hs, hKL]

/-- One square. -/
theorem map_sq_gaussian : (gaussianReal 0 1).map (fun t => t ^ 2) =
    gammaMeasure (1 / 2) (1 / 2) := by
  have h1 := map_sumSq 0
  have h2 : (gaussN 1).map (fun g => g 0) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq
  have h3 : (fun g : Fin (0 + 1) → ℝ => ∑ i, g i ^ 2) = (fun t : ℝ => t ^ 2) ∘ fun g => g 0 := by
    funext g
    simp
  have h4 := Measure.map_map (μ := gaussN (0 + 1)) (g := fun t : ℝ => t ^ 2)
    (f := fun g : Fin (0 + 1) → ℝ => g 0) (by fun_prop) (by fun_prop)
  have h2' : (gaussN (0 + 1)).map (fun g => g 0) = gaussianReal 0 1 := h2
  rw [h3, ← h4, h2'] at h1
  simpa using h1

/-- **Law of the squared coordinates.** -/
theorem map_sq_gaussN (n : ℕ) : (gaussN n).map (fun g i => g i ^ 2) =
    Measure.pi fun _ : Fin n => gammaMeasure (1 / 2) (1 / 2) := by
  haveI : ∀ _ : Fin n, SigmaFinite ((gaussianReal 0 1).map fun t => t ^ 2) := fun _ => by
    haveI : IsProbabilityMeasure ((gaussianReal 0 1).map fun t => t ^ 2) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    infer_instance
  unfold gaussN
  rw [Measure.pi_map_pi (f := fun _ t => t ^ 2) fun _ => by fun_prop]
  simp only [map_sq_gaussian]

end B301Sharp

#print axioms B301Sharp.map_sumSq
#print axioms B301Sharp.map_sq_gaussN
