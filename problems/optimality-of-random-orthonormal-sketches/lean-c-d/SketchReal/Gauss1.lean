import SketchReal.Defs

/-! Standard Gaussian vectors: images under co-isometries, second moment, inverse moment. -/

open MeasureTheory ProbabilityTheory Module WithLp
open scoped ENNReal RealInnerProductSpace

namespace SketchReal

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem std_map_coiso (L : E →L[ℝ] F) (M : F → E) (h : ∀ x t, ⟪L x, t⟫ = ⟪x, M t⟫)
    (hM : ∀ t, ‖M t‖ = ‖t‖) : (stdGaussian E).map L = stdGaussian F := by
  have : IsProbabilityMeasure ((stdGaussian E).map L) :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
  simp_rw [h]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, hM]

theorem std_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] :
    (Measure.pi fun i => stdGaussian (E i)).map (toLp 2) = stdGaussian (PiLp 2 E) := by
  have : IsProbabilityMeasure ((Measure.pi fun i => stdGaussian (E i)).map (toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  simp_rw [charFun_pi, charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  have : ((‖t‖ : ℂ)) ^ 2 = ∑ i, (‖t i‖ : ℂ) ^ 2 := by
    exact_mod_cast PiLp.norm_sq_eq_of_L2 E t
  rw [this, ← Finset.sum_neg_distrib, Finset.sum_div]

/-- Transfer of integrals of functions of `‖x‖²` to independent coordinates. -/
theorem std_norm (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (‖x‖ ^ 2) ∂(stdGaussian E) =
      ∫⁻ x : Fin (finrank ℝ E) → ℝ, f (∑ i, x i ^ 2) ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  have hm : Measurable (fun x : Fin (finrank ℝ E) → ℝ => ∑ i, x i • stdOrthonormalBasis ℝ E i) := by
    fun_prop
  rw [stdGaussian, lintegral_map (f := fun x : E => f (‖x‖ ^ 2)) (by fun_prop) hm]
  refine lintegral_congr fun x => ?_
  have h : ∑ i, x i • stdOrthonormalBasis ℝ E i =
      (stdOrthonormalBasis ℝ E).repr.symm (toLp 2 x) :=
    ((stdOrthonormalBasis ℝ E).sum_repr_symm (toLp 2 x))
  rw [h, LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
end

theorem gauss_sq : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have h : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h2 := h.integrable_sq
  have hv : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at hv
  simp only [id] at h2 hv
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun x => sq_nonneg x)]
  simpa using congrArg ENNReal.ofReal hv

theorem gauss_exp {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-t * x ^ 2)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((1 + 2 * t) ^ (-(1 / 2) : ℝ)) := by
  have hi : Integrable (fun x : ℝ => Real.exp (-t * x ^ 2)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x, mul_nonneg ht (sq_nonneg x)])
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  rw [integral_gaussianReal_eq_integral_smul (by simp)]
  have : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (-t * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, mul_assoc]
    rw [← Real.exp_add]; congr 2; ring
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  congr 1
  have := Real.pi_pos
  field_simp
  ring

theorem tail_int {n : ℕ} (hn : 3 ≤ n) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t) ^ (-(n / 2) : ℝ)) =
      ENNReal.ofReal (1 / (n - 2)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let F : ℝ → ℝ := fun t => -(1 / (n - 2)) * (1 + 2 * t) ^ (1 - n / 2 : ℝ)
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F ((1 + 2 * x) ^ (-(n / 2) : ℝ)) x := by
    intro x hx
    have hx : (0 : ℝ) ≤ x := hx
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
    have := (h1.rpow_const (p := (1 - n / 2 : ℝ)) (Or.inl (by positivity))).const_mul
      (-(1 / (n - 2 : ℝ)))
    refine this.congr_deriv ?_
    rw [show (1 - n / 2 - 1 : ℝ) = -(n / 2) by ring]
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hl : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + 2 * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.const_mul_atTop (by norm_num))
    have := ((tendsto_rpow_neg_atTop (y := (n / 2 - 1 : ℝ)) (by linarith)).comp h1).const_mul
      (-(1 / (n - 2 : ℝ)))
    simp only [mul_zero] at this
    refine this.congr fun t => ?_
    simp only [F, Function.comp]
    congr 2; ring
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + 2 * x) ^ (-(n / 2) : ℝ) := fun x hx => by
    have : (0 : ℝ) < x := hx
    positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd hpos hl
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpos)),
    integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hl]
  simp [F]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Second moment. -/
theorem std_sq : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(stdGaussian E) = finrank ℝ E := by
  rw [std_norm ENNReal.ofReal ENNReal.measurable_ofReal]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  rw [lintegral_finsetSum _ fun i _ => by fun_prop]
  have : ∀ i : Fin (finrank ℝ E), ∫⁻ x : Fin (finrank ℝ E) → ℝ, ENNReal.ofReal (x i ^ 2)
      ∂Measure.pi (fun _ => gaussianReal 0 1) = 1 := by
    intro i
    rw [← gauss_sq]
    exact (measurePreserving_eval (fun _ : Fin (finrank ℝ E) => gaussianReal 0 1) i).lintegral_comp
      (f := fun y => ENNReal.ofReal (y ^ 2)) (by fun_prop)
  simp [this]

theorem std_exp {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-t * ‖x‖ ^ 2)) ∂(stdGaussian E) =
      ENNReal.ofReal ((1 + 2 * t) ^ (-(finrank ℝ E / 2) : ℝ)) := by
  rw [std_norm (fun y => ENNReal.ofReal (Real.exp (-t * y))) (by fun_prop)]
  simp_rw [Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  have hind := iIndepFun_pi (μ := fun _ : Fin (finrank ℝ E) => gaussianReal 0 1)
    (X := fun _ x => ENNReal.ofReal (Real.exp (-t * x ^ 2)))
    (fun i => by fun_prop)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind (fun i => by fun_prop)]
  have : ∀ i : Fin (finrank ℝ E), ∫⁻ x : Fin (finrank ℝ E) → ℝ,
      ENNReal.ofReal (Real.exp (-t * x i ^ 2))
      ∂Measure.pi (fun _ => gaussianReal 0 1) = ENNReal.ofReal ((1 + 2 * t) ^ (-(1 / 2) : ℝ)) := by
    intro i
    rw [← gauss_exp ht]
    exact (measurePreserving_eval (fun _ : Fin (finrank ℝ E) => gaussianReal 0 1) i).lintegral_comp
      (f := fun y => ENNReal.ofReal (Real.exp (-t * y ^ 2))) (by fun_prop)
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2; ring

/-- A nonzero linear functional is a.s. nonzero. -/
theorem std_inner_ne {u : E} (hu : ‖u‖ = 1) : ∀ᵐ x ∂(stdGaussian E), ⟪x, u⟫ ≠ 0 := by
  have h := std_map_coiso (E := E) (F := ℝ) ((innerSL ℝ) u) (fun t => t • u)
    (fun x t => by simp [inner_smul_right, real_inner_comm]) (fun t => by simp [norm_smul, hu])
  have h2 : ∀ᵐ y ∂(stdGaussian ℝ), y ≠ (0 : ℝ) := by
    have h3 : stdGaussian ℝ = gaussianReal 0 1 := by
      apply Measure.ext_of_charFun; funext t
      simp [charFun_stdGaussian, charFun_gaussianReal, ← Complex.ofReal_pow, neg_div]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [h3, ae_iff]; simp
  rw [← h] at h2
  filter_upwards [ae_of_ae_map (by fun_prop) h2] with x hx
  simpa [real_inner_comm] using hx

/-- Inverse second moment. -/
theorem std_inv (hn : 3 ≤ finrank ℝ E) :
    ∫⁻ x, ENNReal.ofReal (1 / ‖x‖ ^ 2) ∂(stdGaussian E) =
      ENNReal.ofReal (1 / (finrank ℝ E - 2)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  have h1 : ∀ᵐ x ∂(stdGaussian E), ENNReal.ofReal (1 / ‖x‖ ^ 2) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * ‖x‖ ^ 2)) := by
    filter_upwards [std_inner_ne hu] with x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hp : 0 < ‖x‖ ^ 2 := by positivity
    have e : ∀ t : ℝ, Real.exp (-t * ‖x‖ ^ 2) = Real.exp (-‖x‖ ^ 2 * t) := fun t => by
      congr 1; ring
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
      (ae_of_all _ fun x => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith)]
    simp [neg_div_neg_eq]
  rw [lintegral_congr_ae h1, lintegral_lintegral_swap (by fun_prop), ← tail_int hn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  exact std_exp (le_of_lt ht)
end

end SketchReal
