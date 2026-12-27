import S56.Solve
import S56.Polar
import S56.Cut
import S56.HalfPeriod

/-!
# `T_A`, `T_B`, `I^β` as operators of finite measures on `[0,∞)`

With `κ = 1/2 - δ`: `∫ f(v/(1+r)) k(r)dr/(1+r) = ∫ f(v e^{-y}) e^{κy} dμ_k(y)`, and
`∫ F(v e^{-y}) e^{κy} dμ(y) = ∫_0^v s^{-δ} D_μ g(s) ds` for `F(t) = ∫_0^t s^{-δ} g(s) ds`.
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b N_B)

/-! ## Measurability of primitives -/

lemma measurable_primitive {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable fun t : ℝ => ∫ s in (0 : ℝ)..t, F s := by
  have h1 : StronglyMeasurable fun q : ℝ × ℝ => {q : ℝ × ℝ | q.2 ∈ Ioc 0 q.1}.indicator
      (fun q => F q.2) q := by
    refine (Measurable.indicator (hF.comp measurable_snd) ?_).stronglyMeasurable
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have h2 : StronglyMeasurable fun q : ℝ × ℝ => {q : ℝ × ℝ | q.2 ∈ Ioc q.1 0}.indicator
      (fun q => F q.2) q := by
    refine (Measurable.indicator (hF.comp measurable_snd) ?_).stronglyMeasurable
    exact (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h3 := (h1.integral_prod_right' (ν := volume)).measurable.sub
    (h2.integral_prod_right' (ν := volume)).measurable
  refine (congrArg Measurable (funext fun t => ?_)).mpr h3
  simp only [Pi.sub_apply, intervalIntegral, ← integral_indicator measurableSet_Ioc]
  rfl

lemma measurable_toFun (δ : ℝ) (x : X) : Measurable (toFun δ x) := by
  have hg := (Lp.stronglyMeasurable x.2).measurable
  exact (measurable_primitive (F := fun s => s ^ (-δ) * x.2 s) (by fun_prop)).const_add _

/-! ## The main identity -/

lemma scale_le {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {F : ℝ → ENNReal} (hF : Measurable F) :
    ENNReal.ofReal q * ∫⁻ s, F (s * q) ∂I01 ≤ ∫⁻ s, F s ∂I01 := by
  have h := lintegral_Ioi_scale h0 (hF.indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))
  have e : ∀ G : ℝ → ENNReal, ∫⁻ s in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator G s = ∫⁻ s, G s ∂I01 := by
    intro G
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self]
  rw [e] at h
  rw [h, ← e]
  refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun s hs => ?_)
  have hs : 0 < s := hs
  by_cases h2 : s ∈ Ioo (0 : ℝ) 1
  · have h3 : q * s ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith [h2.2]⟩
    rw [indicator_of_mem h2, indicator_of_mem h3, mul_comm]
  · rw [indicator_of_notMem h2]; exact zero_le

lemma integrable_star {δ : ℝ} (h1 : δ < 1 / 2) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) (g : H1) :
    Integrable (fun q : ℝ × ℝ => q.2 ^ (-δ) * (g (q.2 * Real.exp (-q.1)) * Real.exp (-q.1 / 2)))
      (μ.prod I01) := by
  have hg := (Lp.stronglyMeasurable g).measurable
  have hm : Measurable fun q : ℝ × ℝ =>
      q.2 ^ (-δ) * (g (q.2 * Real.exp (-q.1)) * Real.exp (-q.1 / 2)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hy : ∀ᵐ y ∂μ, 0 ≤ y := by rw [ae_iff]; simpa [Iio] using hμ
  set K1 := ∫⁻ s, ‖s ^ (-δ)‖ₑ ^ 2 ∂I01 with hK1
  set K2 := ∫⁻ s, ‖g s‖ₑ ^ 2 ∂I01 with hK2
  have f1 : K1 < ⊤ := by
    have := (memLp_two_iff_integrable_sq_norm (memLp_weight h1).1).1 (memLp_weight h1)
    have h2 := this.2
    simpa [HasFiniteIntegral, enorm_pow] using h2
  have f2 : K2 < ⊤ := by
    have := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).1).1 (Lp.memLp g)
    have h2 := this.2
    simpa [HasFiniteIntegral, enorm_pow] using h2
  rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
  calc _ ≤ ∫⁻ _, (K1 + K2) ∂μ := by
        refine lintegral_mono_ae (hy.mono fun y hy => ?_)
        have hq0 := Real.exp_pos (-y)
        have hq1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        calc _ ≤ ∫⁻ s, (‖s ^ (-δ)‖ₑ ^ 2 +
              ENNReal.ofReal (Real.exp (-y)) * ‖g (s * Real.exp (-y))‖ₑ ^ 2) ∂I01 := by
              refine lintegral_mono fun s => ?_
              try dsimp only
              have e : ENNReal.ofReal (Real.exp (-y)) = ‖Real.exp (-y / 2)‖ₑ ^ 2 := by
                rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
                  ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
                congr 2; push_cast; ring
              rw [enorm_mul, enorm_mul, e, ← mul_pow, mul_comm ‖g _‖ₑ]
              set A := ‖s ^ (-δ)‖ₑ
              set B := ‖Real.exp (-y / 2)‖ₑ * ‖g (s * Real.exp (-y))‖ₑ
              rcases le_total A B with h | h
              · calc A * B ≤ B * B := by gcongr
                  _ = B ^ 2 := (sq B).symm
                  _ ≤ _ := le_add_self
              · calc A * B ≤ A * A := by gcongr
                  _ = A ^ 2 := (sq A).symm
                  _ ≤ _ := le_self_add
          _ = K1 + ENNReal.ofReal (Real.exp (-y)) *
              ∫⁻ s, ‖g (s * Real.exp (-y))‖ₑ ^ 2 ∂I01 := by
              rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
          _ ≤ _ := by
              gcongr
              exact scale_le hq0 hq1 (F := fun s => ‖g s‖ₑ ^ 2) (by fun_prop)
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨f1, f2⟩) (measure_lt_top _ _)

/-- `∫ F(v e^{-y}) e^{κy} dμ(y) = ∫_0^v s^{-δ} D_μ g(s) ds`, for `F` with coordinates `(0,g)`. -/
theorem star {δ : ℝ} (h1 : δ < 1 / 2) (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    (g : H1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ y, toFun δ (0, g) (v * Real.exp (-y)) * Real.exp ((1 / 2 - δ) * y) ∂μ =
      ∫ s in Ioo (0 : ℝ) v, s ^ (-δ) * Dil μ g s := by
  have hint : Integrable (fun q : ℝ × ℝ => q.2 ^ (-δ) *
      (g (q.2 * Real.exp (-q.1)) * Real.exp (-q.1 / 2))) (μ.prod (volume.restrict (Ioo 0 v))) :=
    (integrable_star h1 μ hμ g).mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioo_subset_Ioo_right hv.2) le_rfl))
  calc _ = ∫ y, ∫ s in Ioo (0 : ℝ) v, s ^ (-δ) *
        (g (s * Real.exp (-y)) * Real.exp (-y / 2)) ∂volume ∂μ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        try dsimp only
        rw [toFun, zero_add, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.1]
        have h2 := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := v)
          (f := fun s => s ^ (-δ) * g s) (Real.exp (-y))
        rw [zero_mul] at h2
        rw [← h2, mul_comm, ← mul_assoc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hv.1] at hs
        rw [Real.mul_rpow hs.1 (Real.exp_pos _).le, ← Real.exp_mul]
        have e : Real.exp ((1 / 2 - δ) * y) * Real.exp (-y) * Real.exp (-y * -δ) =
            Real.exp (-y / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← e]; ring
    _ = ∫ s in Ioo (0 : ℝ) v, ∫ y, s ^ (-δ) * (g (s * Real.exp (-y)) * Real.exp (-y / 2)) ∂μ :=
        integral_integral_swap (f := fun y s => s ^ (-δ) *
          (g (s * Real.exp (-y)) * Real.exp (-y / 2))) hint
    _ = _ := by simp only [integral_const_mul]; rfl

/-! ## The measures of `T_A` and `T_B` -/

/-- The measure `μ_k` of a kernel `k`. -/
noncomputable def mker (δ : ℝ) (k : ℝ → ℝ) : Measure ℝ :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r =>
    ENNReal.ofReal (k r * (1 + r) ^ (-(3 / 2 - δ)))).map fun r => Real.log (1 + r)

section mker

variable {δ : ℝ} {k : ℝ → ℝ}

lemma measurable_dens (hk : Measurable k) :
    Measurable fun r => k r * (1 + r) ^ (-(3 / 2 - δ)) := by fun_prop

lemma finite_mk (h1 : δ < 1 / 2) (hk0 : ∀ r, 0 < r → 0 ≤ k r)
    (hi : IntegrableOn k (Ioi 0)) : IsFiniteMeasure (mker δ k) := by
  have : IsFiniteMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r =>
      ENNReal.ofReal (k r * (1 + r) ^ (-(3 / 2 - δ)))) := by
    refine isFiniteMeasure_withDensity ?_
    refine ((setLIntegral_mono' measurableSet_Ioi fun r hr => ?_).trans_lt
      (hi.lintegral_lt_top)).ne
    have hr : 0 < r := hr
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hk0 r hr) ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  exact Measure.isFiniteMeasure_map _ _

lemma mk_Iio : mker δ k (Iio 0) = 0 := by
  rw [mker, Measure.map_apply (by fun_prop) measurableSet_Iio]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurableSet_Iio.preimage (by fun_prop))]
  convert measure_empty (μ := volume)
  ext r
  simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false,
    not_and, not_lt]
  intro h
  by_contra hr
  exact absurd h (not_lt.2 (Real.log_nonneg (by linarith [not_le.1 hr])))

lemma integral_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hk : Measurable k)
    (hk0 : ∀ r, 0 < r → 0 ≤ k r) {F : ℝ → E} (hF : AEStronglyMeasurable F (mker δ k)) :
    ∫ y, F y ∂mker δ k =
      ∫ r in Ioi (0 : ℝ), (k r * (1 + r) ^ (-(3 / 2 - δ))) • F (Real.log (1 + r)) := by
  rw [mker, integral_map (by fun_prop) hF, integral_withDensity_eq_integral_toReal_smul
    (measurable_dens hk).ennreal_ofReal (by simp)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  rw [ENNReal.toReal_ofReal (mul_nonneg (hk0 r hr) (by positivity))]

/-- `T_k f(v) = ∫ f(v e^{-y}) e^{κy} dμ_k(y)`. -/
lemma op_eq (hk : Measurable k) (hk0 : ∀ r, 0 < r → 0 ≤ k r) {f : ℝ → ℝ} {v : ℝ}
    (hf : Measurable f) :
    ∫ r in Ioi (0 : ℝ), f (v / (1 + r)) * (k r / (1 + r)) =
      ∫ y, f (v * Real.exp (-y)) * Real.exp ((1 / 2 - δ) * y) ∂mker δ k := by
  rw [integral_mk hk hk0 (by fun_prop)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < 1 + r := by have : 0 < r := hr; linarith
  rw [Real.exp_neg, Real.exp_log hr, mul_comm (1 / 2 - δ), Real.exp_mul, Real.exp_log hr,
    smul_eq_mul]
  have e : (1 + r) ^ (-(3 / 2 - δ)) * (1 + r) ^ (1 / 2 - δ) = (1 + r)⁻¹ := by
    rw [← Real.rpow_add hr, ← Real.rpow_neg_one]; congr 1; ring
  rw [div_eq_mul_inv, div_eq_mul_inv, ← e]; ring

/-- The symbol of `μ_k` is `∫ k(r)(1+r)^{-P}dr` at `P = γ - 2πiξ`. -/
lemma sym_mk (hk : Measurable k) (hk0 : ∀ r, 0 < r → 0 ≤ k r) (ξ : ℝ) :
    sym (mker δ k) ξ = ∫ r in Ioi (0 : ℝ), (k r : ℂ) *
      (1 + (r : ℂ)) ^ (-(((3 / 2 - δ : ℝ) : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I)) := by
  have hm : Measurable fun y => ch y ξ := measurable_ch.comp measurable_prodMk_right
  rw [sym, integral_mk hk hk0 hm.aestronglyMeasurable]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < 1 + r := by have : 0 < r := hr; linarith
  have hne : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast hr.ne'
  try dsimp only
  have e1 : -(((3 / 2 - δ : ℝ) : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) =
      ((-(3 / 2 - δ) : ℝ) : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I := by push_cast; ring
  have e2 : (1 + (r : ℂ)) ^ ((-(3 / 2 - δ) : ℝ) : ℂ) = (((1 + r) ^ (-(3 / 2 - δ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hr.le, Complex.ofReal_add, Complex.ofReal_one]
  have hlog : Complex.log (1 + (r : ℂ)) = (Real.log (1 + r) : ℂ) := by
    rw [Complex.ofReal_log hr.le, Complex.ofReal_add, Complex.ofReal_one]
  have e3 : (1 + (r : ℂ)) ^ ((2 * Real.pi * ξ : ℝ) * Complex.I) = ch (Real.log (1 + r)) ξ := by
    rw [Complex.cpow_def_of_ne_zero hne, hlog, ch]; congr 1; push_cast; ring
  rw [Complex.real_smul, e1, Complex.cpow_add _ _ hne, e2, e3, Complex.ofReal_mul, mul_assoc]

end mker

/-! ## The measure of `I^β` -/

/-- `ϰ(y)dy` with `ϰ(y) = (1-e^{-y})^{β-1} e^{-(γ-β)y}/Γ(β)`. -/
noncomputable def mβ (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun y =>
    ENNReal.ofReal (1 / Real.Gamma beta * phi beta (3 / 2 - δ - beta) y)

/-- `e^{-κy}dy`, the measure of integration. -/
noncomputable def mE (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun y => ENNReal.ofReal (Real.exp (-((1 / 2 - δ) * y)))

lemma dens_Iio (f : ℝ → ENNReal) : ((volume.restrict (Ioi (0 : ℝ))).withDensity f) (Iio 0) = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Iio]
  convert measure_empty (μ := volume)
  ext r
  simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun h => h.le

lemma integral_dens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ → ℝ}
    (hk : Measurable k) (hk0 : ∀ r, 0 < r → 0 ≤ k r) (F : ℝ → E) :
    ∫ y, F y ∂((volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (k r)) =
      ∫ r in Ioi (0 : ℝ), k r • F r := by
  rw [integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal (by simp)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [ENNReal.toReal_ofReal (hk0 r hr)]

end AIM397.S56
