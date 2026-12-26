/- Gaussian facts for Lemma A: resampling a set of columns, fourth moments, inverse chi-square(5) -/
import B301.ProbGap
import Mathlib

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301Rate

open B301

/-! ### Resampling a set of columns -/

/-- Take the columns in `S` from `y`, the others from `x`. -/
def pw {d : ℕ} (S : Finset (Fin d)) (x y : Cols d) : Cols d :=
  fun j => if j ∈ S then y j else x j

theorem measurable_pw {d : ℕ} (S : Finset (Fin d)) :
    Measurable fun p : Cols d × Cols d => pw S p.1 p.2 := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold pw
  by_cases h : j ∈ S
  · simp only [h, if_true]
    exact (measurable_pi_apply j).comp measurable_snd
  · simp only [h, if_false]
    exact (measurable_pi_apply j).comp measurable_fst

theorem map_pw {d : ℕ} (S : Finset (Fin d)) :
    ((gaussCols d).prod (gaussCols d)).map (fun p => pw S p.1 p.2) = gaussCols d := by
  unfold gaussCols
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_pw S) (MeasurableSet.univ_pi hs)]
  have h : (fun p : Cols d × Cols d => pw S p.1 p.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi fun j => if j ∈ S then Set.univ else s j) ×ˢ
        (Set.univ.pi fun j => if j ∈ S then s j else Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, pw]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩ <;>
        · have := h j
          split_ifs at this ⊢ <;> first | exact this | exact Set.mem_univ _
    · rintro ⟨h1, h2⟩ j
      have a := h1 j
      have b := h2 j
      split_ifs at a b ⊢
      · exact b
      · exact a
  rw [h, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem lintegral_pw {d : ℕ} (S : Finset (Fin d)) {g : Cols d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂gaussCols d = ∫⁻ x, ∫⁻ y, g (pw S x y) ∂gaussCols d ∂gaussCols d := by
  conv_lhs => rw [← map_pw S]
  rw [lintegral_map hg (measurable_pw S)]
  exact lintegral_prod _ (hg.comp (measurable_pw S)).aemeasurable

/-! ### Fourth moment -/

theorem integrable_gamma_pow (n : ℕ) : Integrable (fun z : ℝ => z ^ n) γ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) n (by simp)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).mp ?_
  refine h.congr (ae_of_all _ fun z => ?_)
  simp [norm_pow]

theorem integral_gamma_four : ∫ z, z ^ 4 ∂γ = 3 := by
  have h := gaussian_ibp (f := fun z : ℝ => z ^ 3) (f' := fun z => 3 * z ^ 2)
    (fun x => by simpa using hasDerivAt_pow 3 x)
    ((integrable_gamma_pow 4).congr (ae_of_all _ fun z => by ring))
    ((integrable_gamma_pow 2).const_mul 3) (integrable_gamma_pow 3)
  have h4 : ∫ z, z ^ 4 ∂γ = ∫ z, z * z ^ 3 ∂γ := by
    congr 1
    funext z
    ring
  rw [h4, h, integral_const_mul, pg_integral_sq, mul_one]

theorem lintegral_inner_four {d : ℕ} {w : E d} (hw : ‖w‖ = 1) :
    ∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 2) * ENNReal.ofReal (⟪w, a⟫ ^ 2) ∂stdGaussian (E d) = 3 := by
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 4) := by fun_prop
  have h : ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂((stdGaussian (E d)).map fun x => ⟪w, x⟫)
      = ∫⁻ a, ENNReal.ofReal (⟪w, a⟫ ^ 4) ∂stdGaussian (E d) :=
    lintegral_map hm (pg_measurable_inner w)
  have e : (fun a : E d => ENNReal.ofReal (⟪w, a⟫ ^ 2) * ENNReal.ofReal (⟪w, a⟫ ^ 2))
      = fun a => ENNReal.ofReal (⟪w, a⟫ ^ 4) := by
    funext a
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← pow_add]
  rw [e, ← h, pg_map_inner_unit hw,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gamma_pow 4)
      (ae_of_all _ fun z => by positivity), integral_gamma_four]
  norm_num

/-! ### The thirty squared projections -/

private theorem lintegral_pair {d : ℕ} {w : Fin 6 → E d} (hw : Orthonormal ℝ w)
    (p q : Fin d × Fin 6) :
    ∫⁻ y, ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2)
      ∂gaussCols d = if p = q then 3 else 1 := by
  have hm : ∀ l : Fin 6, Measurable fun a : E d => ENNReal.ofReal (⟪w l, a⟫ ^ 2) := fun l =>
    ((pg_measurable_inner (w l)).pow_const 2).ennreal_ofReal
  have hev : ∀ j : Fin d, MeasurePreserving (fun y : Cols d => y j) (gaussCols d)
      (stdGaussian (E d)) := fun j => by
    unfold gaussCols
    exact measurePreserving_eval (fun _ : Fin d => stdGaussian (E d)) j
  by_cases hj : p.1 = q.1
  · rw [← hj]
    have h := (hev p.1).lintegral_comp
      (f := fun a => ENNReal.ofReal (⟪w p.2, a⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, a⟫ ^ 2))
      ((hm p.2).mul (hm q.2))
    rw [h]
    by_cases hl : p.2 = q.2
    · have hpq : p = q := Prod.ext hj hl
      rw [if_pos hpq, ← hl]
      exact lintegral_inner_four (hw.1 _)
    · have hpq : p ≠ q := fun e => hl (congrArg Prod.snd e)
      rw [if_neg hpq]
      have hg : Measurable fun z : ℝ => ENNReal.ofReal (z ^ 2) := by fun_prop
      have hpair : Measurable fun a : E d => (⟪w p.2, a⟫, ⟪w q.2, a⟫) :=
        (pg_measurable_inner _).prodMk (pg_measurable_inner _)
      have h2 : ∫⁻ z, ENNReal.ofReal (z.1 ^ 2) * ENNReal.ofReal (z.2 ^ 2)
            ∂((stdGaussian (E d)).map fun a => (⟪w p.2, a⟫, ⟪w q.2, a⟫))
          = ∫⁻ a, ENNReal.ofReal (⟪w p.2, a⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, a⟫ ^ 2)
              ∂stdGaussian (E d) :=
        lintegral_map (by fun_prop) hpair
      rw [← h2, map_pair_stdGaussian _ _ (hw.1 _) (hw.1 _) (hw.2 hl),
        lintegral_prod_mul hg.aemeasurable hg.aemeasurable, pg_lintegral_sq, mul_one]
  · have hpq : p ≠ q := fun e => hj (congrArg Prod.fst e)
    rw [if_neg hpq]
    have hpair : Measurable fun y : Cols d => (y p.1, y q.1) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have h1 : (gaussCols d).map (fun y => (y p.1, y q.1))
        = (stdGaussian (E d)).prod (stdGaussian (E d)) := by
      unfold gaussCols
      exact pl_map_eval_pair (stdGaussian (E d)) hj
    have h2 : ∫⁻ z, ENNReal.ofReal (⟪w p.2, z.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, z.2⟫ ^ 2)
          ∂((gaussCols d).map fun y => (y p.1, y q.1))
        = ∫⁻ y, ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2)
            ∂gaussCols d :=
      lintegral_map (((hm p.2).comp measurable_fst).mul ((hm q.2).comp measurable_snd)) hpair
    rw [← h2, h1, lintegral_prod_mul (hm _).aemeasurable (hm _).aemeasurable,
      pg_lintegral_inner_sq (hw.1 _), pg_lintegral_inner_sq (hw.1 _), mul_one]

/-- `E Γ⁴ = 30 · 32 = 960`. -/
theorem lintegral_Gamma_sq {d : ℕ} {w : Fin 6 → E d} (hw : Orthonormal ℝ w)
    (B : Finset (Fin d)) (hB : B.card = 5) :
    ∫⁻ y, ENNReal.ofReal (∑ j ∈ B, ∑ l, ⟪w l, y j⟫ ^ 2) ^ 2 ∂gaussCols d = 960 := by
  set P : Finset (Fin d × Fin 6) := B ×ˢ Finset.univ with hP
  have hm : ∀ p : Fin d × Fin 6, Measurable fun y : Cols d =>
      ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) := fun p =>
    (((pg_measurable_inner (w p.2)).comp (measurable_pi_apply p.1)).pow_const 2).ennreal_ofReal
  have e : ∀ y : Cols d, ENNReal.ofReal (∑ j ∈ B, ∑ l, ⟪w l, y j⟫ ^ 2) ^ 2
      = ∑ p ∈ P, ∑ q ∈ P,
          ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2) := by
    intro y
    have h : ∑ j ∈ B, ∑ l, ⟪w l, y j⟫ ^ 2 = ∑ p ∈ P, ⟪w p.2, y p.1⟫ ^ 2 := by
      rw [hP, Finset.sum_product]
    rw [h, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), sq, Finset.sum_mul_sum]
  have hm2 : ∀ p q : Fin d × Fin 6, Measurable fun y : Cols d =>
      ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2) :=
    fun p q => (hm p).mul (hm q)
  simp_rw [e]
  rw [lintegral_finsetSum P fun p _ => Finset.measurable_fun_sum _ fun q _ => hm2 p q]
  have h1 : ∀ p ∈ P, ∫⁻ y, ∑ q ∈ P,
      ENNReal.ofReal (⟪w p.2, y p.1⟫ ^ 2) * ENNReal.ofReal (⟪w q.2, y q.1⟫ ^ 2) ∂gaussCols d
      = 32 := by
    intro p hp
    rw [lintegral_finsetSum P fun q _ => hm2 p q]
    simp_rw [lintegral_pair hw p]
    have h2 : ∀ q : Fin d × Fin 6, (if p = q then (3 : ℝ≥0∞) else 1)
        = 1 + (if p = q then 2 else 0) := fun q => by
      split_ifs <;> norm_num
    simp_rw [h2]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hp, Finset.sum_const, hP,
      Finset.card_product, hB, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_const, hP, Finset.card_product, hB, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-! ### `E (chi²₅)⁻² = 1/3` -/

theorem integral_exp_neg_sq_gamma {s : ℝ} (hs : 0 ≤ s) :
    ∫ z, Real.exp (-(s * z ^ 2)) ∂γ = (√(1 + 2 * s))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun z => gaussianPDFReal 0 1 z • Real.exp (-(s * z ^ 2)))
      = fun z => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 + s) * z ^ 2) := by
    funext z
    rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  have h1 : 0 < 1 + 2 * s := by linarith
  have h2 : Real.pi / (1 / 2 + s) = (2 * Real.pi) / (1 + 2 * s) := by
    rw [div_eq_div_iff (by linarith) h1.ne']
    ring
  have h3 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [e, integral_const_mul, integral_gaussian, h2, Real.sqrt_div (by positivity),
    div_eq_mul_inv, inv_mul_cancel_left₀ h3]

theorem lintegral_s_mul_inv_sqrt :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * (√(1 + 2 * s))⁻¹ ^ 5)
      = ENNReal.ofReal (1 / 3) := by
  set F : ℝ → ℝ := fun s => -(1 / 2) * (√(1 + 2 * s))⁻¹ + 1 / 6 * (√(1 + 2 * s))⁻¹ ^ 3 with hF
  have hder : ∀ s : ℝ, 0 ≤ s → HasDerivAt F (s * (√(1 + 2 * s))⁻¹ ^ 5) s := by
    intro s hs
    have h1 : 0 < 1 + 2 * s := by linarith
    have h2 : 0 < √(1 + 2 * s) := Real.sqrt_pos.mpr h1
    have hsq : √(1 + 2 * s) ^ 2 = 1 + 2 * s := Real.sq_sqrt h1.le
    have hr : HasDerivAt (fun t : ℝ => √(1 + 2 * t)) ((√(1 + 2 * s))⁻¹) s := by
      have h := (((hasDerivAt_id s).const_mul 2).const_add 1).sqrt h1.ne'
      refine h.congr_deriv ?_
      simp only [id, mul_one]
      rw [div_mul_eq_div_div, div_self two_ne_zero, one_div]
    have hi := hr.inv h2.ne'
    have h := (hi.const_mul (-(1 / 2 : ℝ))).add ((hi.pow 3).const_mul (1 / 6 : ℝ))
    refine h.congr_deriv ?_
    have hs' : s = (√(1 + 2 * s) ^ 2 - 1) / 2 := by rw [hsq]; ring
    simp only [Pi.inv_apply]
    generalize √(1 + 2 * s) = r at h2 hs' ⊢
    have hr0 := h2.ne'
    rw [hs']
    push_cast
    field_simp
    ring
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℝ => (√(1 + 2 * s))⁻¹) Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.inv_tendsto_atTop (Real.tendsto_sqrt_atTop.comp ?_)
      exact Filter.tendsto_atTop_add_const_left _ 1
        (Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id)
    have h := (h1.const_mul (-(1 / 2 : ℝ))).add ((h1.pow 3).const_mul (1 / 6 : ℝ))
    have e0 : (0 : ℝ) = -(1 / 2) * 0 + 1 / 6 * 0 ^ 3 := by norm_num
    rw [e0]
    exact h
  have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * (√(1 + 2 * s))⁻¹ ^ 5 := fun s hs =>
    mul_nonneg (le_of_lt hs) (by positivity)
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (hder 0 le_rfl).continuousAt.continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont
    (fun s hs => hder s (le_of_lt hs)) hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun s hs => hder s (le_of_lt hs)) hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hpos)), hval]
  congr 1
  norm_num [hF]

theorem lintegral_s_exp {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-(s * t)))
      = (ENNReal.ofReal t)⁻¹ ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := t) two_pos ht
  have e : ∫ s in Set.Ioi (0 : ℝ), s ^ ((2 : ℝ) - 1) * Real.exp (-(t * s))
      = ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s * t)) := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    norm_num [mul_comm]
  have hv : (1 / t) ^ (2 : ℝ) * Real.Gamma 2 = t⁻¹ ^ 2 := by
    rw [Real.Gamma_two, mul_one, Real.rpow_two, one_div]
  rw [e, hv] at h
  have hint : IntegrableOn (fun s => s * Real.exp (-(s * t))) (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [h]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun s hs => mul_nonneg (le_of_lt hs) (Real.exp_pos _).le)), h,
    ENNReal.ofReal_pow (inv_nonneg.mpr ht.le), ENNReal.ofReal_inv_of_pos ht]

theorem lintegral_inv_normSq_five :
    ∫⁻ g : E 5, (ENNReal.ofReal (‖g‖ ^ 2))⁻¹ ^ 2 ∂stdGaussian (E 5) = ENNReal.ofReal (1 / 3) := by
  have h1 : ∫⁻ g : E 5, (ENNReal.ofReal (‖g‖ ^ 2))⁻¹ ^ 2 ∂stdGaussian (E 5)
      = ∫⁻ g : E 5, (∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s * Real.exp (-(s * ‖g‖ ^ 2)))) ∂stdGaussian (E 5) := by
    refine lintegral_congr_ae ?_
    filter_upwards [stdGaussian_ne_zero (d := 5) (by norm_num)] with g hg
    have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    exact (lintegral_s_exp (by positivity)).symm
  have h2 : ∀ s ∈ Set.Ioi (0 : ℝ),
      ∫⁻ g : E 5, ENNReal.ofReal (s * Real.exp (-(s * ‖g‖ ^ 2))) ∂stdGaussian (E 5)
        = ENNReal.ofReal (s * (√(1 + 2 * s))⁻¹ ^ 5) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have hint : Integrable (fun g : E 5 => s * Real.exp (-(s * ‖g‖ ^ 2))) (stdGaussian (E 5)) := by
      refine (Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun g => ?_)).const_mul s
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hs0 (sq_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun g => mul_nonneg hs0 (Real.exp_pos _).le), integral_const_mul]
    congr 2
    have hm : Measurable fun x : Fin 5 → ℝ => (WithLp.toLp 2 x : E 5) :=
      WithLp.measurable_toLp 2 (Fin 5 → ℝ)
    rw [← map_pi_eq_stdGaussian,
      integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have e : (fun x : Fin 5 → ℝ => Real.exp (-(s * ‖(WithLp.toLp 2 x : E 5)‖ ^ 2)))
        = fun x => ∏ i, Real.exp (-(s * x i ^ 2)) := by
      funext x
      rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [e, integral_fintype_prod_eq_prod (ι := Fin 5) (μ := fun _ => γ)
      (fun _ z => Real.exp (-(s * z ^ 2))), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, integral_exp_neg_sq_gamma hs0]
  rw [h1, lintegral_lintegral_swap, setLIntegral_congr_fun measurableSet_Ioi h2,
    lintegral_s_mul_inv_sqrt]
  exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable

/-- Five orthonormal projections of a standard Gaussian form a standard Gaussian in `ℝ⁵`. -/
theorem map_proj_five {d : ℕ} {e : Fin 5 → E d} (he : Orthonormal ℝ e) :
    (stdGaussian (E d)).map (fun a => (WithLp.toLp 2 (fun k => ⟪e k, a⟫) : E 5))
      = stdGaussian (E 5) := by
  let L : E d →L[ℝ] E 5 :=
    ((EuclideanSpace.equiv (Fin 5) ℝ).symm : (Fin 5 → ℝ) →L[ℝ] E 5).comp
      (ContinuousLinearMap.pi fun k => innerSL ℝ (e k))
  have hL : (fun a => (WithLp.toLp 2 (fun k => ⟪e k, a⟫) : E 5)) = L := rfl
  rw [hL]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hin : ∀ a : E d, ⟪L a, t⟫ = ⟪a, ∑ k, t k • e k⟫ := by
    intro a
    rw [PiLp.inner_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, real_inner_comm (e k) a]
    change ⟪(⟪e k, a⟫ : ℝ), t k⟫ = t k * ⟪e k, a⟫
    rw [RCLike.inner_apply]
    simp
  have h1 : charFun ((stdGaussian (E d)).map L) t
      = charFun (stdGaussian (E d)) (∑ k, t k • e k) := by
    rw [charFun_apply, charFun_apply,
      integral_map L.continuous.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    simp_rw [hin]
  have h2 : ‖∑ k, t k • e k‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by simp [sq]
  rw [h1, charFun_stdGaussian, charFun_stdGaussian]
  norm_cast
  rw [h2]

theorem lintegral_inv_chi_five {d : ℕ} {e : Fin 5 → E d} (he : Orthonormal ℝ e) :
    ∫⁻ a, (ENNReal.ofReal (∑ k, ⟪e k, a⟫ ^ 2))⁻¹ ^ 2 ∂stdGaussian (E d)
      = ENNReal.ofReal (1 / 3) := by
  have hm : Measurable fun a : E d => (WithLp.toLp 2 (fun k => ⟪e k, a⟫) : E 5) :=
    (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp
      (measurable_pi_lambda _ fun k => pg_measurable_inner (e k))
  have hf : Measurable fun g : E 5 => (ENNReal.ofReal (‖g‖ ^ 2))⁻¹ ^ 2 := by fun_prop
  rw [← lintegral_inv_normSq_five, ← map_proj_five he, lintegral_map hf hm]
  refine lintegral_congr fun a => ?_
  rw [EuclideanSpace.real_norm_sq_eq]

theorem ae_chi_five_pos {d : ℕ} {e : Fin 5 → E d} (he : Orthonormal ℝ e) :
    ∀ᵐ a ∂stdGaussian (E d), 0 < ∑ k, ⟪e k, a⟫ ^ 2 := by
  have hm : Measurable fun a : E d => (WithLp.toLp 2 (fun k => ⟪e k, a⟫) : E 5) :=
    (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp
      (measurable_pi_lambda _ fun k => pg_measurable_inner (e k))
  have h := stdGaussian_ne_zero (d := 5) (by norm_num)
  rw [← map_proj_five he] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with a ha
  have hn := norm_pos_iff.mpr ha
  have := pow_pos hn 2
  rwa [EuclideanSpace.real_norm_sq_eq] at this

end B301Rate
