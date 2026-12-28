import NEUMANN.Rint
import NEUMANN.Wirt
/-! Sharp Poincaré inequalities on the rectangle, from one dimension. -/
open MeasureTheory Set Topology
open scoped Real
namespace Neumann

lemma par_cont {f : ℂ → ℝ} (hf : Continuous f) :
    Continuous fun x : ℝ => ∫ y in (-(1/2):ℝ)..(1/2), f ⟨x, y⟩ := by
  have h : Continuous (Function.uncurry fun x y : ℝ => f ⟨x, y⟩) := hf.comp pt_cont
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

lemma avg_deriv {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩)
      (∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ 1) x := by
  have c1 := pd_cont hp 1
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := x-1) (b := x+1)).prod
    (isCompact_Icc (a := (-(1/2):ℝ)) (b := 1/2))).exists_bound_of_continuousOn (c1.comp pt_cont).continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)) (.of_forall fun t => (cy hp.continuous t).aestronglyMeasurable)
    ((cy hp.continuous x).intervalIntegrable _ _) (cy c1 x).aestronglyMeasurable
    (.of_forall fun y hy t ht => ?_) (by simp) (.of_forall fun y _ t _ => dx hp t y)).2
  rw [uIoc_of_le (by norm_num)] at hy
  exact hC (t, y) ⟨ht, Ioc_subset_Icc_self hy⟩

/-- Slicing: a bound for the average in `y` gives a bound for the function. -/
lemma core {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) {K : ℝ} (hK : K ≤ π^2)
    (h : K * ∫ x in (-1:ℝ)..1, (∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩)^2 ≤
      ∫ x in (-1:ℝ)..1, (∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ 1)^2) :
    K * mass R p p ≤ dir R p p := by
  have c0 := hp.continuous
  have c1 := pd_cont hp 1
  have c2 := pd_cont hp Complex.I
  have s1 : Continuous fun z => p z ^ 2 := by fun_prop
  have s2 : Continuous fun z => fderiv ℝ p z 1 ^ 2 := by fun_prop
  have s3 : Continuous fun z => fderiv ℝ p z Complex.I ^ 2 := by fun_prop
  have eM : mass R p p = ∫ x in (-1:ℝ)..1, ∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩ ^ 2 := by
    rw [mass, ← R_xy s1]; simp only [pow_two]
  have eD : dir R p p = (∫ x in (-1:ℝ)..1, ∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ 1 ^ 2) +
      ∫ x in (-1:ℝ)..1, ∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ Complex.I ^ 2 := by
    rw [dir, ← R_xy s2, ← R_xy s3, ← integral_add]
    · simp only [inner_grad, pow_two]
    · exact (s2.continuousOn.integrableOn_compact R_bdd.isCompact_closure).mono_set subset_closure
    · exact (s3.continuousOn.integrableOn_compact R_bdd.isCompact_closure).mono_set subset_closure
  have q0 : Continuous fun x : ℝ => (∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩)^2 := (par_cont c0).pow 2
  have q1 : Continuous fun x : ℝ => (∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ 1)^2 := (par_cont c1).pow 2
  have m1 := par_cont s1
  have m2 := par_cont s2
  have m3 := par_cont s3
  have I : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume (-1) 1 := fun h => h.intervalIntegrable _ _
  have t1 : ∫ x in (-1:ℝ)..1, (∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ 1)^2 ≤
      ∫ x in (-1:ℝ)..1, ∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ 1 ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num) (I q1) (I m2)
      fun x _ => sq_integral_le (by norm_num) (cy c1 x)
  have t2 : ∫ x in (-1:ℝ)..1, (∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩)^2 ≤
      ∫ x in (-1:ℝ)..1, ∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩ ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num) (I q0) (I m1)
      fun x _ => sq_integral_le (by norm_num) (cy c0 x)
  have t3 : ∫ x in (-1:ℝ)..1, π^2 * ((∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩ ^ 2) -
        (∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩)^2) ≤
      ∫ x in (-1:ℝ)..1, ∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ Complex.I ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num) (I (continuous_const.mul (m1.sub q0))) (I m3)
      fun x _ => wirtinger_unit (by norm_num) (fun y => dy hp x y) (cy c2 x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (I m1) (I q0)] at t3
  rw [eM, eD]
  have := mul_le_mul_of_nonneg_right hK (sub_nonneg.2 t2)
  linarith

/-- Mean zero: constant `π²/4`. -/
lemma poinc {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) (h0 : ∫ z in R, p z = 0) :
    π^2/4 * mass R p p ≤ dir R p p := by
  refine core hp (by nlinarith [sq_nonneg π]) ?_
  have := wirtinger (a := -1) (b := 1) (by norm_num) (avg_deriv hp) (par_cont (pd_cont hp 1))
    (by rw [← R_xy hp.continuous, h0])
  convert this using 2
  ring

/-- Mean zero and even in `x`: constant `π²`. -/
lemma poinc_even {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) (h0 : ∫ z in R, p z = 0)
    (he : ∀ x y : ℝ, p ⟨-x, y⟩ = p ⟨x, y⟩) : π^2 * mass R p p ≤ dir R p p := by
  refine core hp le_rfl ?_
  set a : ℝ → ℝ := fun x => ∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩ with ha
  set a' : ℝ → ℝ := fun x => ∫ y in (-(1/2):ℝ)..(1/2), fderiv ℝ p ⟨x, y⟩ 1 with ha'
  have ca : Continuous a := par_cont hp.continuous
  have ca' : Continuous a' := par_cont (pd_cont hp 1)
  have hd : ∀ x, HasDerivAt a (a' x) x := avg_deriv hp
  have hs : ∀ x, a (-x) = a x := fun x => by simp only [ha, he]
  have I : ∀ {f : ℝ → ℝ} (u v : ℝ), Continuous f → IntervalIntegrable f volume u v :=
    fun _ _ h => h.intervalIntegrable _ _
  have hsum : (∫ x in (-1:ℝ)..0, a x) + ∫ x in (0:ℝ)..1, a x = 0 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (I _ _ ca) (I _ _ ca), ← h0, R_xy hp.continuous]
  have hflip : ∫ x in (-1:ℝ)..0, a x = ∫ x in (0:ℝ)..1, a x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) a
    simp only [hs, neg_zero] at this; exact this.symm
  have w1 := wirtinger (a := -1) (b := 0) (by norm_num) hd ca' (by linarith)
  have w2 := wirtinger (a := 0) (b := 1) (by norm_num) hd ca' (by linarith)
  have e1 := intervalIntegral.integral_add_adjacent_intervals (I (-1) 0 (ca.pow 2)) (I 0 1 (ca.pow 2))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (I (-1) 0 (ca'.pow 2)) (I 0 1 (ca'.pow 2))
  simp only [Pi.pow_apply] at e1 e2
  norm_num at w1 w2
  change π^2 * ∫ x in (-1:ℝ)..1, a x ^ 2 ≤ ∫ x in (-1:ℝ)..1, a' x ^ 2
  rw [← e1, ← e2]; linarith

/-- Odd in `y`: constant `π²`. -/
lemma poinc_odd {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p)
    (he : ∀ x y : ℝ, p ⟨x, -y⟩ = -p ⟨x, y⟩) : π^2 * mass R p p ≤ dir R p p := by
  refine core hp le_rfl ?_
  have : ∀ x : ℝ, ∫ y in (-(1/2):ℝ)..(1/2), p ⟨x, y⟩ = 0 := by
    intro x
    have := intervalIntegral.integral_comp_neg (a := -(1/2)) (b := 1/2) fun y => p ⟨x, y⟩
    simp only [he, intervalIntegral.integral_neg, neg_neg] at this
    linarith
  simp only [this]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, intervalIntegral.integral_zero, mul_zero]
  exact intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _

end Neumann
