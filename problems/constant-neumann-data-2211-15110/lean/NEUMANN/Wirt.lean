import Mathlib
/-! Sharp one-dimensional Wirtinger inequalities. -/
open MeasureTheory Set Filter Topology
open scoped Real
namespace Neumann

lemma dirichlet_aux {a b k : ℝ} (hab : a < b) (hk : 0 < k) (hk' : k * (b - a) < π) {G G' : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (G' x) x) (hc : Continuous G') (ha : G a = 0) (hb : G b = 0) :
    k^2 * ∫ x in a..b, G x ^ 2 ≤ ∫ x in a..b, G' x ^ 2 := by
  have cG : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  have hcos : ∀ x ∈ Icc a b, 0 < Real.cos (k * (x - (a+b)/2)) := by
    intro x hx
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hk.le, mul_le_mul_of_nonneg_left hx.2 hk.le]
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun x => k * Real.tan (k * (x - (a+b)/2)) * G x ^ 2)
      (k^2 * (1 + Real.tan (k * (x - (a+b)/2))^2) * G x ^ 2
        + 2 * k * Real.tan (k * (x - (a+b)/2)) * G x * G' x) x := by
    intro x hx
    have h0 := (hcos x hx).ne'
    have h1 : HasDerivAt (fun x : ℝ => k * (x - (a+b)/2)) k x := by
      simpa using ((hasDerivAt_id x).sub_const ((a+b)/2)).const_mul k
    have h2 := (Real.hasDerivAt_tan h0).comp x h1
    have h3 := (h2.const_mul k).mul ((hG x).pow 2)
    refine h3.congr_deriv ?_
    have : 1 / Real.cos (k * (x - (a+b)/2))^2 = 1 + Real.tan (k * (x - (a+b)/2))^2 := by
      rw [← Real.inv_one_add_tan_sq h0, one_div, inv_inv]
    simp only [Function.comp_apply, this, Pi.pow_apply]; push_cast; ring
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (φ := fun x => k^2 * G x^2 - G' x^2)
    hab.le (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    ((by fun_prop : Continuous fun x => k^2 * G x^2 - G' x^2).continuousOn.integrableOn_compact isCompact_Icc)
    (fun x _ => by nlinarith [sq_nonneg (G' x + k * Real.tan (k * (x - (a+b)/2)) * G x)])
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x => k^2 * G x^2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => G' x^2).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h
  simp only [ha, hb] at h
  linarith

lemma dirichlet {a b : ℝ} (hab : a < b) {G G' : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (G' x) x) (hc : Continuous G') (ha : G a = 0) (hb : G b = 0) :
    (π/(b-a))^2 * ∫ x in a..b, G x ^ 2 ≤ ∫ x in a..b, G' x ^ 2 := by
  have h0 : 0 < b - a := sub_pos.2 hab
  have hK : 0 < π/(b-a) := div_pos Real.pi_pos h0
  have ht : Tendsto (fun k : ℝ => k^2 * ∫ x in a..b, G x ^ 2) (𝓝[<] (π/(b-a)))
      (𝓝 ((π/(b-a))^2 * ∫ x in a..b, G x ^ 2)) :=
    ((by fun_prop : Continuous fun k : ℝ => k^2 * ∫ x in a..b, G x ^ 2).tendsto _).mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hK] with k hk
  exact dirichlet_aux hab hk.1 ((lt_div_iff₀ h0).1 hk.2) hG hc ha hb

/-- Sharp Wirtinger inequality for functions of mean zero. -/
lemma wirtinger {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (h0 : ∫ x in a..b, f x = 0) :
    (π/(b-a))^2 * ∫ x in a..b, f x ^ 2 ≤ ∫ x in a..b, f' x ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  set K := (π/(b-a))^2
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x => ∫ t in a..x, f t := ⟨_, rfl⟩
  have dG : ∀ x, HasDerivAt G (f x) x := fun x => by
    rw [hG]; exact intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have cG : Continuous G := continuous_iff_continuousAt.2 fun x => (dG x).continuousAt
  have ga : G a = 0 := by simp [hG]
  have gb : G b = 0 := by simp [hG, h0]
  have h1 := dirichlet hab dG cf ga gb
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (fun x _ => hf x) (fun x _ => dG x)
    (hc.intervalIntegrable _ _) (cf.intervalIntegrable _ _)
  rw [ga, gb] at h2
  have h3 : 0 ≤ ∫ x in a..b, (f' x + K * G x)^2 :=
    intervalIntegral.integral_nonneg hab.le fun x _ => sq_nonneg _
  have e : ∀ x, (f' x + K * G x)^2 = f' x^2 + 2*K*(f' x * G x) + K^2 * G x^2 := fun x => by ring
  simp_rw [e] at h3
  have i1 : IntervalIntegrable (fun x => f' x^2) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 2*K*(f' x * G x)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => K^2 * G x^2) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
  have h4 : ∫ x in a..b, f x ^ 2 = -∫ x in a..b, f' x * G x := by
    simp only [pow_two]; rw [h2]; ring
  have hK : 0 ≤ K := sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_left h1 hK
  rw [h4] at h5 ⊢
  linarith

/-- On an interval of length one, any mean. -/
lemma wirtinger_unit {a b : ℝ} (hab : b - a = 1) {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    π^2 * ((∫ x in a..b, f x ^ 2) - (∫ x in a..b, f x)^2) ≤ ∫ x in a..b, f' x ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  set t := ∫ x in a..b, f x with ht
  have i0 := cf.intervalIntegrable (μ := volume) a b
  have h := wirtinger (a := a) (b := b) (by linarith) (f := fun x => f x - t) (fun x => (hf x).sub_const t) hc (by
    rw [intervalIntegral.integral_sub i0 (by simp), intervalIntegral.integral_const, hab, ← ht]; simp)
  have e : ∀ x, (f x - t)^2 = f x^2 - 2*t*f x + t^2 := fun x => by ring
  simp_rw [e] at h
  rw [intervalIntegral.integral_add (((by fun_prop : Continuous fun x => f x^2).intervalIntegrable _ _).sub (i0.const_mul _)) (by simp),
    intervalIntegral.integral_sub ((by fun_prop : Continuous fun x => f x^2).intervalIntegrable _ _) (i0.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hab, ← ht] at h
  simp only [smul_eq_mul, div_one, one_mul] at h
  linarith

lemma sq_integral_le {a b : ℝ} (hab : b - a = 1) {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ x in a..b, f x)^2 ≤ ∫ x in a..b, f x ^ 2 := by
  set t := ∫ x in a..b, f x with ht
  have i0 := cf.intervalIntegrable (μ := volume) a b
  have h : 0 ≤ ∫ x in a..b, (f x - t)^2 := intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have e : ∀ x, (f x - t)^2 = f x^2 - 2*t*f x + t^2 := fun x => by ring
  simp_rw [e] at h
  rw [intervalIntegral.integral_add (((by fun_prop : Continuous fun x => f x^2).intervalIntegrable _ _).sub (i0.const_mul _)) (by simp),
    intervalIntegral.integral_sub ((by fun_prop : Continuous fun x => f x^2).intervalIntegrable _ _) (i0.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hab, ← ht] at h
  simp only [smul_eq_mul, one_mul] at h
  linarith

end Neumann
