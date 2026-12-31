import NEUMANN.Sector
import NEUMANN.Wirt
/-! Polar derivatives, derivatives of angular integrals, and one-dimensional angular inequalities. -/
open MeasureTheory Set
open scoped Real
namespace Neumann

section
variable {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)

/-- Radial derivative. -/
noncomputable def Xr (u : ℂ → ℝ) (r t : ℝ) : ℝ := fderiv ℝ u (E r t) (cis t)
/-- Angular derivative divided by `r`. -/
noncomputable def Yr (u : ℂ → ℝ) (r t : ℝ) : ℝ := fderiv ℝ u (E r t) (Complex.I * cis t)

lemma cis_deriv (t : ℝ) : HasDerivAt cis (Complex.I * cis t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t:ℂ) * Complex.I) (1 * Complex.I) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  refine h1.cexp.congr_deriv ?_
  rw [cis]; ring

include hu
lemma W_cont : Continuous fun p : ℝ × ℝ => u (E p.1 p.2) := hu.continuous.comp E_cont
lemma X_cont : Continuous fun p : ℝ × ℝ => Xr u p.1 p.2 :=
  ((hu.continuous_fderiv one_ne_zero).comp E_cont).clm_apply (cis_cont.comp continuous_snd)
lemma Y_cont : Continuous fun p : ℝ × ℝ => Yr u p.1 p.2 :=
  ((hu.continuous_fderiv one_ne_zero).comp E_cont).clm_apply
    (continuous_const.mul (cis_cont.comp continuous_snd))

lemma W_dr (r t : ℝ) : HasDerivAt (fun r => u (E r t)) (Xr u r t) r := by
  have h1 : HasDerivAt (fun r : ℝ => E r t) (cis t) r := by
    simpa [E] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (cis t)
  exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r h1
lemma W_dt (r t : ℝ) : HasDerivAt (fun t => u (E r t)) (r * Yr u r t) t := by
  have h1 : HasDerivAt (fun t : ℝ => E r t) (r • (Complex.I * cis t)) t := by
    simpa [E] using (cis_deriv t).const_mul (r:ℂ)
  refine ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1).congr_deriv ?_
  rw [map_smul, smul_eq_mul]; rfl
omit hu

lemma grad_polar (r t : ℝ) : inner ℝ (gradient u (E r t)) (gradient u (E r t)) = Xr u r t^2 + Yr u r t^2 := by
  have h : ∀ L : ℂ →L[ℝ] ℝ, L (cis t) = Real.cos t * L 1 + Real.sin t * L Complex.I ∧
      L (Complex.I * cis t) = -Real.sin t * L 1 + Real.cos t * L Complex.I := by
    intro L
    have e1 : cis t = Real.cos t • (1:ℂ) + Real.sin t • Complex.I := by
      rw [cis_eq]; apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have e2 : Complex.I * cis t = (-Real.sin t) • (1:ℂ) + Real.cos t • Complex.I := by
      rw [cis_eq]; apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [e2, e1]
    simp only [map_add, map_smul, smul_eq_mul, and_self]
  rw [inner_grad, Xr, Yr, (h _).1, (h _).2]
  have := Real.sin_sq_add_cos_sq t
  linear_combination (-(fderiv ℝ u (E r t) 1)^2 - (fderiv ℝ u (E r t) Complex.I)^2) * this

include hu
lemma dir_S : dir S u u = ∫ r in (0:ℝ)..1, r * ∫ t in (-hh)..hh, (Xr u r t^2 + Yr u r t^2) := by
  rw [dir, S_int ((grad_cont hu).inner (grad_cont hu))]; simp_rw [grad_polar]
lemma mass_S : mass S u u = ∫ r in (0:ℝ)..1, r * ∫ t in (-hh)..hh, u (E r t)^2 := by
  rw [mass, S_int (f := fun z => u z * u z) (hu.continuous.mul hu.continuous)]; simp_rw [← pow_two]
end

/-! Angular integrals as functions of `r`. -/
lemma par_cont {G : ℝ → ℝ → ℝ} (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (a b : ℝ) :
    Continuous fun r => ∫ t in a..b, G r t :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG a b

lemma par_deriv {G G' : ℝ → ℝ → ℝ} (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (hG' : Continuous fun p : ℝ × ℝ => G' p.1 p.2) (hd : ∀ r t, HasDerivAt (fun r => G r t) (G' r t) r)
    (a b r : ℝ) : HasDerivAt (fun r => ∫ t in a..b, G r t) (∫ t in a..b, G' r t) r := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := r-1) (b := r+1)).prod (isCompact_uIcc (a := a) (b := b))
    ).exists_bound_of_continuousOn hG'.continuousOn
  have s : ∀ x, Continuous fun t => G x t := fun x => hG.comp (by fun_prop : Continuous fun t : ℝ => (x, t))
  have s' : ∀ x, Continuous fun t => G' x t := fun x => hG'.comp (by fun_prop : Continuous fun t : ℝ => (x, t))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Icc_mem_nhds (by linarith : r - 1 < r) (by linarith : r < r + 1)) (.of_forall fun x => (s x).aestronglyMeasurable)
    ((s r).intervalIntegrable _ _) (s' r).aestronglyMeasurable (.of_forall fun t ht x hx => ?_)
    intervalIntegrable_const (.of_forall fun t _ x _ => hd x t)).2
  exact hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩

/-! Angular inequalities on `(-b, b)`. -/
section
variable {b : ℝ} (hb : 0 < b) {v v' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x) (hc : Continuous v')
include hb hv hc

lemma ang_odd (ho : ∀ x, v (-x) = -v x) :
    (π/(2*b))^2 * ∫ x in (-b)..b, v x^2 ≤ ∫ x in (-b)..b, v' x^2 := by
  have h0 : ∫ x in (-b)..b, v x = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -b) (b := b) v
    simp only [ho, neg_neg, intervalIntegral.integral_neg] at h; linarith
  have := wirtinger (by linarith : -b < b) hv hc h0
  rwa [show b - -b = 2*b by ring] at this

omit hb hc in
lemma ang_half (he : ∀ x, v (-x) = v x) : (∫ x in (-b)..b, v x) = 2 * ∫ x in (0:ℝ)..b, v x := by
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := b) v
  simp only [he, neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (cv.intervalIntegrable (-b) 0) (cv.intervalIntegrable 0 b), ← h]
  ring

lemma ang_even (he : ∀ x, v (-x) = v x) (h0 : ∫ x in (-b)..b, v x = 0) :
    (π/b)^2 * ∫ x in (-b)..b, v x^2 ≤ ∫ x in (-b)..b, v' x^2 := by
  rw [ang_half hv he] at h0
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have h1 := wirtinger (a := 0) (b := b) hb hv hc (by linarith)
  have h2 := wirtinger (a := -b) (b := 0) (by linarith) hv hc (by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := b) v
    simp only [he, neg_zero] at h; linarith)
  rw [show (0:ℝ) - -b = b by ring] at h2
  rw [sub_zero] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := -b) (b := 0) (c := b) (f := fun x => v x^2)
    ((cv.pow 2).intervalIntegrable _ _) ((cv.pow 2).intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -b) (b := 0) (c := b) (f := fun x => v' x^2)
    ((hc.pow 2).intervalIntegrable _ _) ((hc.pow 2).intervalIntegrable _ _)]
  linarith

lemma ang_edge (he : ∀ x, v (-x) = v x) (h0 : ∫ x in (-b)..b, v x = 0) :
    v b^2 ≤ b/6 * ∫ x in (-b)..b, v' x^2 := by
  rw [ang_half hv he] at h0
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have he' : ∀ x, v' (-x) = -v' x := by
    intro x
    have h1 := (hv (-x)).comp x (hasDerivAt_neg x)
    have h2 : (v ∘ fun x => -x) = v := funext he
    rw [h2] at h1
    have := h1.unique (hv x); linarith
  have hs : (∫ x in (-b)..b, v' x^2) = 2 * ∫ x in (0:ℝ)..b, v' x^2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := b) (fun x => v' x^2)
    simp only [he', neg_zero, neg_sq] at h
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := -b) (b := 0) (c := b) (f := fun x => v' x^2)
      ((hc.pow 2).intervalIntegrable _ _) ((hc.pow 2).intervalIntegrable _ _), ← h]
    ring
  have ip := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (fun x _ => (hasDerivAt_id' x).mul (hv x)) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)] at ip
  simp only [one_mul, zero_mul, sub_zero, Pi.mul_apply] at ip
  have ip' : ∫ x in (0:ℝ)..b, x * v' x = b * v b := by linarith
  set l := 3 * v b / b^2 with hl
  have p : 0 ≤ ∫ x in (0:ℝ)..b, (v' x - l * x)^2 := intervalIntegral.integral_nonneg hb.le fun _ _ => sq_nonneg _
  have e : ∀ x, (v' x - l*x)^2 = v' x^2 - 2*l*(x * v' x) + l^2 * x^2 := fun x => by ring
  simp_rw [e] at p
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, ip'] at p
  rw [hs]
  have : v b^2 = b/3 * (2*l*(b*v b) - l^2*((b^(2+1) - 0^(2+1))/((2:ℕ)+1))) := by
    rw [hl]; field_simp; ring
  rw [this]
  nlinarith
end

lemma nu_sq : 3513/500 ≤ (π/(2*hh))^2 := by
  have h : (3.141592:ℝ) < π := Real.pi_gt_d6
  rw [hh, div_pow, le_div_iff₀ (by norm_num)]
  nlinarith

end Neumann
