import NEUMANN.Rint
/-! Integration by parts on the rectangle for `u(x,y) = A(x) + B(y)`, and the explicit functions. -/
open MeasureTheory Set
open scoped Real
namespace Neumann

lemma ab_deriv {A A' B B' : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (A' x) x) (hB : ∀ x, HasDerivAt B (B' x) x)
    (z : ℂ) : fderiv ℝ (fun z : ℂ => A z.re + B z.im) z 1 = A' z.re ∧
      fderiv ℝ (fun z : ℂ => A z.re + B z.im) z Complex.I = B' z.im := by
  have h1 := (hA z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  have h2 := (hB z.im).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
  have h := (h1.add h2).fderiv
  have e : (fun z : ℂ => A z.re + B z.im) = (A ∘ Complex.re) + (B ∘ Complex.im) := rfl
  rw [e, h]
  constructor <;> simp

lemma green {A A' B B' : ℝ → ℝ} {c : ℝ} (hA : ∀ x, HasDerivAt A (A' x) x)
    (hB : ∀ x, HasDerivAt B (B' x) x) (hA' : ∀ x, HasDerivAt A' (-(c * A x)) x)
    (hB' : ∀ x, HasDerivAt B' (-(c * B x)) x) {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) :
    dir R (fun z => A z.re + B z.im) p - c * mass R (fun z => A z.re + B z.im) p =
      (∫ y in (-(1/2):ℝ)..(1/2), (A' 1 * p ⟨1, y⟩ - A' (-1) * p ⟨-1, y⟩)) +
      ∫ x in (-1:ℝ)..1, (B' (1/2) * p ⟨x, 1/2⟩ - B' (-(1/2)) * p ⟨x, -(1/2)⟩) := by
  have cA : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  have cB : Continuous B := continuous_iff_continuousAt.2 fun x => (hB x).continuousAt
  have cA' : Continuous A' := continuous_iff_continuousAt.2 fun x => (hA' x).continuousAt
  have cB' : Continuous B' := continuous_iff_continuousAt.2 fun x => (hB' x).continuousAt
  have c0 := hp.continuous
  have c1 := pd_cont hp 1
  have c2 := pd_cont hp Complex.I
  have cr := Complex.continuous_re
  have ci := Complex.continuous_im
  have I : ∀ {f : ℂ → ℝ}, Continuous f → IntegrableOn f R := fun h =>
    (h.continuousOn.integrableOn_compact R_bdd.isCompact_closure).mono_set subset_closure
  have f1 : Continuous fun z : ℂ => A' z.re * fderiv ℝ p z 1 + -(c * A z.re) * p z := by fun_prop
  have f2 : Continuous fun z : ℂ => B' z.im * fderiv ℝ p z Complex.I + -(c * B z.im) * p z := by fun_prop
  have g1 : Continuous fun z : ℂ => A' z.re * fderiv ℝ p z 1 + B' z.im * fderiv ℝ p z Complex.I := by fun_prop
  have g2 : Continuous fun z : ℂ => (A z.re + B z.im) * p z := by fun_prop
  have e : dir R (fun z => A z.re + B z.im) p - c * mass R (fun z => A z.re + B z.im) p =
      (∫ z in R, (A' z.re * fderiv ℝ p z 1 + -(c * A z.re) * p z)) +
      ∫ z in R, (B' z.im * fderiv ℝ p z Complex.I + -(c * B z.im) * p z) := by
    rw [dir, mass, ← integral_const_mul, ← integral_add (I f1) (I f2)]
    simp only [inner_grad, (ab_deriv hA hB _).1, (ab_deriv hA hB _).2]
    rw [← integral_sub (I g1) ((I g2).const_mul c)]
    congr 1; ext z; ring
  rw [e, R_yx f1, R_xy f2]
  congr 1
  · refine intervalIntegral.integral_congr fun y _ => ?_
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
      (fun x _ => (hA' x).mul (dx hp x y)) (Continuous.intervalIntegrable
        (((continuous_const.mul cA).neg.mul (cx c0 y)).add (cA'.mul (cx c1 y))) _ _)
    simp only [Pi.mul_apply] at this
    rw [← this]; refine intervalIntegral.integral_congr fun x _ => ?_
    simp only; ring
  · refine intervalIntegral.integral_congr fun x _ => ?_
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(1/2)) (b := 1/2)
      (fun y _ => (hB' y).mul (dy hp x y)) (Continuous.intervalIntegrable
        (((continuous_const.mul cB).neg.mul (cy c0 x)).add (cB'.mul (cy c2 x))) _ _)
    simp only [Pi.mul_apply] at this
    rw [← this]; refine intervalIntegral.integral_congr fun y _ => ?_
    simp only; ring

lemma dsin (a k x : ℝ) : HasDerivAt (fun x => a * Real.sin (k * x)) (a * k * Real.cos (k * x)) x := by
  have h := (((hasDerivAt_id x).const_mul k).sin).const_mul a
  exact h.congr_deriv (by simp; ring)
lemma dcos (a k x : ℝ) : HasDerivAt (fun x => a * Real.cos (k * x)) (-(a * k) * Real.sin (k * x)) x := by
  have h := (((hasDerivAt_id x).const_mul k).cos).const_mul a
  exact h.congr_deriv (by simp; ring)

/-- `sin(πx/2)` satisfies the weak Neumann equation at `π²/4`. -/
lemma sin_weak {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) :
    dir R (fun z => Real.sin (π/2 * z.re)) p = π^2/4 * mass R (fun z => Real.sin (π/2 * z.re)) p := by
  have h := green (A := fun x => 1 * Real.sin (π/2 * x)) (B := fun _ => 0) (B' := fun _ => 0) (c := π^2/4)
    (fun x => dsin 1 (π/2) x) (fun x => hasDerivAt_const x 0)
    (fun x => (dcos (1 * (π/2)) (π/2) x).congr_deriv (by ring))
    (fun x => by simpa using hasDerivAt_const x (0:ℝ)) hp
  simp at h
  linarith

/-- `cos(πx)` satisfies the weak Neumann equation at `π²`. -/
lemma cos_weak {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) :
    dir R (fun z => Real.cos (π * z.re)) p = π^2 * mass R (fun z => Real.cos (π * z.re)) p := by
  have h := green (A := fun x => 1 * Real.cos (π * x)) (B := fun _ => 0) (B' := fun _ => 0) (c := π^2)
    (fun x => dcos 1 π x) (fun x => hasDerivAt_const x 0)
    (fun x => (dsin (-(1 * π)) π x).congr_deriv (by ring))
    (fun x => by simpa using hasDerivAt_const x (0:ℝ)) hp
  simp at h
  linarith

/-- The explicit solution `(2/π)[cos(πx/2) + cos(πy/2)/sin(π/4)]`, with `1/sin(π/4) = √2`. -/
noncomputable def u0 (z : ℂ) : ℝ := 2/π * Real.cos (π/2 * z.re) + 2/π * √2 * Real.cos (π/2 * z.im)

lemma u0_contDiff : ContDiff ℝ 1 u0 := by
  have h1 : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  unfold u0; fun_prop

lemma q1 : Real.sin (π/2 * (1/2)) = √2/2 := by rw [← Real.sin_pi_div_four]; congr 1; ring
lemma q2 : Real.cos (π/2 * (1/2)) = √2/2 := by rw [← Real.cos_pi_div_four]; congr 1; ring

lemma u0_sol : IsSolution R (π^2/4) u0 := by
  refine ⟨u0_contDiff, fun p hp => ?_⟩
  have h := green (c := π^2/4) (fun x => dcos (2/π) (π/2) x) (fun x => dcos (2/π * √2) (π/2) x)
    (fun x => (dsin (-(2/π * (π/2))) (π/2) x).congr_deriv (by ring))
    (fun x => (dsin (-(2/π * √2 * (π/2))) (π/2) x).congr_deriv (by ring)) hp
  have hp0 := Real.pi_ne_zero
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have a1 : -(2/π * (π/2)) * Real.sin (π/2 * 1) = -1 := by rw [mul_one, Real.sin_pi_div_two]; field_simp
  have a2 : -(2/π * (π/2)) * Real.sin (π/2 * (-1)) = 1 := by
    rw [mul_neg, mul_one, Real.sin_neg, Real.sin_pi_div_two]; field_simp
  have a3 : -(2/π * √2 * (π/2)) * Real.sin (π/2 * (1/2)) = -1 := by rw [q1]; field_simp; linarith
  have a4 : -(2/π * √2 * (π/2)) * Real.sin (π/2 * (-(1/2))) = 1 := by
    rw [mul_neg, Real.sin_neg, q1]; field_simp; linarith
  rw [a1, a2, a3, a4] at h
  have c := hp.continuous
  have I1 : ∀ e, IntervalIntegrable (fun y : ℝ => p ⟨e, y⟩) volume (-(1/2)) (1/2) := fun e =>
    (cy c e).intervalIntegrable _ _
  have I2 : ∀ e, IntervalIntegrable (fun x : ℝ => p ⟨x, e⟩) volume (-1) 1 := fun e =>
    (cx c e).intervalIntegrable _ _
  rw [bdry_R c]
  refine Eq.trans h ?_
  rw [intervalIntegral.integral_sub ((I1 _).const_mul _) ((I1 _).const_mul _),
    intervalIntegral.integral_sub ((I2 _).const_mul _) ((I2 _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma int_cos {a : ℝ} : ∫ x in (-a)..a, Real.cos (π/2 * x) = 4/π * Real.sin (π/2 * a) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -a) (b := a)
    (fun x _ => dsin (2/π) (π/2) x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hp0 := Real.pi_ne_zero
  have e : ∀ x, 2/π * (π/2) * Real.cos (π/2 * x) = Real.cos (π/2 * x) := fun x => by field_simp
  simp_rw [e] at h
  rw [h, mul_neg, Real.sin_neg]; ring

lemma u0_bdry : π^2/4 * bdry R u0 = 8 + 2*π := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp0 := Real.pi_ne_zero
  have b1 : ∫ x in (-1:ℝ)..1, Real.cos (π/2 * x) = 4/π := by rw [int_cos, mul_one, Real.sin_pi_div_two, mul_one]
  have b2 : ∫ x in (-(1/2):ℝ)..(1/2), Real.cos (π/2 * x) = 4/π * (√2/2) := by rw [int_cos, q1]
  have J : ∀ (k a b : ℝ), IntervalIntegrable (fun x : ℝ => k * Real.cos (π/2 * x)) volume a b := fun k a b =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [bdry_R u0_contDiff.continuous]
  simp only [u0, mul_neg, Real.cos_neg, mul_one, Real.cos_pi_div_two, q2, mul_zero, zero_add]
  rw [intervalIntegral.integral_add (J _ _ _) (by simp)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, b1, b2, smul_eq_mul]
  field_simp
  linear_combination (8 + 4 * π) * hs

end Neumann
