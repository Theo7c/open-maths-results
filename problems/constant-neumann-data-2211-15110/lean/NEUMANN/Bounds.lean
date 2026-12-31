import NEUMANN.Fiber
import NEUMANN.Radial
/-! The two lower bounds on the sector: odd functions, and the functional on even functions. -/
open MeasureTheory Set
open scoped Real
namespace Neumann

/-- `∫ (s f - k g)²`, expanded. -/
lemma sq_exp {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (a b s k : ℝ) :
    ∫ t in a..b, (s * f t - k * g t)^2 = s^2 * (∫ t in a..b, f t^2) - 2*s*k*(∫ t in a..b, g t * f t) +
      k^2 * ∫ t in a..b, g t^2 := by
  have e : ∀ t, (s * f t - k * g t)^2 = s^2 * f t^2 - 2*s*k*(g t * f t) + k^2 * g t^2 := fun t => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

section
variable {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
include hu

lemma Wt_cont (r : ℝ) : Continuous fun t => u (E r t) :=
  (W_cont hu).comp (by fun_prop : Continuous fun t : ℝ => (r, t))
lemma Yt_cont (r : ℝ) : Continuous fun t => Yr u r t :=
  (Y_cont hu).comp (by fun_prop : Continuous fun t : ℝ => (r, t))
lemma Xt_cont (r : ℝ) : Continuous fun t => Xr u r t :=
  (X_cont hu).comp (by fun_prop : Continuous fun t : ℝ => (r, t))
lemma A_cont : Continuous fun r => ∫ t in (-hh)..hh, u (E r t)^2 := par_cont ((W_cont hu).pow 2) _ _
lemma B_cont : Continuous fun r => ∫ t in (-hh)..hh, u (E r t) * Xr u r t :=
  par_cont ((W_cont hu).mul (X_cont hu)) _ _
lemma C_cont : Continuous fun r => ∫ t in (-hh)..hh, Xr u r t^2 := par_cont ((X_cont hu).pow 2) _ _
lemma D_cont : Continuous fun r => ∫ t in (-hh)..hh, Yr u r t^2 := par_cont ((Y_cont hu).pow 2) _ _

lemma CD_split (r : ℝ) : ∫ t in (-hh)..hh, (Xr u r t^2 + Yr u r t^2) =
    (∫ t in (-hh)..hh, Xr u r t^2) + ∫ t in (-hh)..hh, Yr u r t^2 :=
  intervalIntegral.integral_add (((Xt_cont hu r).pow 2).intervalIntegrable _ _)
    (((Yt_cont hu r).pow 2).intervalIntegrable _ _)

omit hu in
lemma YD (r : ℝ) : ∫ t in (-hh)..hh, (r * Yr u r t)^2 = r^2 * ∫ t in (-hh)..hh, Yr u r t^2 := by
  simp_rw [mul_pow]; rw [intervalIntegral.integral_const_mul]

/-- The expanded square `∫ (s X - k W)² ≥ 0`. -/
lemma CS (r s k : ℝ) : 0 ≤ s^2 * (∫ t in (-hh)..hh, Xr u r t^2) - 2*s*k*(∫ t in (-hh)..hh, u (E r t) * Xr u r t)
    + k^2 * ∫ t in (-hh)..hh, u (E r t)^2 := by
  rw [← sq_exp (Xt_cont hu r) (Wt_cont hu r)]
  exact intervalIntegral.integral_nonneg (by linarith [hh_pos]) fun _ _ => sq_nonneg _

/-- **Odd functions.** The Rayleigh quotient of a function odd in the axis is at least `361/25 = 14.44`. -/
theorem odd_lower (ho : ∀ z, u (Complex.conjLIE z) = -u z) : 361/25 * mass S u u ≤ dir S u u := by
  have cA := A_cont hu
  have cB := B_cont hu
  have cC := C_cont hu
  have cD := D_cont hu
  have oW : ∀ r t, u (E r (-t)) = -u (E r t) := fun r t => by rw [← conj_E, ho]
  rw [dir_S hu, mass_S hu]
  simp_rw [CD_split hu]
  set A := fun r => ∫ t in (-hh)..hh, u (E r t)^2 with hA
  set B := fun r => ∫ t in (-hh)..hh, u (E r t) * Xr u r t with hB
  set C := fun r => ∫ t in (-hh)..hh, Xr u r t^2 with hC
  set D := fun r => ∫ t in (-hh)..hh, Yr u r t^2 with hD
  have A0 : ∀ r, 0 ≤ A r := fun r =>
    intervalIntegral.integral_nonneg (by linarith [hh_pos]) fun _ _ => sq_nonneg _
  have dA : ∀ r, HasDerivAt A (2 * B r) r := fun r => by
    have := par_deriv (G := fun r t => u (E r t)^2) (G' := fun r t => 2 * (u (E r t) * Xr u r t))
      ((W_cont hu).pow 2) (continuous_const.mul ((W_cont hu).mul (X_cont hu)))
      (fun r t => ((W_dr hu r t).pow 2).congr_deriv (by simp; ring)) (-hh) hh r
    rwa [intervalIntegral.integral_const_mul] at this
  have hAD : ∀ r, 3513/500 * A r ≤ r^2 * D r := fun r => by
    have h := ang_odd hh_pos (W_dt hu r) (continuous_const.mul (Yt_cont hu r)) (oW r)
    rw [YD] at h
    exact (mul_le_mul_of_nonneg_right nu_sq (A0 r)).trans h
  have cq : Continuous qo := cont_of_deriv qo_deriv
  have cq' : Continuous qo' := by unfold qo'; fun_prop
  have z0 : A 0 = 0 := by
    have : ∀ t, u (E 0 t) = 0 := fun t => by
      have h := oW 0 t
      have e : E 0 (-t) = E 0 t := by simp [E]
      rw [e] at h; linarith
    simp [hA, this]
  have dΦ : ∀ r, HasDerivAt (fun r => qo (r^2) * A r) (qo' (r^2) * (2*r) * A r + qo (r^2) * (2 * B r)) r := fun r => by
    have d2 : HasDerivAt (fun r : ℝ => r^2) (2*r) r := by simpa using hasDerivAt_pow 2 r
    exact ((qo_deriv (r^2)).comp r d2).mul (dA r)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => dΦ r)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [z0] at ft
  have p : ∀ r ∈ Ioo (0:ℝ) 1, qo' (r^2) * (2*r) * A r + qo (r^2) * (2 * B r) ≤
      r * (C r + D r) - 361/25 * (r * A r) := by
    intro r hr
    have c := qo_cert (sq_nonneg r) (pow_le_one₀ hr.1.le hr.2.le)
    have s := CS hu r r (qo (r^2))
    change 0 ≤ r^2 * C r - 2*r*qo (r^2) * B r + qo (r^2)^2 * A r at s
    have k1 := mul_le_mul_of_nonneg_right c (A0 r)
    have k2 := hAD r
    have : 0 ≤ r * (r * (C r + D r) - 361/25 * (r * A r) - (qo' (r^2) * (2*r) * A r + qo (r^2) * (2 * B r))) := by
      nlinarith
    have := (mul_nonneg_iff_of_pos_left hr.1).1 this
    linarith
  have i := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (zero_le_one (α := ℝ))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) p
  rw [ft, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at i
  have := mul_nonneg qo_one (A0 1)
  simp only [one_pow, mul_zero, sub_zero] at i
  linarith

end

/-- Pointwise bound for the non-radial part: `M` is the squared deviation from the mean, `e` the edge value. -/
lemma nonradial {r D M e : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hM : 3513/125 * M ≤ r^2 * D)
    (he : e^2 ≤ 8/81 * (r^2 * D)) :
    -(32/81) * (r + 3625/7026*r^3 + (3625/7026)^2/(1-3625/7026)*r^5) ≤ r * D - 29/2 * (r * M) + 4 * e := by
  obtain ⟨h0, h1⟩ := hr
  rcases h0.eq_or_lt with rfl | h0
  · have : e = 0 := by
      have : e^2 ≤ 0 := by simpa using he
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg e))
    simp [this]
  have hx1 : r^2 ≤ 1 := pow_le_one₀ h0.le h1
  set x := 3625/7026 * r^2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hk : 0 < 1 - x := by rw [hx]; linarith
  have a1 : r * D - 29/2 * (r * M) ≥ r * D * (1 - x) := by
    have := mul_le_mul_of_nonneg_left hM h0.le
    rw [hx]; nlinarith
  have a2 : 81/8 * e^2 * (1-x) / r ≤ r * D * (1 - x) := by
    rw [div_le_iff₀ h0]
    have := mul_le_mul_of_nonneg_right he hk.le
    nlinarith
  have a3 : -(32/81) * (r / (1-x)) ≤ 81/8 * e^2 * (1-x) / r + 4 * e := by
    have e1 : 81/8 * e^2 * (1-x) / r + 4 * e - -(32/81) * (r / (1-x)) =
        81/8 * ((1-x)/r) * (e + 16/81 * (r/(1-x)))^2 := by field_simp; ring
    have : 0 ≤ 81/8 * ((1-x)/r) * (e + 16/81 * (r/(1-x)))^2 := by positivity
    linarith
  have a4 : r / (1-x) ≤ r + 3625/7026*r^3 + (3625/7026)^2/(1-3625/7026)*r^5 := by
    have e1 : 1/(1-x) = 1 + x + x^2/(1-x) := by field_simp; ring
    have e2 : x^2/(1-x) ≤ x^2/(1-3625/7026) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by rw [hx]; linarith)
    have e3 : r + 3625/7026*r^3 + (3625/7026)^2/(1-3625/7026)*r^5 = r * (1 + x + x^2/(1-3625/7026)) := by
      rw [hx]; ring
    rw [e3, div_eq_mul_one_div, e1]
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  linarith

/-- **Even functions of mean zero.** The functional defining `g(29/2)` is at least `-P²/(A · 29/2)`. -/
theorem even_lower {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hs : ∀ z, u (Complex.conjLIE z) = u z)
    (h0 : ∫ z in S, u z = 0) :
    0 ≤ (86/27)^2/(16/27) + 29/2 * (dir S u u - 29/2 * mass S u u + 2 * bdry S u) := by
  have cA := A_cont hu
  have cC := C_cont hu
  have cD := D_cont hu
  have eW : ∀ r t, u (E r (-t)) = u (E r t) := fun r t => by rw [← conj_E, hs]
  have cW1 : Continuous fun r => ∫ t in (-hh)..hh, u (E r t) := par_cont (W_cont hu) _ _
  have cX1 : Continuous fun r => ∫ t in (-hh)..hh, Xr u r t := par_cont (X_cont hu) _ _
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun r => 27/32 * ∫ t in (-hh)..hh, u (E r t) := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ → ℝ, f' = fun r => 27/32 * ∫ t in (-hh)..hh, Xr u r t := ⟨_, rfl⟩
  have df : ∀ r, HasDerivAt f (f' r) r := fun r => by
    rw [hf, hf']; exact (par_deriv (W_cont hu) (X_cont hu) (W_dr hu) _ _ r).const_mul _
  have cf := cont_of_deriv df
  have cf' : Continuous f' := by rw [hf']; exact continuous_const.mul cX1
  have m0 : ∫ r in (0:ℝ)..1, r * f r = 0 := by
    rw [S_int hu.continuous] at h0
    have : ∀ r, r * f r = 27/32 * (r * ∫ t in (-hh)..hh, u (E r t)) := fun r => by rw [hf]; ring
    simp_rw [this]; rw [intervalIntegral.integral_const_mul, h0, mul_zero]
  have rad := radial_lower df cf' m0
  have edge : Continuous fun r => u (E r hh) :=
    (W_cont hu).comp (by fun_prop : Continuous fun r : ℝ => (r, hh))
  have bd : bdry S u = 32/27 * f 1 + 2 * ∫ r in (0:ℝ)..1, u (E r hh) := by
    have : ∀ t, u (cis t) = u (E 1 t) := fun t => by simp [E]
    rw [bdry_S hu.continuous]; simp_rw [eW, this]; rw [hf]; ring
  rw [dir_S hu, mass_S hu, bd]
  simp_rw [CD_split hu]
  set A := fun r => ∫ t in (-hh)..hh, u (E r t)^2 with hA
  set C := fun r => ∫ t in (-hh)..hh, Xr u r t^2 with hC
  set D := fun r => ∫ t in (-hh)..hh, Yr u r t^2 with hD
  have two : hh - -hh = 32/27 := by norm_num [hh]
  have p : ∀ r ∈ Icc (0:ℝ) 1, 32/27 * (r * f' r^2 - 29/2*(r * f r^2) + 27/8 * f r) +
      -(32/81) * (r + 3625/7026*r^3 + (3625/7026)^2/(1-3625/7026)*r^5) ≤
      r * (C r + D r) - 29/2 * (r * A r) + 4 * u (E r hh) := by
    intro r hr
    have i1 : ∫ t in (-hh)..hh, u (E r t) = 32/27 * f r := by rw [hf]; ring
    have i2 : ∫ t in (-hh)..hh, Xr u r t = 32/27 * f' r := by rw [hf']; ring
    have s1 : 32/27 * f' r^2 ≤ C r := by
      have h := sq_exp (Xt_cont hu r) (continuous_const (y := (1:ℝ))) (-hh) hh 1 (f' r)
      have h' : 0 ≤ ∫ t in (-hh)..hh, (1 * Xr u r t - f' r * 1)^2 :=
        intervalIntegral.integral_nonneg (by linarith [hh_pos]) fun _ _ => sq_nonneg _
      rw [h] at h'
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, i2, two] at h'
      change 0 ≤ C r - _ + _ at h'
      linarith
    have s2 : ∫ t in (-hh)..hh, (u (E r t) - f r)^2 = A r - 32/27 * f r^2 := by
      have h := sq_exp (Wt_cont hu r) (continuous_const (y := (1:ℝ))) (-hh) hh 1 (f r)
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, i1, two] at h
      rw [h]; change A r - _ + _ = _; ring
    have dv : ∀ t, HasDerivAt (fun t => u (E r t) - f r) (r * Yr u r t) t := fun t => (W_dt hu r t).sub_const _
    have cv : Continuous fun t => r * Yr u r t := continuous_const.mul (Yt_cont hu r)
    have ev' : ∀ t, u (E r (-t)) - f r = u (E r t) - f r := fun t => by rw [eW]
    have z : ∫ t in (-hh)..hh, (u (E r t) - f r) = 0 := by
      rw [intervalIntegral.integral_sub ((Wt_cont hu r).intervalIntegrable _ _) intervalIntegrable_const,
        i1, intervalIntegral.integral_const, two, smul_eq_mul, sub_self]
    have h1 := ang_even hh_pos dv cv ev' z
    have h2 := ang_edge hh_pos dv cv ev' z
    rw [YD, s2] at h1
    rw [YD] at h2
    have M0 : 0 ≤ A r - 32/27 * f r^2 := by
      rw [← s2]; exact intervalIntegral.integral_nonneg (by linarith [hh_pos]) fun _ _ => sq_nonneg _
    have n2 : 3513/125 ≤ (π/hh)^2 := by
      have := nu_sq
      have e : (π/hh)^2 = 4 * (π/(2*hh))^2 := by have := hh_pos.ne'; field_simp; ring
      rw [e]; linarith
    have h1' := (mul_le_mul_of_nonneg_right n2 M0).trans h1
    have h2' : (u (E r hh) - f r)^2 ≤ 8/81 * (r^2 * D r) := by
      refine h2.trans (le_of_eq ?_); norm_num [hh, hD]
    have nr := nonradial hr h1' h2'
    have := mul_le_mul_of_nonneg_left s1 hr.1
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun r => u (E r hh) := ⟨_, rfl⟩
  have ew : ∀ r, u (E r hh) = w r := fun r => by rw [hw]
  rw [← hw] at edge
  simp only [ew] at p ⊢
  have i := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one (α := ℝ))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) p
  have q : ∫ r in (0:ℝ)..1, (r + 3625/7026*r^3 + (3625/7026)^2/(1-3625/7026)*r^5) =
      1/2 + 3625/7026/4 + (3625/7026)^2/(1-3625/7026)/6 := by
    have : ∀ r : ℝ, r + 3625/7026*r^3 + (3625/7026)^2/(1-3625/7026)*r^5 =
      ev [0, 1, 0, 3625/7026, 0, (3625/7026)^2/(1-3625/7026)] r := fun r => by simp only [ev]; ring
    simp_rw [this]; rw [int_ev]; norm_num [mom]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul (-(32/81)), q] at i
  generalize (∫ r in (0:ℝ)..1, (r * f' r^2 - 29/2*(r * f r^2) + 27/8 * f r)) = I at i rad
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (29/2), intervalIntegral.integral_const_mul 4] at i
  have fin := final_num
  change 0 ≤ (86/27:ℝ)^2/(16/27) + 29/2 * ((∫ r in (0:ℝ)..1, r * (C r + D r)) - 29/2 * (∫ r in (0:ℝ)..1, r * A r) +
    2 * (32/27 * f 1 + 2 * ∫ r in (0:ℝ)..1, w r))
  norm_num at i fin ⊢
  linarith

end Neumann
