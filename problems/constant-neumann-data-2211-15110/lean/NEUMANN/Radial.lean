import NEUMANN.Cert
/-! One-dimensional inequalities on `(0,1)` with weight `r`. No Bessel functions: the polynomials of
`Cert.lean` serve as sub/supersolutions. -/
open MeasureTheory Set Filter Topology
namespace Neumann

lemma cont_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => (hf x).continuousAt

lemma psi1_cont : Continuous psi1 := cont_of_deriv psi1_deriv
lemma U_cont : Continuous U := cont_of_deriv U_deriv
lemma U1_cont : Continuous U1 := cont_of_deriv U1_deriv
lemma rho_cont : Continuous rho := by unfold rho; fun_prop
lemma pp_cont : Continuous pp := by unfold pp; fun_prop

/-- Radial functions of mean zero: the Rayleigh quotient is at least `73/5`. -/
lemma radial_meanzero {h h' : ℝ → ℝ} (hh : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h')
    (h0 : ∫ r in (0:ℝ)..1, r * h r = 0) :
    0 ≤ ∫ r in (0:ℝ)..1, (r * h' r^2 - 73/5 * (r * h r^2)) := by
  have ch := cont_of_deriv hh
  have ci : Continuous fun r => r * h r := continuous_id.mul ch
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun x => ∫ t in (0:ℝ)..x, t * h t := ⟨_, rfl⟩
  have dH : ∀ x, HasDerivAt H (x * h x) x := fun x => by
    rw [hH]; exact intervalIntegral.integral_hasDerivAt_right (ci.intervalIntegrable _ _)
      (ci.stronglyMeasurableAtFilter _ _) ci.continuousAt
  have cH := cont_of_deriv dH
  have H0 : H 0 = 0 := by simp [hH]
  have H1 : H 1 = 0 := by simp [hH, h0]
  let S : ℝ → ℝ := fun r => H r / r
  have hS0 : S 0 = 0 := by simp [S]
  have cS : ContinuousAt S 0 := by
    have := (dH 0).tendsto_slope
    rw [continuousAt_iff_punctured_nhds, hS0]
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp [slope_def_field, H0, S]
  let Φ : ℝ → ℝ := fun r => -(146/5) * (h r * H r) + 146/5 * (psi1 (r^2) / pp (r^2) * S r^2)
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := Φ)
    (g' := fun r => -(146/5) * (h' r * H r + h r * (r * h r)) + 73/5 *
      ((2 * (psi2 (r^2) * (2*r) * psi (r^2) - psi1 (r^2) * (psi1 (r^2) * (2*r))) / psi (r^2)^2) * H r^2 +
        2 * psi1 (r^2) / psi (r^2) * (2 * H r * (r * h r))))
    (φ := fun r => r * h' r^2 - 73/5 * (r * h r^2)) zero_le_one ?_ ?_ ?_ ?_
  · have e0 : Φ 0 = 0 := by simp [Φ, H0, hS0]
    have e1 : Φ 1 = 0 := by simp [Φ, H1, S]
    rw [e0, e1, sub_zero] at key; exact key
  · intro r hr
    have hp := (pp_pos (sq_nonneg r) (pow_le_one₀ hr.1 hr.2)).ne'
    have cSr : ContinuousAt S r := by
      rcases eq_or_ne r 0 with rfl | h
      · exact cS
      · exact cH.continuousAt.div continuousAt_id h
    have c1 : ContinuousAt (fun r => psi1 (r^2)) r := (psi1_cont.comp (continuous_pow 2)).continuousAt
    have c2 : ContinuousAt (fun r => pp (r^2)) r := (pp_cont.comp (continuous_pow 2)).continuousAt
    exact ((continuousAt_const.mul (ch.continuousAt.mul cH.continuousAt)).add
      (continuousAt_const.mul ((c1.div c2 hp).mul (cSr.pow 2)))).continuousWithinAt
  · intro r hr
    have hp := pp_pos (sq_nonneg r) (pow_le_one₀ hr.1.le hr.2.le)
    have hq : 0 < psi (r^2) := by rw [psi_pp]; exact mul_pos (pow_pos hr.1 2) hp
    have d2 : HasDerivAt (fun r : ℝ => r^2) (2*r) r := by simpa using hasDerivAt_pow 2 r
    have a1 := (psi1_deriv (r^2)).comp r d2
    have a2 := (psi_deriv (r^2)).comp r d2
    have a3 := ((a1.const_mul 2).div a2 hq.ne').mul ((dH r).pow 2)
    have a4 := (((hh r).mul (dH r)).const_mul (-(146/5))).add (a3.const_mul (73/5))
    refine HasDerivAt.hasDerivWithinAt (((a4.congr_deriv ?_)).congr_of_eventuallyEq ?_)
    · simp only [Function.comp_apply, Pi.pow_apply, Pi.div_apply]; push_cast; ring
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      have hp' := (pp_pos (sq_nonneg x) (pow_le_one₀ hx.1.le hx.2.le)).ne'
      have hx0 := hx.1.ne'
      simp only [Φ, S, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply, psi_pp]
      field_simp; ring
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · intro r hr
    have hp := pp_pos (sq_nonneg r) (pow_le_one₀ hr.1.le hr.2.le)
    have hq : 0 < psi (r^2) := by rw [psi_pp]; exact mul_pos (pow_pos hr.1 2) hp
    have ho := psi_cert (sq_nonneg r) (pow_le_one₀ hr.1.le hr.2.le)
    have hr0 := hr.1
    set a := psi1 (r^2)
    set b := psi2 (r^2)
    set p := psi (r^2)
    have e : r * h' r^2 - 73/5 * (r * h r^2) - (-(146/5) * (h' r * H r + h r * (r * h r)) + 73/5 *
      ((2 * (b * (2*r) * p - a * (a * (2*r))) / p^2) * H r^2 + 2 * a / p * (2 * H r * (r * h r)))) =
      r * (h' r + 73/5 * H r / r)^2 + 73/5 * (r * (h r - 2*a/p * H r)^2) +
        73/5 * (-(4*r^2*b + 73/5*p)) * H r^2 / (r * p) := by
      field_simp; ring
    have : 0 ≤ 73/5 * (-(4*r^2*b + 73/5*p)) * H r^2 / (r * p) := by
      refine div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
    have t2 : 0 ≤ r * (h' r + 73/5 * H r / r)^2 + 73/5 * (r * (h r - 2*a/p * H r)^2) := by positivity
    linarith

/-- Lower bound for the radial part of the functional at `c = 29/2`. -/
lemma radial_lower {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (h0 : ∫ r in (0:ℝ)..1, r * f r = 0) :
    -G0 ≤ (∫ r in (0:ℝ)..1, (r * f' r^2 - 29/2*(r * f r^2) + 27/8 * f r)) + 2 * f 1 := by
  have cf := cont_of_deriv hf
  have cU := U_cont
  have cU1 := U1_cont
  have cr := rho_cont
  have m : ∫ r in (0:ℝ)..1, r * (f r - U r) = 0 := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), h0, U_mean, sub_zero]
  have k := radial_meanzero (h := fun r => f r - U r) (h' := fun r => f' r - U1 r)
    (fun r => (hf r).sub (U_deriv r)) (hc.sub cU1) m
  have d : ∀ r, HasDerivAt (fun r => 2 * (r * U1 r * (f r - U r)))
      (2 * ((1 * U1 r + r * U2 r) * (f r - U r) + r * U1 r * (f' r - U1 r))) r := fun r =>
    (((hasDerivAt_id' r).mul (U1_deriv r)).mul ((hf r).sub (U_deriv r))).const_mul 2
  have cU2 : Continuous U2 := by unfold U2; fun_prop
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => d r)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have uv := U_value
  -- pointwise comparison, then integrate
  have p : ∀ r ∈ Icc (0:ℝ) 1,
      (r * (f' r - U1 r)^2 - 73/5 * (r * (f r - U r)^2)) +
      2 * ((1 * U1 r + r * U2 r) * (f r - U r) + r * U1 r * (f' r - U1 r)) +
      (r * U1 r^2 - 29/2*(r*U r^2) + 27/8*U r - 10*(r*rho r^2)) + 43/4 * (r * (f r - U r)) ≤
      r * f' r^2 - 29/2*(r * f r^2) + 27/8 * f r := by
    intro r hr
    have o := U_ode r
    have s : 0 ≤ r * ((f r - U r) - 10 * rho r)^2 := mul_nonneg hr.1 (sq_nonneg _)
    have o' : r * U2 r = r * (-(43/8) + rho r) + 27/16 - 29/2*(r * U r) - U1 r := by
      rw [show -(43/8:ℝ) = (-43/8) by norm_num]; linarith
    rw [o']; nlinarith [s]
  have i := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one (α := ℝ))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) p
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul (43/4),
    m, ft, U1_one] at i
  linarith

end Neumann
