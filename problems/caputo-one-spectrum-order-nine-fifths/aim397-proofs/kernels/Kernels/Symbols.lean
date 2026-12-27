import Kernels.Defs

/-! The symbols `N_A`, `N_B`: convergence and analyticity for `Re s > -4/5`, reality, conjugation,
the eigenvalue relations (1.3) and the Laplace representations (1.4). -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

open AIM397.NonrealZero

/-- What is used of the two densities `a` and `b`. -/
structure Dens (κ : ℝ → ℝ) : Prop where
  cont : ContinuousOn κ (Ioi 0)
  nonneg : ∀ r, 0 < r → 0 ≤ κ r
  int : IntegrableOn κ (Ioi 0)
  large : ∀ r, 1 ≤ r → κ r ≤ 3 * r ^ (-(9 / 5) : ℝ)

/-- `∫_0^∞ κ(r) (1+r)^{-s} dr`. -/
noncomputable def Sym (κ : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (κ r : ℂ) * (1 + (r : ℂ)) ^ (-s)

lemma N_A_eq : N_A = Sym a := rfl
lemma N_B_eq : N_B = Sym b := rfl

lemma dens_b : Dens b where
  cont := b_continuousOn
  nonneg r hr := b_nonneg hr.le
  int := b_integrable
  large r hr := (b_le_large (by linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) (by norm_num))

lemma a_eq {r : ℝ} (hr : 0 < r) : a r = r ^ 2 * b r := by
  rw [a, b, ← mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]; norm_num

lemma a_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ a r :=
  div_nonneg (Real.rpow_nonneg hr _) (d_pos hr).le

lemma a_le_small {r : ℝ} (hr : 0 ≤ r) : a r ≤ 3 * r ^ (9 / 5 : ℝ) := by
  rw [a, div_le_iff₀ (d_pos hr), alpha]
  nlinarith [d_ge_one hr, Real.rpow_nonneg hr (9 / 5 : ℝ)]

lemma a_le_large {r : ℝ} (hr : 0 < r) : a r ≤ 3 * r ^ (-(9 / 5) : ℝ) := by
  rw [a, div_le_iff₀ (d_pos hr.le), alpha]
  have h : r ^ (9 / 5 : ℝ) = r ^ (-(9 / 5) : ℝ) * r ^ (18 / 5 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left (d_ge_pow hr.le) (Real.rpow_nonneg hr.le (-(9 / 5) : ℝ))]

lemma a_continuousOn : ContinuousOn a (Ioi 0) := by
  refine ContinuousOn.div (fun r hr => ?_) d_continuousOn (fun r hr => (d_pos (le_of_lt hr)).ne')
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).continuousWithinAt

lemma a_integrable : IntegrableOn a (Ioi 0) := by
  have hm : ∀ s ⊆ Ioi (0 : ℝ), MeasurableSet s → AEStronglyMeasurable a (volume.restrict s) :=
    fun s hs h => (a_continuousOn.mono hs).aestronglyMeasurable h
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · refine Integrable.mono' (g := fun _ => 3) (integrable_const _)
      (hm _ (fun x hx => hx.1) measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    rw [Real.norm_of_nonneg (a_nonneg hr.1.le)]
    have := Real.rpow_le_one hr.1.le hr.2 (by norm_num : (0 : ℝ) ≤ 9 / 5)
    linarith [a_le_small hr.1.le]
  · refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(9 / 5) : ℝ) < -1) one_pos).const_mul 3)
      (hm _ (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hr : 0 < r := lt_trans one_pos hr
    rw [Real.norm_of_nonneg (a_nonneg hr.le)]
    exact a_le_large hr

lemma dens_a : Dens a where
  cont := a_continuousOn
  nonneg r hr := a_nonneg hr.le
  int := a_integrable
  large r hr := a_le_large (by linarith)

section General

variable {κ : ℝ → ℝ} (hκ : Dens κ)
include hκ

lemma weight_integrable {t : ℝ} (ht : -(4 / 5) < t) :
    IntegrableOn (fun r => κ r * (1 + r) ^ (-t)) (Ioi 0) := by
  have hc : ContinuousOn (fun r => κ r * (1 + r) ^ (-t)) (Ioi 0) := by
    refine hκ.cont.mul fun r hr => ?_
    have hr : (0 : ℝ) < r := hr
    exact (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith))).continuousWithinAt
  have hm : ∀ s ⊆ Ioi (0 : ℝ), MeasurableSet s →
      AEStronglyMeasurable (fun r => κ r * (1 + r) ^ (-t)) (volume.restrict s) :=
    fun s hs h => (hc.mono hs).aestronglyMeasurable h
  have h2 : (0 : ℝ) < 2 ^ |t| := by positivity
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · refine Integrable.mono' ((hκ.int.mono_set Ioc_subset_Ioi_self).const_mul (2 ^ |t|))
      (hm _ (fun x hx => hx.1) measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    have h0 := hκ.nonneg r hr.1
    have h1 : 0 < 1 + r := by linarith [hr.1]
    rw [Real.norm_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ h0
    calc (1 + r) ^ (-t) ≤ (1 + r) ^ |t| :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hr.1]) (neg_le_abs t)
      _ ≤ _ := Real.rpow_le_rpow h1.le (by linarith [hr.2]) (abs_nonneg _)
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -(9 / 5) + -t < -1)
      one_pos).const_mul (3 * 2 ^ |t|)) (hm _ (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    have hr1 : (1 : ℝ) < r := hr
    have hr : 0 < r := by linarith
    have h0 := hκ.nonneg r hr
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add hr]
    have h3 : (1 + r) ^ (-t) ≤ 2 ^ |t| * r ^ (-t) := by
      rcases le_total 0 t with h | h
      · calc (1 + r) ^ (-t) ≤ r ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith)
          _ ≤ _ := le_mul_of_one_le_left (by positivity)
              (Real.one_le_rpow (by norm_num) (abs_nonneg _))
      · rw [abs_of_nonpos h, ← Real.mul_rpow (by norm_num) hr.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc κ r * (1 + r) ^ (-t) ≤ (3 * r ^ (-(9 / 5) : ℝ)) * (2 ^ |t| * r ^ (-t)) :=
          mul_le_mul (hκ.large r hr1.le) h3 (by positivity) (by positivity)
      _ = _ := by ring

lemma sym_norm {r : ℝ} (hr : 0 < r) (s : ℂ) :
    ‖(κ r : ℂ) * (1 + (r : ℂ)) ^ (-s)‖ = κ r * (1 + r) ^ (-s.re) := by
  rw [one_add_cpow r, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.norm_real, Real.norm_of_nonneg (hκ.nonneg r hr), Complex.neg_re]

lemma sym_meas (s : ℂ) :
    AEStronglyMeasurable (fun r : ℝ => (κ r : ℂ) * (1 + (r : ℂ)) ^ (-s))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine (Complex.continuous_ofReal.comp_continuousOn hκ.cont).mul fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  refine ContinuousAt.continuousWithinAt (ContinuousAt.cpow (by fun_prop) (by fun_prop) (Or.inl ?_))
  simp; linarith

lemma sym_integrable {s : ℂ} (hs : -(4 / 5) < s.re) :
    IntegrableOn (fun r : ℝ => (κ r : ℂ) * (1 + (r : ℂ)) ^ (-s)) (Ioi 0) := by
  refine Integrable.mono' (weight_integrable hκ hs) (sym_meas hκ s) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr => (sym_norm hκ hr s).le

lemma sym_differentiableAt {s : ℂ} (hs : -(4 / 5) < s.re) : DifferentiableAt ℂ (Sym κ) s := by
  obtain ⟨t', h1, h2⟩ := exists_between hs
  obtain ⟨t, h3, h4⟩ := exists_between h1
  have hU : {w : ℂ | t' < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2
  have hlog : ContinuousOn (fun r : ℝ => (-(Real.log (1 + r)) : ℂ)) (Ioi 0) := by
    intro r hr
    have hr : (0 : ℝ) < r := hr
    refine (ContinuousAt.neg (Complex.continuous_ofReal.continuousAt.comp ?_)).continuousWithinAt
    exact ContinuousAt.log (by fun_prop) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (w : ℂ) (r : ℝ) =>
      (-(Real.log (1 + r)) : ℂ) * ((κ r : ℂ) * (1 + (r : ℂ)) ^ (-w)))
    (bound := fun r => 1 / (t' - t) * (κ r * (1 + r) ^ (-t)))
    hU (Eventually.of_forall (sym_meas hκ)) (sym_integrable hκ hs)
    ((hlog.aestronglyMeasurable measurableSet_Ioi).mul (sym_meas hκ s))
    ?_ ((weight_integrable hκ h3).const_mul _) ?_).2.differentiableAt
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr w hw => ?_
    have hr : (0 : ℝ) < r := hr
    have hw : t' < w.re := hw
    have hl0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
    have hl : Real.log (1 + r) ≤ (1 + r) ^ (t' - t) / (t' - t) :=
      Real.log_le_rpow_div (by linarith) (by linarith)
    have h0 := hκ.nonneg r hr
    have hp : 0 < 1 + r := by linarith
    have ht : 0 < t' - t := by linarith
    rw [norm_mul, sym_norm hκ hr, norm_neg, Complex.norm_real, Real.norm_of_nonneg hl0]
    have e : (1 + r) ^ (-t) = (1 + r) ^ (t' - t) * (1 + r) ^ (-t') := by
      rw [← Real.rpow_add hp]; ring_nf
    rw [e]
    calc _ ≤ (1 + r) ^ (t' - t) / (t' - t) * (κ r * (1 + r) ^ (-t')) := by
          refine mul_le_mul hl (mul_le_mul_of_nonneg_left ?_ h0) (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := by ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr w _ => ?_
    have hr : (0 : ℝ) < r := hr
    have h0 : (1 + (r : ℂ)) ≠ 0 := by
      have : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      simpa using this
    have hl : Complex.log (1 + (r : ℂ)) = (Real.log (1 + r) : ℂ) := by
      rw [Complex.ofReal_log (by linarith)]; push_cast; rfl
    have h := (((hasDerivAt_id w).neg).const_cpow (c := 1 + (r : ℂ)) (Or.inl h0)).const_mul (κ r : ℂ)
    refine h.congr_deriv ?_
    rw [hl]; simp; ring

omit hκ in
lemma sym_ofReal (s : ℝ) :
    Sym κ s = ((∫ r in Ioi (0 : ℝ), κ r * (1 + r) ^ (-s) : ℝ) : ℂ) := by
  rw [Sym, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  try dsimp only
  rw [one_add_cpow r, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith), Complex.ofReal_mul]

omit hκ in
lemma sym_conj (s : ℂ) : Sym κ (starRingEnd ℂ s) = starRingEnd ℂ (Sym κ s) := by
  rw [Sym, Sym, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  try dsimp only
  have h1 : (((1 + r : ℝ)) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by linarith)]; exact Real.pi_pos.ne
  rw [one_add_cpow r, one_add_cpow r, map_mul, Complex.conj_ofReal, ← map_neg, Complex.cpow_conj _ _ h1,
    Complex.conj_ofReal]

omit hκ in
/-- The dilation operator with density `κ` multiplies `t^{s-1}` by `Sym κ s`. -/
lemma dil_cpow (s : ℂ) {v : ℝ} (hv : 0 < v) :
    (∫ r in Ioi (0 : ℝ), (κ r / (1 + r)) • (((v / (1 + r) : ℝ) : ℂ) ^ (s - 1))) =
      Sym κ s * (v : ℂ) ^ (s - 1) := by
  rw [Sym, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  exact dil_aux (κ r) s hv hr
where
  dil_aux (k : ℝ) (s : ℂ) {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
      (k / (1 + r)) • (((v / (1 + r) : ℝ) : ℂ) ^ (s - 1)) =
        (k : ℂ) * (1 + (r : ℂ)) ^ (-s) * (v : ℂ) ^ (s - 1) := by
    have hp : 0 < 1 + r := by linarith
    have h0 : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
    rw [div_eq_mul_inv v, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hv.le (by positivity),
      Complex.ofReal_inv, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg hp.le]; exact Real.pi_pos.ne),
      Complex.real_smul, one_add_cpow r, ← Complex.cpow_neg, neg_sub,
      show (1 - s : ℂ) = 1 + -s by ring, Complex.cpow_add _ _ h0, Complex.cpow_one]
    push_cast at h0 ⊢
    field_simp

end General

/-! ### Statements for `N_A`, `N_B` -/

/-- The integral defining `N_A(s)` converges absolutely for `Re s > -4/5`. -/
theorem N_A_integrable {s : ℂ} (hs : -(4 / 5) < s.re) :
    IntegrableOn (fun r : ℝ => (a r : ℂ) * (1 + (r : ℂ)) ^ (-s)) (Ioi 0) :=
  sym_integrable dens_a hs

/-- The integral defining `N_B(s)` converges absolutely for `Re s > -4/5`. -/
theorem N_B_integrable' {s : ℂ} (hs : -(4 / 5) < s.re) :
    IntegrableOn (fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-s)) (Ioi 0) :=
  sym_integrable dens_b hs

theorem isOpen_domain : IsOpen {s : ℂ | -(4 / 5) < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `N_A` is analytic for `Re s > -4/5`. -/
theorem N_A_analytic : AnalyticOnNhd ℂ N_A {s : ℂ | -(4 / 5) < s.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (sym_differentiableAt dens_a hs).differentiableWithinAt) isOpen_domain

/-- `N_B` is analytic for `Re s > -4/5`. -/
theorem N_B_analytic : AnalyticOnNhd ℂ N_B {s : ℂ | -(4 / 5) < s.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (sym_differentiableAt dens_b hs).differentiableWithinAt) isOpen_domain

theorem N_A_real (s : ℝ) : (N_A s).im = 0 := by
  rw [N_A_eq, sym_ofReal]; exact Complex.ofReal_im _

theorem N_B_real (s : ℝ) : (N_B s).im = 0 := by
  rw [N_B_eq, sym_ofReal]; exact Complex.ofReal_im _

theorem N_A_conj (s : ℂ) : N_A (starRingEnd ℂ s) = starRingEnd ℂ (N_A s) := sym_conj s
theorem N_B_conj (s : ℂ) : N_B (starRingEnd ℂ s) = starRingEnd ℂ (N_B s) := sym_conj s

/-- (1.3) for `T_A`; the integral converges absolutely when `Re s > -4/5`, see
`T_A_cpow_integrable`. -/
theorem T_A_cpow (s : ℂ) {v : ℝ} (hv : 0 < v) :
    T_A (fun t : ℝ => (t : ℂ) ^ (s - 1)) v = N_A s * (v : ℂ) ^ (s - 1) := dil_cpow s hv

/-- (1.3) for `T_B`. -/
theorem T_B_cpow (s : ℂ) {v : ℝ} (hv : 0 < v) :
    T_B (fun t : ℝ => (t : ℂ) ^ (s - 1)) v = N_B s * (v : ℂ) ^ (s - 1) := dil_cpow s hv

theorem T_A_cpow_integrable {s : ℂ} (hs : -(4 / 5) < s.re) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun r : ℝ => (a r / (1 + r)) • (((v / (1 + r) : ℝ) : ℂ) ^ (s - 1))) (Ioi 0) :=
  IntegrableOn.congr_fun (Integrable.mul_const (N_A_integrable hs) _)
    (fun _ hr => (dil_cpow.dil_aux _ s hv hr).symm) measurableSet_Ioi

theorem T_B_cpow_integrable {s : ℂ} (hs : -(4 / 5) < s.re) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun r : ℝ => (b r / (1 + r)) • (((v / (1 + r) : ℝ) : ℂ) ^ (s - 1))) (Ioi 0) :=
  IntegrableOn.congr_fun (Integrable.mul_const (N_B_integrable' hs) _)
    (fun _ hr => (dil_cpow.dil_aux _ s hv hr).symm) measurableSet_Ioi

/-! ### The substitution `r = e^y - 1` -/

/-- Substitution `r = e^y - 1` on `(0,∞)`. -/
lemma subst_exp (g : ℝ → ℂ) :
    (IntegrableOn g (Ioi 0) ↔ IntegrableOn (fun y => Real.exp y • g (Real.exp y - 1)) (Ioi 0)) ∧
      ∫ r in Ioi (0 : ℝ), g r = ∫ y in Ioi (0 : ℝ), Real.exp y • g (Real.exp y - 1) := by
  have hd : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ => Real.exp u - 1) (Real.exp u) (Ioi 0) u :=
    fun u _ => ((Real.hasDerivAt_exp u).sub_const 1).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => Real.exp u - 1) (Ioi 0) := fun a _ c _ h =>
    Real.exp_injective (sub_left_inj.1 h)
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj g
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  rw [image_exp] at h1 h2
  simp only [abs_of_pos (Real.exp_pos _)] at h1 h2
  exact ⟨h1, h2⟩

lemma cpow_exp (P : ℂ) (y : ℝ) :
    (1 + ((Real.exp y - 1 : ℝ) : ℂ)) ^ (-P) = Complex.exp (-(P * y)) := by
  rw [show (1 + ((Real.exp y - 1 : ℝ) : ℂ)) = ((Real.exp y : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
  congr 1; ring

lemma N_A_integrand (P : ℂ) (y : ℝ) :
    Real.exp y • ((a (Real.exp y - 1) : ℂ) * (1 + ((Real.exp y - 1 : ℝ) : ℂ)) ^ (-P)) =
      Complex.exp (-(P * y)) * (H1 y : ℂ) := by
  rw [cpow_exp, a, H1, alpha, Complex.real_smul]; push_cast; ring

lemma N_B_integrand (P : ℂ) (y : ℝ) :
    Real.exp y • ((b (Real.exp y - 1) : ℂ) * (1 + ((Real.exp y - 1 : ℝ) : ℂ)) ^ (-P)) =
      Complex.exp (-(P * y)) * (H0 y : ℂ) := by
  rw [cpow_exp, b, H0, alpha, Complex.real_smul, show (9 / 5 - 2 : ℝ) = -(1 / 5) by norm_num]
  push_cast; ring

/-- (1.4) for `N_A`, with absolute convergence. -/
theorem N_A_laplace {P : ℂ} (hP : -(4 / 5) < P.re) :
    IntegrableOn (fun y : ℝ => Complex.exp (-(P * y)) * (H1 y : ℂ)) (Ioi 0) ∧
      N_A P = ∫ y in Ioi (0 : ℝ), Complex.exp (-(P * y)) * (H1 y : ℂ) := by
  have h := subst_exp (fun r : ℝ => (a r : ℂ) * (1 + (r : ℂ)) ^ (-P))
  simp only [N_A_integrand] at h
  exact ⟨h.1.1 (N_A_integrable hP), h.2⟩

/-- (1.4) for `N_B`, with absolute convergence. -/
theorem N_B_laplace' {P : ℂ} (hP : -(4 / 5) < P.re) :
    IntegrableOn (fun y : ℝ => Complex.exp (-(P * y)) * (H0 y : ℂ)) (Ioi 0) ∧
      N_B P = ∫ y in Ioi (0 : ℝ), Complex.exp (-(P * y)) * (H0 y : ℂ) := by
  have h := subst_exp (fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-P))
  simp only [N_B_integrand] at h
  exact ⟨h.1.1 (N_B_integrable' hP), h.2⟩

end AIM397.Kernels
