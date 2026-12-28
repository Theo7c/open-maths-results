import BridgeS4.Ell
import BridgeS4.Fourier
import BridgeS4.Powers
import Kernels.Line

/-!
# AIM 397, Lemma 4.3: `ker T_B` is finite dimensional

NOT CERTIFIED.  The argument differs from the paper's: it composes with an Abel kernel
(`Ell.lean`) and uses the half-line estimate of `Fourier.lean`.
-/

open MeasureTheory Set Filter Topology
open AIM397.NonrealZero (b d alpha N_B)

namespace AIM397.BridgeS4

open AIM397.Assembly

/-! ## The symbol on the line `Re P = 1 + κ'` -/

/-- `m(y) = e^{-κ'y} ℓ'(y)` on `(0,∞)`. -/
noncomputable def mk (κ' : ℝ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator fun y => Real.exp (-(κ' * y)) * deriv ell y

lemma mk_expBd {κ' : ℝ} (hκ : 0 < κ') : ExpBd (mk κ') where
  meas := Measurable.indicator (Measurable.mul (by fun_prop) (measurable_deriv ell))
    measurableSet_Ioi
  supp t ht := indicator_of_notMem (by simpa using ht) _
  bound := ⟨wmass * 1003, κ', mul_nonneg wmass_nonneg (by norm_num), hκ, fun t ht => by
    rw [mk, indicator_of_mem (mem_Ioi.2 ht), abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (ell'_bound ht) (Real.exp_pos _).le⟩

/-- `∫ k(y) e^{-sy} dy = N_B(s+1)`. -/
lemma kk_laplace (s : ℂ) :
    ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * Complex.exp (-(s * y)) = N_B (s + 1) := by
  rw [NonrealZero.N_B,
    (NonrealZero.subst_exp fun r : ℝ => (b r : ℂ) * (1 + (r : ℂ)) ^ (-(s + 1))).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [NonrealZero.cpow_exp, kk, Complex.real_smul, Complex.ofReal_exp,
    show -((s + 1) * (y : ℂ)) = -(s * y) + -(y : ℂ) by ring, Complex.exp_add]
  have : Complex.exp (y : ℂ) * Complex.exp (-(y : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (-(b (Real.exp y - 1) : ℂ) * Complex.exp (-(s * y))) * this

lemma exp_mul_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-(s * u))) (Ioi 0) := by
  have h := integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
  simpa only [neg_mul] using h

lemma norm_exp_mul (s : ℂ) (u : ℝ) : ‖Complex.exp (-(s * u))‖ = Real.exp (-(s.re * u)) := by
  rw [Complex.norm_exp]; simp

lemma symbol_eq {s : ℂ} (hs : 0 < s.re) :
    (ell 0 : ℂ) + ∫ u in Ioi (0 : ℝ), ((deriv ell u : ℝ) : ℂ) * Complex.exp (-(s * u)) =
      s * Complex.betaIntegral (s + 1) ((1 / 5 : ℝ) : ℂ) * N_B (s + 1) := by
  set q : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun u => s * Complex.exp (-(s * u)) with hq
  have hcont : Continuous fun u : ℝ => Complex.exp (-(s * u)) := by fun_prop
  have h := ell_parts (q := q) (Q := fun u => Complex.exp (-(s * u))) (B := ‖s‖) (Q0 := 1)
    ((hcont.measurable.const_mul s).indicator measurableSet_Ioi)
    (fun u => by
      by_cases hu : 0 < u
      · rw [hq, indicator_of_mem (mem_Ioi.2 hu), norm_mul, norm_exp_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.2 (by nlinarith [mul_pos hs hu]))
      · rw [hq, indicator_of_notMem (by simpa using hu), norm_zero]; exact norm_nonneg _)
    (IntegrableOn.congr_fun ((exp_mul_integrable hs).const_mul s)
      (fun u hu => by rw [hq, indicator_of_mem hu]) measurableSet_Ioi)
    (exp_mul_integrable hs)
    (fun u hu => by
      rw [hq, indicator_of_mem (mem_Ioi.2 hu)]
      have h1 : HasDerivAt (fun u : ℝ => -(s * (u : ℂ))) (-(s * 1)) u :=
        ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul s).neg
      convert h1.cexp using 1; ring)
    (by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this)
    (by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_exp_mul]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs))
  rw [mul_one] at h
  rw [h, ← (jk_laplace (s := s) (by linarith)).2, ← kk_laplace, mul_right_comm,
    ← integral_const_mul]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
  have e : ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * q (z + y) =
      s * Complex.exp (-(s * z)) * ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * Complex.exp (-(s * y)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [hq]
    rw [indicator_of_mem (mem_Ioi.2 (add_pos hz hy)), Complex.ofReal_add,
      show -(s * ((z : ℂ) + y)) = -(s * z) + -(s * y) by ring, Complex.exp_add]
    ring
  simp only [e, integral_const_mul]; ring

lemma beta_ne {s : ℂ} (hs : 0 < s.re) :
    Complex.betaIntegral (s + 1) ((1 / 5 : ℝ) : ℂ) ≠ 0 := fun h0 => by
  have h1 : 0 < (s + 1).re := by simp; linarith
  have h2 : 0 < (((1 / 5 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; norm_num
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral h1 h2
  rw [h0, mul_zero] at h
  exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h1) (Complex.Gamma_ne_zero_of_re_pos h2) h

lemma symb_ne {κ' : ℝ} (hκ : 0 < κ') (hN : ∀ P : ℂ, P.re = 1 + κ' → N_B P ≠ 0) (ξ : ℝ) :
    symb (ell 0) (mk κ') ξ ≠ 0 := by
  set s : ℂ := (κ' : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I with hs
  have hre : s.re = κ' := by simp [hs]
  have e : symb (ell 0) (mk κ') ξ =
      (ell 0 : ℂ) + ∫ u in Ioi (0 : ℝ), ((deriv ell u : ℝ) : ℂ) * Complex.exp (-(s * u)) := by
    rw [symb]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [mk]
    rw [indicator_of_mem hy, Complex.ofReal_mul, Complex.ofReal_exp, mul_right_comm, mul_comm,
      ← Complex.exp_add]
    congr 2; rw [hs]; push_cast; ring
  rw [e, symbol_eq (by rw [hre]; exact hκ)]
  refine mul_ne_zero (mul_ne_zero ?_ (beta_ne (by rw [hre]; exact hκ))) (hN _ ?_)
  · intro h; rw [h] at hre; simp at hre; linarith
  · rw [Complex.add_re, hre, Complex.one_re, add_comm]

/-! ## From a kernel element to a solution on the half line -/

/-- `q(u) = f(e^{-u})`, frozen for `u < 0`. -/
noncomputable def qf (f : ℝ → ℝ) (u : ℝ) : ℝ := f (Real.exp (-(max u 0)))

/-- `Q(x) = ∫_x^∞ q`. -/
noncomputable def Qf (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ u in Ioi (0 : ℝ), qf f u) - ∫ u in (0 : ℝ)..x, qf f u

/-- `H(x) = e^{κ'x} Q(x)` on `(0,∞)`. -/
noncomputable def Hf (κ' : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator fun x => Real.exp (κ' * x) * Qf f x

lemma exp_mem (u : ℝ) : Real.exp (-(max u 0)) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by simp)⟩

/-- The properties of `f = toFun δ x`, `x ∈ ker T_B`, that are used. -/
structure Good (κ : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C * t ^ κ
  ker : ∀ v ∈ Icc (0 : ℝ) 1, TB f v = 0

section
variable {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℝ} (hf : Good κ f)
include hf

lemma qf_cont : Continuous (qf f) :=
  hf.cont.comp_continuous (by fun_prop) exp_mem

lemma Qf_hasDerivAt (x : ℝ) : HasDerivAt (Qf f) (-qf f x) x :=
  (((qf_cont hf).integral_hasStrictDerivAt 0 x).hasDerivAt).const_sub _

lemma qf_exp : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |qf f u| ≤ C * Real.exp (-(κ * max u 0)) := by
  obtain ⟨C, hC, h⟩ := hf.bound
  refine ⟨C, hC, fun u => (h _ (exp_mem u)).trans (le_of_eq ?_)⟩
  rw [← Real.exp_mul]; congr 2; ring

include hκ

lemma qf_integrable : IntegrableOn (qf f) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := qf_exp hf
  refine Integrable.mono' (exp_integrable hκ C) (qf_cont hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have := h u
  rwa [max_eq_left (le_of_lt hu)] at this

lemma Qf_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x → |Qf f x| ≤ C * Real.exp (-(κ * x)) := by
  obtain ⟨C, hC, h⟩ := qf_exp hf
  refine ⟨C / κ, by positivity, fun x hx => ?_⟩
  have hi := (qf_integrable hκ hf).mono_set (Ioi_subset_Ioi hx)
  have e : Qf f x = ∫ u in Ioi x, qf f u := by
    rw [Qf, ← intervalIntegral.integral_Ioi_sub_Ioi (qf_integrable hκ hf) hx]; ring
  have h1 := integrableOn_exp_mul_Ioi (a := -κ) (by linarith) x
  have h2 := integral_exp_mul_Ioi (a := -κ) (by linarith) x
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h1.const_mul C) ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have := h u
    rwa [max_eq_left (hx.trans (le_of_lt hu)), ← neg_mul] at this
  · rw [integral_const_mul, h2, neg_mul]; field_simp

omit hκ in
/-- `T_B f = 0` in the variable `v = e^{-w}`. -/
lemma kk_ker {w : ℝ} (hw : 0 ≤ w) : ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * (qf f (w + y) : ℂ) = 0 := by
  have hv : Real.exp (-w) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have h := hf.ker _ hv
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  simp only [TB, ← integral_complex_ofReal] at h'
  rw [(NonrealZero.subst_exp _).2] at h'
  rw [Complex.ofReal_zero] at h'
  rw [← h']
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  have hy0 : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, add_sub_cancel, kk, qf,
    max_eq_left (by linarith), ← Real.exp_sub, show -w - y = -(w + y) by ring]
  congr 1; field_simp

lemma Q_eq {x : ℝ} (hx : 0 ≤ x) :
    ell 0 * Qf f x + ∫ u in Ioi (0 : ℝ), deriv ell u * Qf f (x + u) = 0 := by
  obtain ⟨C, hC, hq⟩ := qf_exp hf
  obtain ⟨D, hD, hQ⟩ := Qf_bound hκ hf
  have hQc : Continuous (Qf f) :=
    continuous_iff_continuousAt.2 fun x => (Qf_hasDerivAt hf x).continuousAt
  have hexp : ∀ u : ℝ, 0 < u → D * Real.exp (-(κ * (x + u))) ≤ D * Real.exp (-(κ * u)) :=
    fun u _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hκ.le hx])) hD
  have hexp' : ∀ u : ℝ, 0 < u → C * Real.exp (-(κ * (x + u))) ≤ C * Real.exp (-(κ * u)) :=
    fun u _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hκ.le hx])) hC
  have h := ell_parts (q := fun u => (qf f (x + u) : ℂ)) (Q := fun u => (Qf f (x + u) : ℂ))
    (B := C) (Q0 := (Qf f x : ℂ))
    (Complex.measurable_ofReal.comp ((qf_cont hf).measurable.comp (measurable_const_add x)))
    (fun u => by
      rw [Complex.norm_real]
      refine (hq _).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_))
      have := mul_nonneg hκ.le (le_max_right (x + u) 0); linarith)
    (Integrable.mono' (exp_integrable hκ C)
      (Complex.continuous_ofReal.comp ((qf_cont hf).comp (by fun_prop))).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu : 0 < u := hu
        have := hq (x + u)
        rw [max_eq_left (by linarith)] at this
        rw [Complex.norm_real]; exact this.trans (hexp' u hu)))
    (Integrable.mono' (exp_integrable hκ D)
      (Complex.continuous_ofReal.comp (hQc.comp (by fun_prop))).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu : 0 < u := hu
        rw [Complex.norm_real]
        exact (hQ (x + u) (by linarith)).trans (hexp u hu)))
    (fun u _ => by
      have := ((Qf_hasDerivAt hf (x + u)).comp_const_add x u).ofReal_comp
      simpa using this)
    (by
      have : Continuous fun u => (Qf f (x + u) : ℂ) :=
        Complex.continuous_ofReal.comp (hQc.comp (by fun_prop))
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this)
    (by
      refine squeeze_zero_norm' (a := fun u => D * Real.exp (-(κ * u))) ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with u hu
        rw [Complex.norm_real]
        exact (hQ (x + u) (by linarith)).trans (hexp u hu)
      · have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hκ)).const_mul D
        simpa using this)
  have h0 : ∫ z in Ioi (0 : ℝ), (jk z : ℂ) *
      ∫ y in Ioi (0 : ℝ), (kk y : ℂ) * (qf f (x + (z + y)) : ℂ) = 0 := by
    rw [← integral_zero ℝ ℂ (μ := volume.restrict (Ioi (0 : ℝ)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
    have := kk_ker hf (w := x + z) (by linarith)
    simp only [add_assoc] at this
    simp only [this, mul_zero]
  rw [h0] at h
  have e : ∫ u in Ioi (0 : ℝ), ((deriv ell u : ℝ) : ℂ) * (Qf f (x + u) : ℂ) =
      ((∫ u in Ioi (0 : ℝ), deriv ell u * Qf f (x + u) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp only [Complex.ofReal_mul]
  rw [e] at h
  exact_mod_cast h

lemma Hf_expBd {κ' : ℝ} (hlt : κ' < κ) : ExpBd (Hf κ' f) where
  meas := by
    have hQc : Continuous (Qf f) :=
      continuous_iff_continuousAt.2 fun x => (Qf_hasDerivAt hf x).continuousAt
    exact (Continuous.measurable (by fun_prop)).indicator measurableSet_Ioi
  supp t ht := indicator_of_notMem (by simpa using ht) _
  bound := by
    obtain ⟨D, hD, hQ⟩ := Qf_bound hκ hf
    refine ⟨D, κ - κ', hD, by linarith, fun t ht => ?_⟩
    rw [Hf, indicator_of_mem (mem_Ioi.2 ht), abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hQ t ht.le) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

lemma Hf_eq (κ' : ℝ) {x : ℝ} (hx : 0 < x) :
    ell 0 * Hf κ' f x + fwd (mk κ') (Hf κ' f) x = 0 := by
  have e : fwd (mk κ') (Hf κ' f) x =
      Real.exp (κ' * x) * ∫ u in Ioi (0 : ℝ), deriv ell u * Qf f (x + u) := by
    rw [fwd, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [mk, Hf]
    rw [indicator_of_mem (mem_Ioi.2 hy), indicator_of_mem (mem_Ioi.2 (add_pos hx hy)),
      show κ' * (x + y) = κ' * x + κ' * y by ring, Real.exp_add]
    have : Real.exp (-(κ' * y)) * Real.exp (κ' * y) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (Real.exp (κ' * x) * deriv ell y * Qf f (x + y)) * this
  rw [e, Hf, indicator_of_mem (mem_Ioi.2 hx)]
  linear_combination Real.exp (κ' * x) * Q_eq hκ hf hx.le

omit hκ in
/-- `H` determines `f` on `(0,1)`. -/
lemma Hf_inj {κ' : ℝ} (h : Hf κ' f =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) :
    ∀ t ∈ Ioo (0 : ℝ) 1, f t = 0 := by
  have hQc : Continuous (Qf f) :=
    continuous_iff_continuousAt.2 fun x => (Qf_hasDerivAt hf x).continuousAt
  have h1 : (fun x => Real.exp (κ' * x) * Qf f x) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ => 0 := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    rwa [Hf, indicator_of_mem hx0] at hx
  have h2 := Measure.eqOn_open_of_ae_eq h1 isOpen_Ioi
    (Continuous.continuousOn (by fun_prop)) continuousOn_const
  have h3 : ∀ x, 0 < x → Qf f x = 0 := fun x hx =>
    (mul_eq_zero.1 (h2 (mem_Ioi.2 hx))).resolve_left (Real.exp_pos _).ne'
  intro t ht
  have hu : 0 < -Real.log t := neg_pos.2 (Real.log_neg ht.1 ht.2)
  have h4 : HasDerivAt (Qf f) 0 (-Real.log t) :=
    (hasDerivAt_const (-Real.log t) (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hu] with x hx using h3 x hx)
  have h5 := (Qf_hasDerivAt hf (-Real.log t)).unique h4
  rw [qf, max_eq_left hu.le, neg_neg, Real.exp_log ht.1] at h5
  linarith

end

/-! ## Linearity -/

lemma Hf_add {κ : ℝ} (hκ : 0 < κ) (κ' : ℝ) {f g h : ℝ → ℝ} (hf : Good κ f) (hg : Good κ g)
    (e : EqOn h (fun t => f t + g t) (Icc 0 1)) (x : ℝ) :
    Hf κ' h x = Hf κ' f x + Hf κ' g x := by
  have eq : qf h = fun u => qf f u + qf g u := funext fun u => e (exp_mem u)
  have eQ : Qf h x = Qf f x + Qf g x := by
    rw [Qf, eq, integral_add (qf_integrable hκ hf) (qf_integrable hκ hg),
      intervalIntegral.integral_add ((qf_cont hf).intervalIntegrable _ _)
        ((qf_cont hg).intervalIntegrable _ _), Qf, Qf]; ring
  by_cases hx : 0 < x
  · simp only [Hf, indicator_of_mem (mem_Ioi.2 hx), eQ]; ring
  · simp only [Hf, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) by simpa using hx)]; ring

lemma Hf_smul (κ' c : ℝ) {f h : ℝ → ℝ} (e : EqOn h (fun t => c * f t) (Icc 0 1)) (x : ℝ) :
    Hf κ' h x = c * Hf κ' f x := by
  have eq : qf h = fun u => c * qf f u := funext fun u => e (exp_mem u)
  have eQ : Qf h x = c * Qf f x := by
    rw [Qf, eq, integral_const_mul, intervalIntegral.integral_const_mul, Qf]; ring
  by_cases hx : 0 < x
  · simp only [Hf, indicator_of_mem (mem_Ioi.2 hx), eQ]; ring
  · simp only [Hf, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) by simpa using hx)]; ring

lemma ExpBd.memLp {f : ℝ → ℝ} (h : ExpBd f) : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨C, hC, hb⟩ := h.bdd
  rw [memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable]
  refine Integrable.mono' (h.integrable.integrableOn.norm.const_mul C)
    (h.meas.pow_const 2).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)

/-! ## Finite dimension -/

/-- If orthonormal families in the range of an injective linear map have bounded size, the domain is
finite dimensional. -/
lemma finite_of_orthonormal {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F) (hL : Function.Injective L) (N : ℕ)
    (h : ∀ (n : ℕ) (e : Fin n → E), Orthonormal ℝ (fun i => L (e i)) → n ≤ N) :
    FiniteDimensional ℝ E := by
  by_contra hfin
  have hr : ((N + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ E := by
    refine (Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun hlt => hfin ?_)
    exact Module.rank_lt_aleph0_iff.1 hlt
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hr
  have hli2 : LinearIndependent ℝ fun i : Fin (N + 1) => L ((s.equivFinOfCardEq hs).symm i : E) :=
    (hli.comp _ (s.equivFinOfCardEq hs).symm.injective).map' L (LinearMap.ker_eq_bot.2 hL)
  set v : Fin (N + 1) → F := fun i => L ((s.equivFinOfCardEq hs).symm i : E) with hv
  have hmem : ∀ i, InnerProductSpace.gramSchmidtNormed ℝ v i ∈ LinearMap.range L := fun i => by
    have h1 : InnerProductSpace.gramSchmidtNormed ℝ v i ∈ Submodule.span ℝ (range v) := by
      rw [← InnerProductSpace.span_gramSchmidt ℝ v, ← InnerProductSpace.span_gramSchmidtNormed_range]
      exact Submodule.subset_span (mem_range_self i)
    exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩) h1
  choose e he using hmem
  have := h (N + 1) e (by
    simp only [he]; exact InnerProductSpace.gramSchmidtNormed_orthonormal hli2)
  omega

lemma bdiv_pos : 0 < ∫ r in Ioi (0 : ℝ), b r / (1 + r) := by
  have hp : ∀ r ∈ Ioi (0 : ℝ), 0 < b r / (1 + r) := fun r (hr : 0 < r) =>
    div_pos (div_pos (Real.rpow_pos_of_pos hr _) (NonrealZero.d_pos hr.le)) (by linarith)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => (hp r hr).le) b_div_integrable,
    inter_eq_self_of_subset_right (s := Function.support fun r => b r / (1 + r))
      fun r hr => (hp r hr).ne']
  simp

lemma good_of_ker {δ : ℝ} (h1 : δ < 1 / 2) {T : X →L[ℝ] X} (hT : RepTB δ T) {x : X}
    (hx : x ∈ T.ker) : Good (1 / 2 - δ) (toFun δ x) := by
  have hker : ∀ v ∈ Icc (0 : ℝ) 1, TB (toFun δ x) v = 0 := fun v hv => by
    rw [← hT x hv, show T x = 0 from hx]
    have := toFun_smul δ 0 (0 : X) hv
    simpa using this
  have h0 : toFun δ x 0 = 0 := by
    have := hker 0 (by simp)
    rw [TB_zero] at this
    exact (mul_eq_zero.1 this).resolve_right bdiv_pos.ne'
  have h0' : x.1 = 0 := by simpa [toFun] using h0
  obtain ⟨C, hC, hb⟩ := toFun_sub_bound h1 x
  exact ⟨toFun_continuousOn h1 x, ⟨C, hC, fun t ht => by simpa [h0'] using hb t ht⟩, hker⟩

/-- **Lemma 4.3, finiteness.** -/
theorem ker_finite {δ : ℝ} (h1 : δ < 1 / 2) {T : X →L[ℝ] X} (hT : RepTB δ T) :
    FiniteDimensional ℝ T.ker := by
  -- a line `Re P = 1 + κ'`, `0 < κ' < 1/2 - δ`, without zeros of `N_B`
  have hκ : 0 < 1 / 2 - δ := by linarith
  obtain ⟨γ, hγ, hn⟩ := ((Ioo_infinite (by linarith : (1 : ℝ) < 3 / 2 - δ)).sdiff
    (Kernels.N_B_zeros_finite.image Complex.re)).nonempty
  set κ' := γ - 1 with hκ'
  have hκ0 : 0 < κ' := by linarith [hγ.1]
  have hκ1 : κ' < 1 / 2 - δ := by linarith [hγ.2]
  have hN : ∀ P : ℂ, P.re = 1 + κ' → N_B P ≠ 0 := fun P hP h0 =>
    hn ⟨P, ⟨by linarith, h0⟩, by linarith⟩
  obtain ⟨N, hcard⟩ := card_le (mk_expBd hκ0) ell_zero_pos.ne' (symb_ne hκ0 hN)
  have hg : ∀ x : T.ker, Good (1 / 2 - δ) (toFun δ x) := fun x => good_of_ker h1 hT x.2
  have hE : ∀ x : T.ker, ExpBd (Hf κ' (toFun δ x)) := fun x => Hf_expBd hκ (hg x) hκ1
  let L : T.ker →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
    { toFun := fun x => (hE x).memLp.toLp _
      map_add' := fun x y => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun t => ?_)
        exact Hf_add hκ κ' (hg x) (hg y) (toFun_add h1 x y) t
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun t => ?_)
        exact Hf_smul κ' c (toFun_smul δ c x) t }
  have hae : ∀ x : T.ker, L x =ᵐ[volume.restrict (Ioi (0 : ℝ))] Hf κ' (toFun δ x) := fun x =>
    (hE x).memLp.coeFn_toLp
  refine finite_of_orthonormal L ?_ N fun n e he => ?_
  · refine (injective_iff_map_eq_zero L).2 fun x hx => Subtype.ext ?_
    refine eq_zero_of_toFun h1 (Hf_inj (hg x) (κ' := κ') ?_)
    have h2 := hae x
    rw [hx] at h2
    exact h2.symm.trans (Lp.coeFn_zero _ _ _)
  · exact hcard n (fun i => Hf κ' (toFun δ (e i))) (fun i => L (e i)) (fun i => hE _)
      (fun i x hx => Hf_eq hκ (hg _) κ' hx) (fun i => hae _) he

end AIM397.BridgeS4
