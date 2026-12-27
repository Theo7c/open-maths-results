import AIM397.Interface
import NonrealZero.Kernel

/-!
# AIM 397, Section 4: basic facts on the coordinate model of `X`

NOT CERTIFIED.  The lemmas from `memLp_weight` to `toFun_injective` repeat those of
`assembly/AIM397/Assembly.lean`.  They are copied so that this module needs only the definitions of
the interface.
-/

open MeasureTheory Set Filter Topology

namespace AIM397.BridgeS4

open AIM397.Assembly

open NonrealZero (alpha c d b N_B)

/-! ## Copied from `Assembly.lean` -/

lemma memLp_weight {δ : ℝ} (h1 : δ < 1 / 2) :
    MemLp (fun s : ℝ => s ^ (-δ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h : IntegrableOn (fun s : ℝ => s ^ (-δ * 2)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioo
  change s ^ (-δ * 2) = (s ^ (-δ)) ^ 2
  rw [Real.rpow_mul hs.1.le]; norm_num

lemma integrable_weight {δ : ℝ} (h1 : δ < 1 / 2) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun s => s ^ (-δ) * g s) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (memLp_weight h1).integrable_mul hg

lemma sub_interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2

lemma toFun_ac {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    AbsolutelyContinuousOnInterval (toFun δ x) 0 1 := by
  have h := (integrable_weight h1 (Lp.memLp x.2)).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => x.1) 0 1 := by
    simpa [AbsolutelyContinuousOnInterval] using tendsto_const_nhds
  exact hc.add h

lemma toFun_continuousOn {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    ContinuousOn (toFun δ x) (Icc 0 1) := by
  simpa [uIcc_of_le] using (toFun_ac h1 x).continuousOn

lemma toFun_hasDerivAt {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (toFun δ x) (t ^ (-δ) * x.2 t) t := by
  filter_upwards [(integrable_weight h1 (Lp.memLp x.2)).ae_hasDerivAt_integral] with t ht h
  have := ht (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self h) 0 (by simp)
  exact this.const_add x.1

/-- Two integrands that agree a.e. on `(0,1)` have the same integral over `(0,t)`. -/
lemma integral_congr_Ioo {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  apply intervalIntegral.integral_congr_ae
  have h := ae_restrict_iff' measurableSet_Ioo |>.1 h
  have hn : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h, hn] with s hs hs1 hst
  rw [uIoc_of_le ht.1] at hst
  exact hs ⟨hst.1, lt_of_le_of_ne (hst.2.trans ht.2) hs1⟩

lemma toFun_add {δ : ℝ} (h1 : δ < 1 / 2) (x y : X) :
    EqOn (toFun δ (x + y)) (fun t => toFun δ x t + toFun δ y t) (Icc 0 1) := by
  intro t ht
  have hx := (integrable_weight h1 (Lp.memLp x.2)).mono_set (sub_interval ht)
  have hy := (integrable_weight h1 (Lp.memLp y.2)).mono_set (sub_interval ht)
  have e : ∫ s in (0 : ℝ)..t, s ^ (-δ) * (x + y).2 s =
      ∫ s in (0 : ℝ)..t, (s ^ (-δ) * x.2 s + s ^ (-δ) * y.2 s) := by
    refine integral_congr_Ioo ?_ ht
    filter_upwards [Lp.coeFn_add x.2 y.2] with s hs
    rw [Prod.snd_add, hs, Pi.add_apply, mul_add]
  simp only [toFun, e, intervalIntegral.integral_add hx hy, Prod.fst_add]
  ring

lemma toFun_smul (δ : ℝ) (c : ℝ) (x : X) :
    EqOn (toFun δ (c • x)) (fun t => c * toFun δ x t) (Icc 0 1) := by
  intro t ht
  have e : ∫ s in (0 : ℝ)..t, s ^ (-δ) * (c • x).2 s =
      ∫ s in (0 : ℝ)..t, c * (s ^ (-δ) * x.2 s) := by
    refine integral_congr_Ioo ?_ ht
    filter_upwards [Lp.coeFn_smul c x.2] with s hs
    rw [Prod.smul_snd, hs, Pi.smul_apply, smul_eq_mul]; ring
  simp only [toFun, e, intervalIntegral.integral_const_mul, Prod.smul_fst, smul_eq_mul]
  ring

/-- An element of `X` whose function vanishes on `(0,1)` is `0`. -/
lemma eq_zero_of_toFun {δ : ℝ} (h1 : δ < 1 / 2) {x : X}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, toFun δ x t = 0) : x = 0 := by
  have hcl : EqOn (toFun δ x) (fun _ => 0) (Icc 0 1) := by
    exact (show EqOn (toFun δ x) (fun _ => 0) (Ioo 0 1) from h).of_subset_closure
      (toFun_continuousOn h1 x) continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo (zero_ne_one (α := ℝ))).ge
  refine Prod.ext (by simpa [toFun] using hcl (x := 0) (by simp)) ?_
  rw [Prod.snd_zero, Lp.eq_zero_iff_ae_eq_zero]
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [toFun_hasDerivAt h1 x] with t ht hI
  have h0 : HasDerivAt (toFun δ x) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hI.1 hI.2] with s hs using h s hs
  have := (ht hI).unique h0
  exact (mul_eq_zero.1 this).resolve_left (Real.rpow_pos_of_pos hI.1 _).ne'

/-- Elements of `X` are determined by their functions on `[0,1]`. -/
lemma toFun_injective {δ : ℝ} (h1 : δ < 1 / 2) {x y : X}
    (h : EqOn (toFun δ x) (toFun δ y) (Icc 0 1)) : x = y := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℝ y]
  refine eq_zero_of_toFun h1 fun t ht => ?_
  have ht' := Ioo_subset_Icc_self ht
  rw [toFun_add h1 _ _ ht']; simp only [toFun_smul δ (-1) y ht', h ht']; ring

/-! ## Size near `0` -/

/-- `|p(t) - p(0)| ≤ C t^{1/2-δ}` for `p ∈ X`. -/
lemma toFun_sub_bound {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, |toFun δ x t - x.1| ≤ C * t ^ (1 / 2 - δ) := by
  have hg := Lp.memLp x.2
  have hg2 : IntegrableOn (fun s => ‖x.2 s‖ ^ (2 : ℝ)) (Ioo 0 1) := by
    have := hg.integrable_norm_rpow (by norm_num) (by norm_num)
    rwa [show (2 : ENNReal).toReal = 2 by norm_num] at this
  set N := ∫ s in Ioo (0 : ℝ) 1, ‖x.2 s‖ ^ (2 : ℝ) with hN
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Ioo fun s _ => by positivity
  refine ⟨(1 / (1 - 2 * δ)) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ),
    mul_nonneg (Real.rpow_nonneg (by apply one_div_nonneg.2; linarith) _)
      (Real.rpow_nonneg hN0 _), fun t ht => ?_⟩
  have hsub : Ioo (0 : ℝ) t ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ht.2
  have hμ : volume.restrict (Ioo (0 : ℝ) t) ≤ volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_mono hsub le_rfl
  have hE : (toFun δ x t - x.1) = ∫ s in Ioo (0 : ℝ) t, s ^ (-δ) * x.2 s := by
    rw [toFun, add_sub_cancel_left, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hH := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict (Ioo (0 : ℝ) t))
    (f := fun s : ℝ => s ^ (-δ)) (g := fun s => x.2 s) (p := 2) (q := 2)
    (Real.HolderConjugate.two_two) (by rw [h2]; exact (memLp_weight h1).mono_measure hμ)
    (by rw [h2]; exact hg.mono_measure hμ)
  have hw : ∫ s in Ioo (0 : ℝ) t, ‖s ^ (-δ)‖ ^ (2 : ℝ) = t ^ (1 - 2 * δ) / (1 - 2 * δ) := by
    have e : ∫ s in Ioo (0 : ℝ) t, ‖s ^ (-δ)‖ ^ (2 : ℝ) = ∫ s in Ioo (0 : ℝ) t, s ^ (-2 * δ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have := Real.rpow_nonneg hs.1.le (-δ)
      simp only [Real.norm_of_nonneg this]
      rw [← Real.rpow_mul hs.1.le]; congr 1; ring
    rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
    rw [show -2 * δ + 1 = 1 - 2 * δ by ring, sub_zero]
  have hle : ∫ s in Ioo (0 : ℝ) t, ‖x.2 s‖ ^ (2 : ℝ) ≤ N :=
    setIntegral_mono_set hg2 (.of_forall fun s => by positivity) hsub.eventuallyLE
  rw [hE, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  refine hH.trans ?_
  rw [hw, div_eq_mul_one_div, Real.mul_rpow (Real.rpow_nonneg ht.1 _)
    (by apply one_div_nonneg.2; linarith), ← Real.rpow_mul ht.1,
    show (1 - 2 * δ) * (1 / 2) = 1 / 2 - δ by ring]
  have h3 : (∫ s in Ioo (0 : ℝ) t, ‖x.2 s‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ N ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun s => by positivity) hle (by norm_num)
  have h4 : 0 ≤ t ^ (1 / 2 - δ) := Real.rpow_nonneg ht.1 _
  have h5 : 0 ≤ (1 / (1 - 2 * δ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (by apply one_div_nonneg.2; linarith) _
  calc _ ≤ t ^ (1 / 2 - δ) * (1 / (1 - 2 * δ)) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by ring

/-! ## `T_B` on bounded functions -/

lemma quot_mem {v r : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hr : 0 < r) : v / (1 + r) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hv.1 (by linarith), (div_le_one (by linarith)).2 (by linarith [hv.2])⟩

lemma b_div_integrable : IntegrableOn (fun r => b r / (1 + r)) (Ioi 0) := by
  refine Integrable.mono' NonrealZero.b_integrable ?_ ?_
  · refine (NonrealZero.b_integrable.1).mul (f := b) (g := fun r => (1 + r)⁻¹) ?_ |>.congr ?_
    · exact (Measurable.aestronglyMeasurable (by fun_prop))
    · exact .of_forall fun r => (div_eq_mul_inv _ _).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr : (0 : ℝ) < r := hr
    have := NonrealZero.b_nonneg hr.le
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self this (by linarith)

lemma TB_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun r => f (v / (1 + r)) * (b r / (1 + r))) (Ioi 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine b_div_integrable.bdd_mul (c := M) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine hf.comp ?_ fun r hr => quot_mem hv hr
    exact continuousOn_const.div (by fun_prop) fun r (hr : 0 < r) => by linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hM _ (quot_mem hv hr)

lemma TB_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : TB (fun t => f t + g t) v = TB f v + TB g v := by
  rw [TB, TB, TB, ← integral_add (TB_integrable hf hv) (TB_integrable hg hv)]
  simp only [add_mul]

lemma TB_const_mul (c : ℝ) (f : ℝ → ℝ) (v : ℝ) : TB (fun t => c * f t) v = c * TB f v := by
  rw [TB, TB, ← integral_const_mul]; simp only [mul_assoc]

lemma TB_congr {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    TB f v = TB g v :=
  setIntegral_congr_fun measurableSet_Ioi fun r hr => by
    simp only [h (quot_mem hv hr)]

end AIM397.BridgeS4
