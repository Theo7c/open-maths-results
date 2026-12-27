import BridgeS4.Basics

/-!
# AIM 397, Section 4.2: `T_B` is a bounded operator on `X`

NOT CERTIFIED.  In the coordinates `(p(0), g)`, `g = t^δ p'`, the operator is
`(p(0), g) ↦ (N_B(1) p(0), S g)` with `(S g)(σ) = ∫_0^∞ b(r) (1+r)^{δ-2} g(σ/(1+r)) dr`.
`S` is bounded on `L²(0,1)` by Cauchy-Schwarz and Tonelli.  (The paper uses logarithmic
coordinates instead.)
-/

open MeasureTheory Set Filter Topology ENNReal

namespace AIM397.BridgeS4

open AIM397.Assembly

open NonrealZero (alpha c d b N_B)

/-- Cauchy-Schwarz with a weight. -/
lemma lintegral_cs {β : Type*} [MeasurableSpace β] {μ : Measure β} {w g : β → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, w x * g x ∂μ) ^ (2 : ℝ) ≤ (∫⁻ x, w x ∂μ) * ∫⁻ x, w x * g x ^ (2 : ℝ) ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x => w x ^ (1 / 2 : ℝ)) (g := fun x => w x ^ (1 / 2 : ℝ) * g x)
    (hw.pow_const _) ((hw.pow_const _).mul hg)
  have hs : ∀ x, w x ^ (1 / 2 : ℝ) * w x ^ (1 / 2 : ℝ) = w x := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have hs2 : ∀ x, (w x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e1 : ∫⁻ x, ((fun x => w x ^ (1 / 2 : ℝ)) * fun x => w x ^ (1 / 2 : ℝ) * g x) x ∂μ =
      ∫⁻ x, w x * g x ∂μ := lintegral_congr fun x => by
    simp only [Pi.mul_apply]; rw [← mul_assoc, hs]
  rw [e1] at h
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hs2] at h
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

lemma measurable_b' : Measurable b := by unfold b d; fun_prop

/-- `w(r) = b(r) (1+r)^{δ-2}`. -/
noncomputable def wS (δ r : ℝ) : ℝ := b r * (1 + r) ^ (δ - 2)

lemma measurable_wS (δ : ℝ) : Measurable (wS δ) := by
  have := measurable_b'
  unfold wS; fun_prop

/-- `(S g)(σ) = ∫_0^∞ w(r) g(σ/(1+r)) dr`. -/
noncomputable def SS (δ : ℝ) (g : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), wS δ r * g (σ / (1 + r))

/-- The mass of `b`. -/
noncomputable def bmass : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (b r)

lemma bmass_lt_top : bmass < ⊤ := by
  have := NonrealZero.b_integrable.2
  rw [hasFiniteIntegral_iff_ofReal] at this
  · exact this
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) => NonrealZero.b_nonneg hr.le

lemma lintegral_dilate {G : ℝ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    ∫⁻ σ in Ioo (0 : ℝ) 1, G (σ / (1 + r)) ≤
      ENNReal.ofReal (1 + r) * ∫⁻ σ in Ioo (0 : ℝ) 1, G σ := by
  have h1 : (0 : ℝ) < 1 + r := by linarith
  set e : ℝ ≃ᵐ ℝ := (Homeomorph.mulRight₀ (1 + r)⁻¹ (inv_ne_zero h1.ne')).toMeasurableEquiv
    with he
  have hev : ∀ σ, e σ = σ / (1 + r) := fun σ => (div_eq_mul_inv _ _).symm
  have hm : (volume : Measure ℝ).map e = ENNReal.ofReal (1 + r) • volume := by
    have := Real.map_volume_mul_right (inv_ne_zero h1.ne')
    rw [inv_inv, abs_of_pos h1] at this
    exact this
  have hs : Ioo (0 : ℝ) 1 ⊆ e ⁻¹' Ioo (0 : ℝ) 1 := fun σ hσ => by
    rw [mem_preimage, hev]
    exact ⟨div_pos hσ.1 h1, (div_lt_one h1).2 (by linarith [hσ.2])⟩
  calc ∫⁻ σ in Ioo (0 : ℝ) 1, G (σ / (1 + r))
      ≤ ∫⁻ σ in e ⁻¹' Ioo (0 : ℝ) 1, G (e σ) := by
        simp only [hev]
        exact lintegral_mono_set (by simpa only [preimage, hev] using hs)
    _ = ∫⁻ σ in Ioo (0 : ℝ) 1, G σ ∂((volume : Measure ℝ).map e) := by
        rw [e.restrict_map, lintegral_map_equiv]
    _ = _ := by rw [hm, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

lemma ofReal_wS_le {δ : ℝ} (h1 : δ < 1 / 2) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (wS δ r) ≤ ENNReal.ofReal (b r) ∧
      ENNReal.ofReal (wS δ r) * ENNReal.ofReal (1 + r) ≤ ENNReal.ofReal (b r) := by
  have hb := NonrealZero.b_nonneg hr.le
  have h2 : (1 + r) ^ (δ - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h3 : (1 + r) ^ (δ - 2) * (1 + r) ≤ 1 := by
    rw [← Real.rpow_add_one (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h4 : 0 ≤ (1 + r) ^ (δ - 2) := Real.rpow_nonneg (by linarith) _
  constructor
  · exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hb h2)
  · rw [wS, ← ENNReal.ofReal_mul (mul_nonneg hb h4), mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hb h3)

lemma measurable_quot : Measurable fun p : ℝ × ℝ => p.1 / (1 + p.2) := by fun_prop

/-- `∫ |S g|² ≤ (∫ b)² ∫ |g|²` on `(0,1)`. -/
lemma SS_sq {δ : ℝ} (h1 : δ < 1 / 2) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ σ in Ioo (0 : ℝ) 1, ‖SS δ g σ‖ₑ ^ (2 : ℝ) ≤
      bmass ^ (2 : ℝ) * ∫⁻ σ in Ioo (0 : ℝ) 1, ‖g σ‖ₑ ^ (2 : ℝ) := by
  set N := ∫⁻ σ in Ioo (0 : ℝ) 1, ‖g σ‖ₑ ^ (2 : ℝ) with hN
  set w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (wS δ r) with hw
  have hwm : Measurable w := (measurable_wS δ).ennreal_ofReal
  have hW : ∫⁻ r in Ioi (0 : ℝ), w r ≤ bmass :=
    setLIntegral_mono' measurableSet_Ioi fun r hr => (ofReal_wS_le h1 hr).1
  have hgm : ∀ σ, Measurable fun r => ‖g (σ / (1 + r))‖ₑ := fun σ =>
    (hg.comp (by fun_prop)).enorm
  have h2 : ∀ σ, ‖SS δ g σ‖ₑ ^ (2 : ℝ) ≤
      bmass * ∫⁻ r in Ioi (0 : ℝ), w r * ‖g (σ / (1 + r))‖ₑ ^ (2 : ℝ) := by
    intro σ
    have : ‖SS δ g σ‖ₑ ≤ ∫⁻ r in Ioi (0 : ℝ), w r * ‖g (σ / (1 + r))‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' measurableSet_Ioi
        fun r (hr : 0 < r) => ?_)
      have h0 : 0 ≤ wS δ r :=
        mul_nonneg (NonrealZero.b_nonneg hr.le) (Real.rpow_nonneg (by linarith) _)
      rw [enorm_mul, Real.enorm_of_nonneg h0]
    refine (ENNReal.rpow_le_rpow this (by norm_num)).trans
      ((lintegral_cs hwm.aemeasurable (hgm σ).aemeasurable).trans ?_)
    gcongr
  refine (lintegral_mono h2).trans ?_
  have hjm : Measurable fun p : ℝ × ℝ => w p.2 * ‖g (p.1 / (1 + p.2))‖ₑ ^ (2 : ℝ) :=
    (hwm.comp measurable_snd).mul ((hg.comp measurable_quot).enorm.pow_const _)
  rw [lintegral_const_mul _ hjm.lintegral_prod_right', lintegral_lintegral_swap hjm.aemeasurable]
  have h3 : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ σ in Ioo (0 : ℝ) 1, w r * ‖g (σ / (1 + r))‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (b r) * N := by
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have hm : Measurable fun σ => ‖g (σ / (1 + r))‖ₑ ^ (2 : ℝ) :=
      ((hg.comp (measurable_id.div_const (1 + r))).enorm).pow_const _
    rw [lintegral_const_mul _ hm]
    refine (mul_le_mul_right (lintegral_dilate (G := fun s => ‖g s‖ₑ ^ (2 : ℝ)) hr) _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (ofReal_wS_le h1 hr).2 _
  refine (mul_le_mul_right h3 _).trans ?_
  rw [lintegral_mul_const _ measurable_b'.ennreal_ofReal, ← mul_assoc]
  refine le_of_eq ?_
  rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.rpow_add_of_nonneg _ _ zero_le_one zero_le_one,
    ENNReal.rpow_one]
  rfl

lemma eLpNorm_two_sq (μ : Measure ℝ) (g : ℝ → ℝ) :
    eLpNorm g 2 μ = (∫⁻ σ, ‖g σ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]; norm_num

lemma SS_eLpNorm {δ : ℝ} (h1 : δ < 1 / 2) {g : ℝ → ℝ} (hg : Measurable g) :
    eLpNorm (SS δ g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≤
      bmass * eLpNorm g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [eLpNorm_two_sq, eLpNorm_two_sq]
  refine (ENNReal.rpow_le_rpow (SS_sq h1 hg) (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

lemma SS_measurable {δ : ℝ} {g : ℝ → ℝ} (hg : Measurable g) : StronglyMeasurable (SS δ g) := by
  have : Measurable fun p : ℝ × ℝ => wS δ p.2 * g (p.1 / (1 + p.2)) :=
    ((measurable_wS δ).comp measurable_snd).mul (hg.comp measurable_quot)
  exact this.stronglyMeasurable.integral_prod_right'

/-- The Fubini step: `∫_0^∞ b(r)/(1+r) (∫_0^{v/(1+r)} s^{-δ} g) dr = ∫_0^v s^{-δ} (S g)(s) ds`. -/
lemma SS_primitive {δ : ℝ} (h1 : δ < 1 / 2) {g : ℝ → ℝ} (hg : Measurable g)
    (hgL : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ r in Ioi (0 : ℝ), (∫ s in (0 : ℝ)..v / (1 + r), s ^ (-δ) * g s) * (b r / (1 + r)) =
      ∫ s in (0 : ℝ)..v, s ^ (-δ) * SS δ g s := by
  set u : ℝ → ℝ := fun s => s ^ (-δ) * g s with hu
  have hum : Measurable u := by fun_prop
  have hui : IntervalIntegrable u volume 0 1 := integrable_weight h1 hgL
  have huc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, ‖u s‖) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun s => ‖u s‖)
      (a := 0) (b := 1) (by
        rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
        exact hui.norm.1)
    rwa [uIcc_of_le zero_le_one] at this
  set F : ℝ × ℝ → ℝ := fun p => u (p.1 / (1 + p.2)) * (b p.2 / (1 + p.2) ^ 2) with hF
  have hbm := measurable_b'
  have hFm : Measurable F := (hum.comp measurable_quot).mul (by fun_prop)
  -- the inner integral, for `u` and for `‖u‖`
  have hin : ∀ (f : ℝ → ℝ) (r : ℝ), 0 < r → ∫ s in Ioc (0 : ℝ) v, f (s / (1 + r)) * (b r / (1 + r) ^ 2) =
      (∫ s in (0 : ℝ)..v / (1 + r), f s) * (b r / (1 + r)) := by
    intro f r hr
    have h0 : (1 + r) ≠ 0 := by positivity
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hv.1,
      intervalIntegral.integral_comp_div f h0, zero_div, smul_eq_mul]
    field_simp
  have hFi : Integrable F ((volume.restrict (Ioc (0 : ℝ) v)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr : (0 : ℝ) < r := hr
      have h0 : (0 : ℝ) < 1 + r := by linarith
      have h2 : IntervalIntegrable u volume (0 / (1 + r)) (v / (1 + r)) := by
        rw [zero_div]; exact hui.mono_set (sub_interval (quot_mem hv hr))
      have h4 : IntervalIntegrable (fun s => u (s / (1 + r))) volume 0 v := by
        have := h2.comp_mul_right (c := (1 + r)⁻¹)
        simpa [div_eq_mul_inv, h0.ne'] using this
      exact h4.1.mul_const (b r / (1 + r) ^ 2)
    · refine (TB_integrable huc hv).congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr : (0 : ℝ) < r := hr
      have hb := NonrealZero.b_nonneg hr.le
      simp only [hF, norm_mul]
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ b r / (1 + r) ^ 2)]
      exact (hin (fun s => ‖u s‖) r hr).symm
  rw [intervalIntegral.integral_of_le hv.1]
  calc _ = ∫ r in Ioi (0 : ℝ), ∫ s in Ioc (0 : ℝ) v, F (s, r) :=
        setIntegral_congr_fun measurableSet_Ioi fun r hr => (hin u r hr).symm
    _ = ∫ s in Ioc (0 : ℝ) v, ∫ r in Ioi (0 : ℝ), F (s, r) := (integral_integral_swap hFi).symm
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hs0 : 0 < s := hs.1
        simp only [SS]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
        have h0 : (0 : ℝ) < 1 + r := by linarith
        simp only [hF, hu, wS]
        have e2 : (1 + r) ^ (δ - 2) = (1 + r) ^ δ / (1 + r) ^ 2 := by
          rw [Real.rpow_sub h0]; norm_num
        rw [Real.div_rpow hs0.le h0.le, e2, Real.rpow_neg h0.le]
        have := (Real.rpow_pos_of_pos h0 δ).ne'
        field_simp

/-- For every `x ∈ X` the function `T_B x` lies in `X`, with a uniform bound. -/
lemma exists_image {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    ∃ y : X, EqOn (toFun δ y) (TB (toFun δ x)) (Icc 0 1) ∧ ‖y‖ ≤ bmass.toReal * ‖x‖ := by
  have hgm : Measurable (x.2 : ℝ → ℝ) := (Lp.stronglyMeasurable x.2).measurable
  have hgL := Lp.memLp x.2
  have hSn := SS_eLpNorm h1 hgm
  have hSL : MemLp (SS δ x.2) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨(SS_measurable hgm).aestronglyMeasurable,
      hSn.trans_lt (ENNReal.mul_lt_top bmass_lt_top hgL.2)⟩
  set N0 := ∫ r in Ioi (0 : ℝ), b r / (1 + r) with hN0
  have hN0' : |N0| ≤ bmass.toReal := by
    have e : bmass.toReal = ∫ r in Ioi (0 : ℝ), b r := by
      rw [integral_eq_lintegral_of_nonneg_ae _ NonrealZero.b_integrable.1]
      · rfl
      · exact (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) =>
          NonrealZero.b_nonneg hr.le
    rw [e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le NonrealZero.b_integrable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr : (0 : ℝ) < r := hr
    have := NonrealZero.b_nonneg hr.le
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self this (by linarith)
  refine ⟨(x.1 * N0, hSL.toLp _), fun v hv => ?_, ?_⟩
  · have e1 : ∫ s in (0 : ℝ)..v, s ^ (-δ) * (hSL.toLp _ : ℝ → ℝ) s =
        ∫ s in (0 : ℝ)..v, s ^ (-δ) * SS δ x.2 s := by
      refine integral_congr_Ioo ?_ hv
      filter_upwards [hSL.coeFn_toLp] with s hs
      rw [hs]
    change x.1 * N0 + ∫ s in (0 : ℝ)..v, s ^ (-δ) * (hSL.toLp _ : ℝ → ℝ) s = _
    rw [e1, ← SS_primitive h1 hgm hgL hv, TB, hN0, ← integral_const_mul, ← integral_add]
    · refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [toFun]; ring
    · exact b_div_integrable.const_mul _
    · have hc : ContinuousOn (fun t => toFun δ x t - x.1) (Icc 0 1) :=
        (toFun_continuousOn h1 x).sub continuousOn_const
      refine (TB_integrable hc hv).congr_fun (fun r _ => ?_) measurableSet_Ioi
      simp only [toFun, add_sub_cancel_left]
  · rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_mul, mul_comm]
      exact mul_le_mul hN0' (norm_fst_le x) (norm_nonneg _) ENNReal.toReal_nonneg
    · rw [Lp.norm_toLp]
      refine (ENNReal.toReal_mono (ENNReal.mul_lt_top bmass_lt_top hgL.2).ne hSn).trans ?_
      rw [ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (norm_snd_le x) ENNReal.toReal_nonneg

/-- **Section 4.2:** `T_B` is a bounded operator on `X`. -/
theorem exists_TB {δ : ℝ} (h1 : δ < 1 / 2) : ∃ T : X →L[ℝ] X, RepTB δ T := by
  choose f hf hb using exists_image (δ := δ) h1
  refine ⟨LinearMap.mkContinuous
    { toFun := f
      map_add' := fun x y => toFun_injective h1 fun v hv => ?_
      map_smul' := fun k x => toFun_injective h1 fun v hv => ?_ } bmass.toReal hb,
    fun x => hf x⟩
  · rw [hf _ hv, toFun_add h1 _ _ hv, TB_congr (toFun_add h1 x y) hv,
      TB_add (toFun_continuousOn h1 x) (toFun_continuousOn h1 y) hv]
    simp only [hf x hv, hf y hv]
  · rw [hf _ hv, TB_congr (toFun_smul δ k x) hv, TB_const_mul, RingHom.id_apply,
      toFun_smul δ k _ hv]
    simp only [hf x hv]

end AIM397.BridgeS4
