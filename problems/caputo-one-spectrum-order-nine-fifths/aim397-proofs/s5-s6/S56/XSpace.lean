import AIM397.Assembly
import AIM397.Sanity
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The space `X`: evaluation, products, compositions with affine maps, measurability
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly

/-- Lebesgue measure on `(0,1)`. -/
noncomputable abbrev I01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

lemma toFun_toLp (δ : ℝ) (a : ℝ) {g : ℝ → ℝ} (hg : MemLp g 2 I01) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    toFun δ (a, hg.toLp g) t = a + ∫ s in (0 : ℝ)..t, s ^ (-δ) * g s := by
  have e : ∫ s in (0 : ℝ)..t, s ^ (-δ) * (hg.toLp _ : ℝ → ℝ) s =
      ∫ s in (0 : ℝ)..t, s ^ (-δ) * g s := by
    apply intervalIntegral.integral_congr_ae
    have h := ae_restrict_iff' measurableSet_Ioo |>.1 hg.coeFn_toLp
    have hn : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [h, hn] with s hs hs1 hst
    rw [uIoc_of_le ht.1] at hst
    rw [hs ⟨hst.1, lt_of_le_of_ne (hst.2.trans ht.2) hs1⟩]
  simp only [toFun, e]

/-! ## Evaluation -/

lemma memLp_wt {δ : ℝ} (h1 : δ < 1 / 2) (t : ℝ) :
    MemLp ((Iio t).indicator fun s : ℝ => s ^ (-δ)) 2 I01 :=
  (memLp_weight h1).indicator measurableSet_Iio

/-- Evaluation at `t ∈ [0,1]` as a continuous linear functional on `X`. -/
noncomputable def evL {δ : ℝ} (h1 : δ < 1 / 2) (t : ℝ) : X →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _ +
    (innerSL ℝ ((memLp_wt h1 t).toLp _)).comp (ContinuousLinearMap.snd ℝ ℝ _)

lemma evL_apply {δ : ℝ} (h1 : δ < 1 / 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : X) :
    evL h1 t x = toFun δ x t := by
  simp only [evL, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply, toFun]
  congr 1
  rw [L2.inner_def, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have : ∫ s in Ioo 0 t, s ^ (-δ) * x.2 s =
      ∫ s in Ioo (0 : ℝ) 1, (Iio t).indicator (fun s => s ^ (-δ) * x.2 s) s := by
    rw [setIntegral_indicator measurableSet_Iio]
    congr 2
    ext s; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans_le ht.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [this]
  refine integral_congr_ae ((memLp_wt h1 t).coeFn_toLp.mono fun s hs => ?_)
  dsimp only
  rw [hs]
  by_cases h : s ∈ Iio t <;> simp [h, mul_comm]

/-- A constant with `|p(t)| ≤ K ‖p‖`. -/
noncomputable def KX {δ : ℝ} (h1 : δ < 1 / 2) : ℝ := 1 + ‖(memLp_weight h1).toLp _‖

lemma KX_one {δ : ℝ} (h1 : δ < 1 / 2) : 1 ≤ KX h1 := le_add_of_nonneg_right (norm_nonneg _)

lemma norm_evL {δ : ℝ} (h1 : δ < 1 / 2) (t : ℝ) : ‖evL h1 t‖ ≤ KX h1 := by
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.norm_fst_le ..) ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm]
  have h2 : ‖(memLp_wt h1 t).toLp _‖ ≤ ‖(memLp_weight h1).toLp _‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(memLp_wt h1 t).coeFn_toLp, (memLp_weight h1).coeFn_toLp] with s a b
    rw [a, b]
    exact norm_indicator_le_norm_self _ _
  calc _ ≤ ‖(memLp_weight h1).toLp _‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_snd_le ..
    _ = _ := mul_one _

lemma toFun_bound {δ : ℝ} (h1 : δ < 1 / 2) (x : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |toFun δ x t| ≤ KX h1 * ‖x‖ := by
  rw [← evL_apply h1 ht]
  exact ((evL h1 t).le_opNorm x).trans (by gcongr; exact norm_evL h1 t)

/-! ## Functions in `X` with a bound `s` for the sup and `d` for `‖t^δ f'‖₂` -/

/-- `f` is (on `[0,1]`) in `X`, with `|f| ≤ s` and `‖t^δ f'‖₂ ≤ d`. -/
def InX (δ : ℝ) (f : ℝ → ℝ) (s d : ℝ) : Prop :=
  ∃ y : X, EqOn (toFun δ y) f (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ s) ∧ ‖y.2‖ ≤ d

lemma InX.congr {δ : ℝ} {f g : ℝ → ℝ} {s d : ℝ} (h : InX δ f s d) (hg : EqOn f g (Icc 0 1)) :
    InX δ g s d := by
  obtain ⟨y, h1, h2, h3⟩ := h
  exact ⟨y, h1.trans hg, fun t ht => hg ht ▸ h2 t ht, h3⟩

lemma InX.mono {δ : ℝ} {f : ℝ → ℝ} {s d d' : ℝ} (h : InX δ f s d) (hd : d ≤ d') :
    InX δ f s d' := by
  obtain ⟨y, h1, h2, h3⟩ := h
  exact ⟨y, h1, h2, h3.trans hd⟩

lemma InX.exists_norm_le {δ : ℝ} {f : ℝ → ℝ} {s d : ℝ} (h : InX δ f s d) :
    ∃ y : X, EqOn (toFun δ y) f (Icc 0 1) ∧ ‖y‖ ≤ max s d := by
  obtain ⟨y, h1, h2, h3⟩ := h
  refine ⟨y, h1, ?_⟩
  rw [Prod.norm_def]
  refine max_le_max ?_ h3
  have := h2 0 (by simp)
  rwa [← h1 (by simp), toFun, intervalIntegral.integral_same, add_zero] at this

lemma InX.toFun {δ : ℝ} (h1 : δ < 1 / 2) (x : X) : InX δ (toFun δ x) (KX h1 * ‖x‖) ‖x‖ :=
  ⟨x, fun _ _ => rfl, fun _ ht => toFun_bound h1 x ht, norm_snd_le x⟩

lemma InX.const (δ a : ℝ) : InX δ (fun _ => a) |a| 0 :=
  ⟨(a, 0), fun t ht => by
    have := toFun_toLp δ a (g := 0) MemLp.zero ht
    simpa using this, fun _ _ => le_rfl, by simp⟩

lemma InX.mul {δ : ℝ} (h1 : δ < 1 / 2) {f g : ℝ → ℝ} {s d s' d' : ℝ} (hf : InX δ f s d)
    (hg : InX δ g s' d') : InX δ (fun t => f t * g t) (s * s') (s * d' + s' * d) := by
  obtain ⟨x, hx, hs, hd⟩ := hf
  obtain ⟨y, hy, hs', hd'⟩ := hg
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0 (by simp))
  have hs0' : 0 ≤ s' := (abs_nonneg _).trans (hs' 0 (by simp))
  set F := Assembly.toFun δ x
  set G := Assembly.toFun δ y
  have mF : AEStronglyMeasurable F I01 :=
    ((toFun_continuousOn h1 x).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have mG : AEStronglyMeasurable G I01 :=
    ((toFun_continuousOn h1 y).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have b1 : ∀ᵐ t ∂I01, ‖F t * y.2 t‖ ≤ s * ‖y.2 t‖ := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht => ?_)
    rw [norm_mul, hx (Ioo_subset_Icc_self ht)]
    gcongr
    exact hs t (Ioo_subset_Icc_self ht)
  have b2 : ∀ᵐ t ∂I01, ‖G t * x.2 t‖ ≤ s' * ‖x.2 t‖ := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht => ?_)
    rw [norm_mul, hy (Ioo_subset_Icc_self ht)]
    gcongr
    exact hs' t (Ioo_subset_Icc_self ht)
  have m1 : MemLp (fun t => F t * y.2 t) 2 I01 :=
    (Lp.memLp y.2).of_le_mul (mF.mul (Lp.aestronglyMeasurable _)) b1
  have m2 : MemLp (fun t => G t * x.2 t) 2 I01 :=
    (Lp.memLp x.2).of_le_mul (mG.mul (Lp.aestronglyMeasurable _)) b2
  refine ⟨(F 0 * G 0, (m1.add m2).toLp _), fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [toFun_toLp δ _ _ ht]
    have hac := ((toFun_ac h1 x).mono (sub_interval ht)).integral_deriv_mul_eq_sub
      ((toFun_ac h1 y).mono (sub_interval ht))
    have e : ∫ r in (0 : ℝ)..t, r ^ (-δ) * ((fun t => F t * y.2 t) + fun t => G t * x.2 t) r =
        ∫ r in (0 : ℝ)..t, deriv F r * G r + F r * deriv G r := by
      apply intervalIntegral.integral_congr_ae
      have hn : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [toFun_hasDerivAt h1 x, toFun_hasDerivAt h1 y, hn] with r h2 h3 hr hrt
      rw [uIoc_of_le ht.1] at hrt
      have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hrt.1, lt_of_le_of_ne (hrt.2.trans ht.2) hr⟩
      rw [(h2 hr).deriv, (h3 hr).deriv]
      simp only [Pi.add_apply]; ring
    rw [e, hac]; dsimp only; rw [← hx ht, ← hy ht]; ring
  · rw [abs_mul]
    exact mul_le_mul (hs t ht) (hs' t ht) (abs_nonneg _) hs0
  · rw [MemLp.toLp_add m1 m2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := y.2) (c := s) ?_).trans (by gcongr)
      filter_upwards [m1.coeFn_toLp, b1] with t h2 h3
      rwa [h2]
    · refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := x.2) (c := s') ?_).trans (by gcongr)
      filter_upwards [m2.coeFn_toLp, b2] with t h2 h3
      rwa [h2]

lemma InX.prod {δ : ℝ} (h1 : δ < 1 / 2) {ι : Type*} (J : Finset ι) {f : ι → ℝ → ℝ} {s : ι → ℝ}
    {ω : ℝ} (h : ∀ i ∈ J, InX δ (f i) (s i) (ω * s i)) :
    InX δ (fun t => ∏ i ∈ J, f i t) (∏ i ∈ J, s i) (J.card * ω * ∏ i ∈ J, s i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using InX.const δ 1
  | insert i J hi ih =>
    have := (h i (Finset.mem_insert_self _ _)).mul h1
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine this.mono (le_of_eq ?_)
    push_cast; ring

/-- Composition with an affine map `[0,1] → [0,1]`. -/
lemma InX.comp_affine {δ : ℝ} (h1 : δ < 1 / 2) {f : ℝ → ℝ} {s d : ℝ}
    (hf : InX δ f s d) (q m : ℝ) (hm : ∀ t ∈ Icc (0 : ℝ) 1, q + m * t ∈ Icc (0 : ℝ) 1) {ω : ℝ}
    (hω : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < q + m * t → t ^ δ * (q + m * t) ^ (-δ) ≤ ω) (hω0 : 0 ≤ ω) :
    InX δ (fun t => f (q + m * t)) s (ω * d) := by
  obtain ⟨x, hx, hs, hd⟩ := hf
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  rcases eq_or_ne m 0 with rfl | hm0
  · have := (InX.const δ (f q)).mono (d' := ω * d) (by positivity)
    obtain ⟨y, h2, h3, h4⟩ := this
    refine ⟨y, by simpa using h2, fun t ht => ?_, h4⟩
    exact hs _ (hm t ht)
  have hq0 := hm 0 (by simp)
  have hq1 := hm 1 (by simp)
  have hm1 : |m| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hq0.1, hq0.2, hq1.1, hq1.2]
  have hio : ∀ t ∈ Ioo (0 : ℝ) 1, q + m * t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have e1 : q + m * t = (1 - t) * q + t * (q + m) := by ring
    have h2 : 0 ≤ q := by simpa using hq0.1
    have h3 : q ≤ 1 := by simpa using hq0.2
    have h4 : 0 ≤ q + m := by simpa using hq1.1
    have h5 : q + m ≤ 1 := by simpa using hq1.2
    obtain ⟨ht0, ht1⟩ := ht
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  -- the change of variables
  have hcv : ∀ F : ℝ → ENNReal, Measurable F →
      ENNReal.ofReal |m| * ∫⁻ t, F (q + m * t) ∂I01 ≤ ∫⁻ u, F u ∂I01 := by
    intro F hF
    have hmap : Measure.map (fun t => q + m * t) volume = ENNReal.ofReal |m⁻¹| • volume := by
      have : (fun t : ℝ => q + m * t) = (fun u => q + u) ∘ fun t => m * t := rfl
      rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hm0,
        Measure.map_smul, map_add_left_eq_self]
    have h2 : ∫⁻ t, F (q + m * t) ∂I01 ≤
        ∫⁻ t, (Ioo (0 : ℝ) 1).indicator F (q + m * t) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun t => ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp [ht, hio t ht]
      · simp [ht]
    have h3 : ∫⁻ t, (Ioo (0 : ℝ) 1).indicator F (q + m * t) =
        ENNReal.ofReal |m⁻¹| * ∫⁻ u, F u ∂I01 := by
      rw [← lintegral_map (f := (Ioo (0 : ℝ) 1).indicator F) (g := fun t => q + m * t)
        (hF.indicator measurableSet_Ioo) (by fun_prop), hmap, lintegral_smul_measure,
        lintegral_indicator measurableSet_Ioo, smul_eq_mul]
    calc _ ≤ ENNReal.ofReal |m| * (ENNReal.ofReal |m⁻¹| * ∫⁻ u, F u ∂I01) := by
          gcongr; exact h2.trans h3.le
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hm0]
          simp
  -- a measurable representative
  obtain ⟨g, hgm, hg⟩ := (Lp.aestronglyMeasurable x.2).aemeasurable
  have hxg : MemLp g 2 I01 := (Lp.memLp x.2).ae_eq hg
  let G : ℝ → ℝ := fun t => t ^ δ * (q + m * t) ^ (-δ) * m * g (q + m * t)
  have hGm : Measurable G := by fun_prop
  have hGb : ∀ t ∈ Ioo (0 : ℝ) 1, |G t| ≤ ω * |m| * |g (q + m * t)| := by
    intro t ht
    have h2 := (hio t ht).1
    simp only [G]
    rw [abs_mul, abs_mul]
    gcongr
    rw [abs_of_nonneg (by have := ht.1; positivity)]
    exact hω t ht h2
  have hGL : eLpNorm G 2 I01 ≤ ENNReal.ofReal ω * eLpNorm g 2 I01 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)]
    have h2 : ∫⁻ t, ‖G t‖ₑ ^ (2 : ENNReal).toReal ∂I01 ≤ ENNReal.ofReal ω ^ (2 : ENNReal).toReal *
        ∫⁻ t, ‖g t‖ₑ ^ (2 : ENNReal).toReal ∂I01 := by
      calc _ ≤ ∫⁻ t, ENNReal.ofReal ω ^ (2 : ENNReal).toReal *
            (ENNReal.ofReal |m| * ‖g (q + m * t)‖ₑ ^ (2 : ENNReal).toReal) ∂I01 := by
            refine setLIntegral_mono (by fun_prop) fun t ht => ?_
            simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
            have h3 : ‖G t‖ₑ ≤ ENNReal.ofReal ω * ENNReal.ofReal |m| * ‖g (q + m * t)‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hω0,
                ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (hGb t ht)
            calc _ ≤ (ENNReal.ofReal ω * ENNReal.ofReal |m| * ‖g (q + m * t)‖ₑ) ^ 2 := by gcongr
              _ = ENNReal.ofReal ω ^ 2 * ((ENNReal.ofReal |m| * ENNReal.ofReal |m|) *
                  ‖g (q + m * t)‖ₑ ^ 2) := by ring
              _ ≤ _ := by
                gcongr
                calc _ ≤ ENNReal.ofReal |m| * 1 := by
                      gcongr; exact ENNReal.ofReal_le_one.2 hm1
                  _ = _ := mul_one _
        _ = ENNReal.ofReal ω ^ (2 : ENNReal).toReal *
            (ENNReal.ofReal |m| * ∫⁻ t, ‖g (q + m * t)‖ₑ ^ (2 : ENNReal).toReal ∂I01) := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
        _ ≤ _ := by
            gcongr
            exact hcv (fun u => ‖g u‖ₑ ^ (2 : ENNReal).toReal) (by fun_prop)
    calc _ ≤ (ENNReal.ofReal ω ^ (2 : ENNReal).toReal *
        ∫⁻ t, ‖g t‖ₑ ^ (2 : ENNReal).toReal ∂I01) ^ (1 / (2 : ENNReal).toReal) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by simp), ← ENNReal.rpow_mul]
        simp
  have hGM : MemLp G 2 I01 := ⟨hGm.aestronglyMeasurable, hGL.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxg.2)⟩
  refine ⟨(f q, hGM.toLp _), fun t ht => ?_, fun t ht => hs _ (hm t ht), ?_⟩
  · rw [toFun_toLp δ _ _ ht]
    have hq : q ∈ Icc (0 : ℝ) 1 := by simpa using hq0
    have hii := integrable_weight h1 (Lp.memLp x.2)
    have hsub : ∀ u ∈ Icc (0 : ℝ) 1, uIcc 0 u ⊆ uIcc (0 : ℝ) 1 := fun u hu => sub_interval hu
    have e1 : f (q + m * t) - f q = ∫ r in q..(q + m * t), r ^ (-δ) * x.2 r := by
      rw [← hx (hm t ht), ← hx hq, Assembly.toFun, Assembly.toFun,
        ← intervalIntegral.integral_interval_sub_left (hii.mono_set (hsub _ (hm t ht)))
          (hii.mono_set (hsub _ hq))]
      ring
    have hgae := (ae_restrict_iff' measurableSet_Ioo).1 hg
    have e2 : ∫ r in q..(q + m * t), r ^ (-δ) * x.2 r = ∫ r in q..(q + m * t), r ^ (-δ) * g r := by
      apply intervalIntegral.integral_congr_ae
      have hn : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [hgae, hn] with r h2 h3 hr
      have hr' : r ∈ uIoc 0 1 := by
        rcases mem_uIoc.1 hr with h | h
        · exact mem_uIoc.2 (.inl ⟨hq.1.trans_lt h.1, h.2.trans (hm t ht).2⟩)
        · exact mem_uIoc.2 (.inl ⟨(hm t ht).1.trans_lt h.1, h.2.trans hq.2⟩)
      rw [uIoc_of_le zero_le_one] at hr'
      rw [h2 ⟨hr'.1, lt_of_le_of_ne hr'.2 h3⟩]
    have e3 : ∫ r in (0 : ℝ)..t, r ^ (-δ) * G r =
        ∫ r in (0 : ℝ)..t, m * ((q + m * r) ^ (-δ) * g (q + m * r)) := by
      apply intervalIntegral.integral_congr_ae
      refine .of_forall fun r hr => ?_
      rw [uIoc_of_le ht.1] at hr
      have : r ^ (-δ) * r ^ δ = 1 := by rw [← Real.rpow_add hr.1]; simp
      simp only [G]
      linear_combination ((q + m * r) ^ (-δ) * m * g (q + m * r)) * this
    rw [e3, intervalIntegral.integral_const_mul, ← smul_eq_mul (a := m),
      intervalIntegral.smul_integral_comp_add_mul (fun u => u ^ (-δ) * g u) m q, mul_zero, add_zero,
      ← e2, ← e1]
    ring
  · rw [Lp.norm_toLp]
    have h2 : ‖x.2‖ = (eLpNorm g 2 I01).toReal := by rw [Lp.norm_def, eLpNorm_congr_ae hg]
    refine (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxg.2).ne hGL).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hω0, ← h2]
    gcongr

/-- `t ↦ q + m t` itself. -/
lemma InX.affine {δ : ℝ} (h0 : 0 < δ) (q m : ℝ)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, q + m * t ∈ Icc (0 : ℝ) 1) :
    InX δ (fun t => q + m * t) 1 1 := by
  have hb : ∀ᵐ t ∂I01, ‖m * t ^ δ‖ ≤ 1 := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht => ?_)
    have hq0 := hm 0 (by simp)
    have hq1 := hm 1 (by simp)
    have hm1 : |m| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hq0.1, hq0.2, hq1.1, hq1.2]
    have h2 := Real.rpow_le_one ht.1.le ht.2.le h0.le
    have h3 := Real.rpow_nonneg ht.1.le δ
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3]
    exact mul_le_one₀ hm1 h3 h2
  have hM : MemLp (fun t : ℝ => m * t ^ δ) 2 I01 :=
    MemLp.of_bound (by fun_prop) 1 hb
  refine ⟨(q, hM.toLp _), fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [toFun_toLp δ _ _ ht]
    have : ∫ r in (0 : ℝ)..t, r ^ (-δ) * (m * r ^ δ) = ∫ _ in (0 : ℝ)..t, m := by
      apply intervalIntegral.integral_congr_ae
      refine .of_forall fun r hr => ?_
      rw [uIoc_of_le ht.1] at hr
      have : r ^ (-δ) * r ^ δ = 1 := by rw [← Real.rpow_add hr.1]; simp
      linear_combination m * this
    rw [this]; simp [mul_comm]
  · exact abs_le.2 ⟨by linarith [(hm t ht).1], (hm t ht).2⟩
  · have := Lp.norm_le_of_ae_bound (f := hM.toLp _) zero_le_one
      ((hM.coeFn_toLp.and hb).mono fun t h2 => by rw [h2.1]; exact h2.2)
    have hu : (measureUnivNNReal I01 : ℝ) = 1 := by simp [measureUnivNNReal]
    simpa [hu] using this

/-! ## Measurability of `X`-valued maps -/

/-- An `X`-valued map is a.e. measurable once its values at the points of `[0,1]` are. -/
lemma aemeasurable_X {δ : ℝ} (h1 : δ < 1 / 2) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ψ : Ω → X} (h : ∀ t ∈ Icc (0 : ℝ) 1, AEMeasurable (fun z => toFun δ (Ψ z) t) μ) :
    AEStronglyMeasurable Ψ μ := by
  let S := Icc (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)
  have hS : S.Countable := (countable_range _).mono inter_subset_right
  have : Countable S := hS.to_subtype
  let j : X → (S → ℝ) := fun x t => evL h1 t x
  have hj : Continuous j := by fun_prop
  have hinj : Function.Injective j := by
    intro x y hxy
    refine toFun_injective h1 ?_
    have hd : Icc (0 : ℝ) 1 ⊆ closure S := by
      intro t ht
      have h2 : Icc (0 : ℝ) 1 = closure (Ioo 0 1) := (closure_Ioo zero_ne_one).symm
      rw [h2] at ht
      refine closure_minimal ?_ isClosed_closure ht
      have := Dense.open_subset_closure_inter (Rat.denseRange_cast (𝕜 := ℝ))
        (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
      exact this.trans (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))
    refine EqOn.of_subset_closure (s := S) (fun t ht => ?_) (toFun_continuousOn h1 x)
      (toFun_continuousOn h1 y) inter_subset_left hd
    have := congrFun hxy ⟨t, ht⟩
    simpa [j, evL_apply h1 ht.1] using this
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  borelize X
  have he := hj.measurableEmbedding hinj
  refine AEMeasurable.aestronglyMeasurable (he.aemeasurable_comp_iff.1 ?_)
  refine aemeasurable_pi_lambda _ fun t => ?_
  refine (h t t.2.1).congr (.of_forall fun z => ?_)
  simp [j, evL_apply h1 t.2.1]

end AIM397.S56
