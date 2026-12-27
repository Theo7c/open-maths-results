import AIM397.Interface
import S9.Decay

/-! # Section 9, step 4: tools for 9.2

The paper convolves measures.  Here the same bookkeeping is done with functions:
* `RL_laplace`: `∫_0^∞ e^{-ρv} I^κ f = ρ^{-κ} ∫_0^1 e^{-ρs} f` for `f` on `(0,1)`;
* `RL_tail`: the part over `v ≥ 1` is at most `e^{1-ρ}‖f‖_1`, with no loss in `κ`;
* `mu_L1`, `mu_laplace`: what the measures `P`, `N` of `Sec5` give for `E_n(p)`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.S9

open AIM397.NonrealZero AIM397.Assembly

noncomputable def cut (f : ℝ → ℝ) : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator f

lemma cut_integrable {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) : Integrable (cut f) :=
  (integrable_indicator_iff measurableSet_Ioo).2 hf

lemma RL_cut (κ : ℝ) (f : ℝ → ℝ) {v : ℝ} (hv : v ≤ 1) : RL κ (cut f) v = RL κ f v := by
  rw [RL, RL]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hm : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le hv⟩
  simp only [cut]
  rw [indicator_of_mem hm]

lemma int_cut (f g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), g s * cut f s = ∫ s in Ioo (0 : ℝ) 1, g s * f s := by
  have e : ∀ s, g s * cut f s = (Ioo (0 : ℝ) 1).indicator (fun s => g s * f s) s := fun s => by
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [cut, indicator_of_mem hs, indicator_of_mem hs]
    · rw [cut, indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]

theorem RL_laplace {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun v => Real.exp (-(ρ * v)) * RL κ (cut f) v) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), Real.exp (-(ρ * v)) * RL κ (cut f) v =
        ρ ^ (-κ) * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-(ρ * s)) * f s := by
  have hG := Real.Gamma_pos_of_pos hκ
  set f₁ : ℝ → ℝ := fun s => Real.exp (-(ρ * s)) * cut f s with hf₁
  set g : ℝ → ℝ := fun t => t ^ (κ - 1) * Real.exp (-(ρ * t)) with hg
  have i1 : IntegrableOn f₁ (Ioi 0) := by
    refine Integrable.mono' (cut_integrable hf).norm.integrableOn
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(ρ * s))).aestronglyMeasurable.mul
        (cut_integrable hf).1.restrict) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    have hs : (0 : ℝ) < s := hs
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
  have hgI := Real.integral_rpow_mul_exp_neg_mul_Ioi hκ hρ
  have i2 : IntegrableOn g (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hg, hgI]; positivity
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ∫ t in (0 : ℝ)..x, ContinuousLinearMap.mul ℝ ℝ (f₁ t) (g (x - t)) =
      Real.Gamma κ * (Real.exp (-(ρ * x)) * RL κ (cut f) x) := by
    intro x hx
    have hx : (0 : ℝ) < x := hx
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, RL]
    have e : ∀ t : ℝ, ContinuousLinearMap.mul ℝ ℝ (f₁ t) (g (x - t)) =
        Real.exp (-(ρ * x)) * ((x - t) ^ (κ - 1) * cut f t) := fun t => by
      rw [ContinuousLinearMap.mul_apply', hf₁, hg]
      have : Real.exp (-(ρ * x)) = Real.exp (-(ρ * t)) * Real.exp (-(ρ * (x - t))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    simp_rw [e]
    rw [integral_const_mul]
    field_simp
  have h1 := integrable_posConvolution (μ := volume) (ν := volume) i1 i2 (ContinuousLinearMap.mul ℝ ℝ)
  have h2 := integral_posConvolution (μ := volume) (ν := volume) i1 i2 (ContinuousLinearMap.mul ℝ ℝ)
  constructor
  · have h3 : IntegrableOn (fun x => Real.Gamma κ * (Real.exp (-(ρ * x)) * RL κ (cut f) x)) (Ioi 0) := by
      refine (h1.integrableOn (s := Ioi 0)).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [posConvolution]
      rw [indicator_of_mem hx, hpt x hx]
    refine (h3.const_mul (Real.Gamma κ)⁻¹).congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [inv_mul_cancel_left₀ hG.ne']
  · rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
      ContinuousLinearMap.mul_apply', hgI, hf₁, int_cut f (fun s => Real.exp (-(ρ * s)))] at h2
    refine mul_left_cancel₀ hG.ne' (h2.trans ?_)
    rw [one_div, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]; ring

lemma RL_abs {κ : ℝ} (hκ : 0 < κ) (f : ℝ → ℝ) (v : ℝ) :
    |RL κ f v| ≤ RL κ (fun s => |f s|) v := by
  have hG := Real.Gamma_pos_of_pos hκ
  rw [RL, RL, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]

lemma cut_abs (f : ℝ → ℝ) : (fun s => |cut f s|) = cut fun s => |f s| := by
  funext s
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · rw [cut, cut, indicator_of_mem hs, indicator_of_mem hs]
  · rw [cut, cut, indicator_of_notMem hs, indicator_of_notMem hs, abs_zero]

/-- `∫_0^∞ e^{-v} I^κ|f| ≤ ‖f‖_1`. -/
lemma RL_mass {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v ≤
      ∫ s in Ioo (0 : ℝ) 1, |f s| := by
  rw [(RL_laplace hκ one_pos hf.abs).2, Real.one_rpow, one_mul]
  refine setIntegral_mono_on ?_ hf.abs measurableSet_Ioo fun s hs => ?_
  · refine Integrable.mono' hf.abs
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(1 * s))).aestronglyMeasurable.mul hf.abs.1) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (abs_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hs.1]))
  · exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hs.1]))

lemma RL_pt {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) (f : ℝ → ℝ) {v₀ v : ℝ} (_h0 : 0 ≤ v₀) (hv : v₀ ≤ v) :
    |Real.exp (-(ρ * v)) * RL κ (cut f) v| ≤
      Real.exp (-((ρ - 1) * v₀)) * (Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v) := by
  have h := RL_abs hκ (cut f) v
  rw [cut_abs] at h
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) h (abs_nonneg _) (Real.exp_pos _).le
  nlinarith

/-- The part over `v ≥ 1`. -/
theorem RL_tail {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    |(∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * RL κ f v) -
      ρ ^ (-κ) * ∫ s in Ioo (0 : ℝ) 1, Real.exp (-(ρ * s)) * f s| ≤
        Real.exp (1 - ρ) * ∫ s in Ioo (0 : ℝ) 1, |f s| := by
  obtain ⟨i1, h1⟩ := RL_laplace hκ (by linarith : 0 < ρ) hf
  obtain ⟨j1, -⟩ := RL_laplace hκ one_pos hf.abs
  have e1 : ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * RL κ f v =
      ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * RL κ (cut f) v :=
    setIntegral_congr_fun measurableSet_Ioo fun v hv => by
      rw [RL_cut κ f hv.2.le]
  have hU : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext v; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro h; rcases lt_or_ge v 1 with h1 | h1
      exacts [Or.inl ⟨h, h1⟩, Or.inr h1]
    · rintro (h | h); exacts [h.1, by linarith]
  have hsub : Ici (1 : ℝ) ⊆ Ioi 0 := by rw [hU]; exact subset_union_right
  have h2 := setIntegral_union (f := fun v => Real.exp (-(ρ * v)) * RL κ (cut f) v)
    (Set.disjoint_left.2 fun v hv hv' => absurd hv.2 (not_lt.2 hv') : Disjoint (Ioo (0 : ℝ) 1) (Ici 1))
    measurableSet_Ici (i1.mono_set Ioo_subset_Ioi_self) (i1.mono_set hsub)
  rw [← hU] at h2
  rw [e1, ← h1, h2, sub_add_cancel_left, abs_neg]
  have hnn : ∀ v, 0 ≤ Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v := fun v => by
    have := (abs_nonneg _).trans (RL_abs hκ (cut f) v)
    rw [cut_abs] at this
    positivity
  calc _ ≤ ∫ v in Ici (1 : ℝ), Real.exp (1 - ρ) *
        (Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((j1.mono_set hsub).const_mul _) ?_
        refine (ae_restrict_mem measurableSet_Ici).mono fun v hv => ?_
        have h := RL_pt hκ hρ f zero_le_one (show (1 : ℝ) ≤ v from hv)
        rwa [mul_one, neg_sub] at h
    _ = Real.exp (1 - ρ) * ∫ v in Ici (1 : ℝ),
          Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v := integral_const_mul _ _
    _ ≤ Real.exp (1 - ρ) * ∫ v in Ioi (0 : ℝ),
          Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact setIntegral_mono_set j1 (Eventually.of_forall hnn) hsub.eventuallyLE
    _ ≤ _ := by gcongr; exact RL_mass hκ hf

/-- The part over `(0,1)` is absolutely integrable, with a bound free of `κ`. -/
theorem RL_near {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun v => Real.exp (-(ρ * v)) * RL κ f v) (Ioo 0 1) ∧
      ∫ v in Ioo (0 : ℝ) 1, |Real.exp (-(ρ * v)) * RL κ f v| ≤ ∫ s in Ioo (0 : ℝ) 1, |f s| := by
  obtain ⟨i1, -⟩ := RL_laplace hκ (by linarith : 0 < ρ) hf
  obtain ⟨j1, -⟩ := RL_laplace hκ one_pos hf.abs
  have e1 : ∀ v ∈ Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * RL κ (cut f) v =
      Real.exp (-(ρ * v)) * RL κ f v := fun v hv => by rw [RL_cut κ f hv.2.le]
  have i2 : IntegrableOn (fun v => Real.exp (-(ρ * v)) * RL κ f v) (Ioo 0 1) :=
    (i1.mono_set Ioo_subset_Ioi_self).congr_fun e1 measurableSet_Ioo
  refine ⟨i2, ?_⟩
  have hnn : ∀ v, 0 ≤ Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v := fun v => by
    have := (abs_nonneg _).trans (RL_abs hκ (cut f) v)
    rw [cut_abs] at this
    positivity
  calc _ ≤ ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v := by
        refine setIntegral_mono_on i2.abs (j1.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
          fun v hv => ?_
        have h := RL_pt hκ hρ f le_rfl hv.1.le
        rwa [mul_zero, neg_zero, Real.exp_zero, one_mul, e1 v hv] at h
    _ ≤ ∫ v in Ioi (0 : ℝ), Real.exp (-(1 * v)) * RL κ (cut fun s => |f s|) v :=
        setIntegral_mono_set j1 (Eventually.of_forall hnn) Ioo_subset_Ioi_self.eventuallyLE
    _ ≤ _ := RL_mass hκ hf

/-! ### The measures of `Sec5` -/

section Mu

variable {P N : Measure ℝ} {f : ℝ → ℝ} {k B : ℝ}

lemma fin_of_total (h : P univ + N univ ≤ ENNReal.ofReal B) :
    IsFiniteMeasure P ∧ IsFiniteMeasure N :=
  ⟨⟨(le_self_add.trans h).trans_lt ENNReal.ofReal_lt_top⟩,
    ⟨(le_add_self.trans h).trans_lt ENNReal.ofReal_lt_top⟩⟩

lemma total_real (hB : 0 ≤ B) (h : P univ + N univ ≤ ENNReal.ofReal B) :
    P.real univ + N.real univ ≤ B := by
  obtain ⟨_, _⟩ := fin_of_total h
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_le_of_le_ofReal hB h

/-- `‖f‖_1 ≤ B/k` when `P - N = -k f dv` on `[0,1)`. -/
theorem mu_L1 (_hk : 0 < k) (hB : 0 ≤ B) (hf : IntegrableOn f (Ioo 0 1))
    (h : P univ + N univ ≤ ENNReal.ofReal B)
    (hd : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ico 0 1 →
      (P s).toReal - (N s).toReal = -k * ∫ v in s, f v) :
    k * ∫ v in Ioo (0 : ℝ) 1, |f v| ≤ B := by
  obtain ⟨_, _⟩ := fin_of_total h
  have ht := total_real hB h
  obtain ⟨g, hg, hfg⟩ := hf.1
  have hgm := hg.measurable
  set S := Ioo (0 : ℝ) 1 ∩ {v | 0 ≤ g v} with hS
  set T := Ioo (0 : ℝ) 1 ∩ {v | g v < 0} with hT
  have mS : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_le measurable_const hgm)
  have mT : MeasurableSet T := measurableSet_Ioo.inter (measurableSet_lt hgm measurable_const)
  have hdis : Disjoint S T := Set.disjoint_left.2 fun v h1 h2 =>
    absurd (show g v < 0 from h2.2) (not_lt.2 h1.2)
  have hU : Ioo (0 : ℝ) 1 = S ∪ T := by
    rw [hS, hT, ← inter_union_distrib_left]
    refine (inter_eq_left.2 fun v _ => ?_).symm
    rcases le_or_gt 0 (g v) with h | h
    exacts [Or.inl h, Or.inr h]
  have sS : S ⊆ Ioo 0 1 := inter_subset_left
  have sT : T ⊆ Ioo 0 1 := inter_subset_left
  have eS : ∫ v in S, |f v| = ∫ v in S, f v := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono sS le_rfl) hfg, ae_restrict_mem mS] with v h1 h2
    rw [h1, abs_of_nonneg h2.2]
  have eT : ∫ v in T, |f v| = -∫ v in T, f v := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono sT le_rfl) hfg, ae_restrict_mem mT] with v h1 h2
    rw [h1, abs_of_neg h2.2]
  have dS := hd S mS (sS.trans Ioo_subset_Ico_self)
  have dT := hd T mT (sT.trans Ioo_subset_Ico_self)
  have b1 : (N S).toReal ≤ N.real univ := measureReal_mono (subset_univ _)
  have b2 : (P T).toReal ≤ P.real univ := measureReal_mono (subset_univ _)
  have n1 : 0 ≤ (P S).toReal := ENNReal.toReal_nonneg
  have n2 : 0 ≤ (N T).toReal := ENNReal.toReal_nonneg
  have key : ∫ v in Ioo (0 : ℝ) 1, |f v| = (∫ v in S, f v) - ∫ v in T, f v := by
    have ha : IntegrableOn (fun v => |f v|) (Ioo 0 1) := hf.abs
    conv_lhs => rw [hU]
    rw [setIntegral_union hdis mT (ha.mono_set sS) (ha.mono_set sT), eS, eT]; ring
  rw [key]
  linarith

/-- The two measures agree on `[0,1)` after moving the density over. -/
lemma mu_eq (h : P univ + N univ ≤ ENNReal.ofReal B) (hf : IntegrableOn f (Ioo 0 1))
    (hd : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ico 0 1 →
      (P s).toReal - (N s).toReal = -k * ∫ v in s, f v) :
    P.restrict (Ico 0 1) +
        (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun v => ENNReal.ofReal (k * f v)) =
      N.restrict (Ico 0 1) +
        (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun v => ENNReal.ofReal (-(k * f v))) := by
  obtain ⟨_, _⟩ := fin_of_total h
  have i1 : IntegrableOn (fun v => k * f v) (Ioo 0 1) := hf.const_mul k
  have f1 := isFiniteMeasure_withDensity_ofReal i1.2
  have f2 := isFiniteMeasure_withDensity_ofReal i1.neg.2
  ext s hs
  have h1 := hd (s ∩ Ico 0 1) (hs.inter measurableSet_Ico) inter_subset_right
  have e1 : ∫ v in s ∩ Ico 0 1, f v = ∫ v in s, f v ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.restrict_restrict hs]
    refine setIntegral_congr_set ?_
    exact (ae_eq_refl s).inter Ioo_ae_eq_Ico.symm
  have h2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (i1.integrableOn (s := s))
  rw [integral_const_mul, ← e1] at h2
  rw [Measure.add_apply, Measure.add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs,
    withDensity_apply _ hs, withDensity_apply _ hs]
  have t1 : ∫⁻ v in s, ENNReal.ofReal (k * f v) ∂(volume.restrict (Ioo (0 : ℝ) 1)) ≠ ⊤ := by
    rw [← withDensity_apply _ hs]; exact measure_ne_top _ _
  have t2 : ∫⁻ v in s, ENNReal.ofReal (-(k * f v)) ∂(volume.restrict (Ioo (0 : ℝ) 1)) ≠ ⊤ := by
    rw [← withDensity_apply _ hs]
    have := f2
    exact measure_ne_top (((volume.restrict (Ioo (0 : ℝ) 1))).withDensity
      fun v => ENNReal.ofReal (-(k * f v))) s
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, t1⟩)
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, t2⟩), ENNReal.toReal_add (measure_ne_top _ _) t1,
    ENNReal.toReal_add (measure_ne_top _ _) t2]
  linarith

lemma laplace_split (Q : Measure ℝ) [IsFiniteMeasure Q] (h0 : Q (Iio 0) = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IntegrableOn (fun v => Real.exp (-(ρ * v))) (Ico 0 1) Q ∧
    |(∫ v, Real.exp (-(ρ * v)) ∂Q) - ∫ v in Ico (0 : ℝ) 1, Real.exp (-(ρ * v)) ∂Q| ≤
      Real.exp (-ρ) * Q.real univ := by
  have hc : Continuous fun v : ℝ => Real.exp (-(ρ * v)) := by fun_prop
  have hae : ∀ᵐ v ∂Q, 0 ≤ v := by
    rw [ae_iff]; simpa [not_le, Iio] using h0
  have hi : Integrable (fun v => Real.exp (-(ρ * v))) Q := by
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (hae.mono fun v hv => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  refine ⟨hi.integrableOn, ?_⟩
  rw [← integral_add_compl measurableSet_Ico hi, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae (C := Real.exp (-ρ)) (measure_lt_top _ _) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ico.compl] with v hv hv'
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : 1 ≤ v := by
      by_contra hlt
      exact hv' ⟨hv, not_le.1 hlt⟩
    exact Real.exp_le_exp.2 (by nlinarith)
  · exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (Real.exp_pos _).le

/-- `∫ e^{-ρv} d(P-N) = -k ∫_0^1 e^{-ρv} f dv + O(e^{-ρ})`, with constant the total mass. -/
theorem mu_laplace (hB : 0 ≤ B) (hf : IntegrableOn f (Ioo 0 1))
    (hP : P (Iio 0) = 0) (hN : N (Iio 0) = 0)
    (h : P univ + N univ ≤ ENNReal.ofReal B)
    (hd : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ico 0 1 →
      (P s).toReal - (N s).toReal = -k * ∫ v in s, f v) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |((∫ v, Real.exp (-(ρ * v)) ∂P) - ∫ v, Real.exp (-(ρ * v)) ∂N) +
      k * ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * f v| ≤ Real.exp (-ρ) * B := by
  obtain ⟨_, _⟩ := fin_of_total h
  have ht := total_real hB h
  obtain ⟨p1, p2⟩ := laplace_split P hP hρ
  obtain ⟨n1, n2⟩ := laplace_split N hN hρ
  set e : ℝ → ℝ := fun v => Real.exp (-(ρ * v)) with he
  have hc : Continuous e := by rw [he]; fun_prop
  have i1 : IntegrableOn (fun v => k * f v) (Ioo 0 1) := hf.const_mul k
  have dens : ∀ g : ℝ → ℝ, IntegrableOn g (Ioo 0 1) →
      Integrable e ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun v => ENNReal.ofReal (g v)) ∧
      IntegrableOn (fun v => max (g v) 0 * e v) (Ioo 0 1) ∧
      ∫ v, e v ∂((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun v => ENNReal.ofReal (g v)) =
        ∫ v in Ioo (0 : ℝ) 1, max (g v) 0 * e v := by
    intro g hg
    have hm : AEMeasurable (fun v => ENNReal.ofReal (g v)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hg.1.aemeasurable.ennreal_ofReal
    have hfin : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)), ENNReal.ofReal (g v) < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hi : IntegrableOn (fun v => max (g v) 0 * e v) (Ioo 0 1) := by
      refine Integrable.mono' hg.pos_part ((hg.pos_part.1).mul hc.aestronglyMeasurable) ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
      rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _), he, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (le_max_right _ _)
        (Real.exp_le_one_iff.2 (by nlinarith [hv.1]))
    refine ⟨?_, hi, ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul₀' hm hfin]
      refine hi.congr (Eventually.of_forall fun v => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal']
    · rw [integral_withDensity_eq_integral_toReal_smul₀ hm hfin]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  obtain ⟨a1, a2, a3⟩ := dens _ i1
  obtain ⟨b1, b2, b3⟩ := dens _ i1.neg
  have hm := congrArg (fun m => ∫ v, e v ∂m) (mu_eq h hf hd)
  rw [integral_add_measure p1 a1, a3] at hm
  have hm2 := integral_add_measure (f := e) n1 b1
  simp only [Pi.neg_apply] at hm2 b3 b2
  rw [hm2, b3] at hm
  have e3 : k * ∫ v in Ioo (0 : ℝ) 1, e v * f v =
      (∫ v in Ioo (0 : ℝ) 1, max (k * f v) 0 * e v) -
        ∫ v in Ioo (0 : ℝ) 1, max (-(k * f v)) 0 * e v := by
    rw [← integral_sub a2 b2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [← sub_mul]
    have : max (k * f v) 0 - max (-(k * f v)) 0 = k * f v := by
      rcases le_total 0 (k * f v) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [this]; ring
  have e0 := Real.exp_pos (-ρ)
  rw [abs_le] at p2 n2 ⊢
  have : Real.exp (-ρ) * P.real univ + Real.exp (-ρ) * N.real univ ≤ Real.exp (-ρ) * B := by
    rw [← mul_add]; gcongr
  constructor <;> linarith [p2.1, p2.2, n2.1, n2.2]

end Mu

end AIM397.S9
