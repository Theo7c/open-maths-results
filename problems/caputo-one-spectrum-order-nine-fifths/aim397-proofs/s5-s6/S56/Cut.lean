import S56.Split

/-!
# AIM 397, Lemma 5.1: the cut variables `r_i`, and the change of variables `(l, r) ↦ (v, θ, φ, r)`
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly
open NonrealZero (alpha c d b N_B)

/-- The part of `Sec1Kernels` used for the cut measures. -/
structure Ker : Prop where
  ha : IntegrableOn a (Ioi 0)
  hb : IntegrableOn b (Ioi 0)
  ia : c * ∫ r in Ioi (0 : ℝ), a r = 1 / alpha
  ib : c * ∫ r in Ioi (0 : ℝ), b r = 1 / alpha

lemma Ker.of (h : Sec1Kernels) : Ker := ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩

lemma alpha_pos : 0 < alpha := by unfold alpha; norm_num

lemma c_pos : 0 < c := by
  unfold c
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    Real.pi_pos

variable {n : ℕ}

lemma Ker.int (h : Ker) (i : Fin (n + 1)) : IntegrableOn (cutKer i) (Ioi 0) := by
  unfold cutKer; split_ifs
  exacts [h.hb, h.ha]

lemma Ker.val (h : Ker) (i : Fin (n + 1)) : c * ∫ r in Ioi (0 : ℝ), cutKer i r = 1 / alpha := by
  unfold cutKer; split_ifs
  exacts [h.ib, h.ia]

/-- `a_i(r) dr` on `(0,∞)`. -/
noncomputable def kerMeas (i : Fin (n + 1)) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (cutKer i r)

lemma Ker.fin (h : Ker) (i : Fin (n + 1)) : IsFiniteMeasure (kerMeas i) :=
  isFiniteMeasure_withDensity_ofReal (h.int i).2

lemma integral_kerMeas (i : Fin (n + 1)) (g : ℝ → ℝ) :
    ∫ r, g r ∂kerMeas i = ∫ r in Ioi (0 : ℝ), cutKer i r * g r := by
  rw [kerMeas, integral_withDensity_eq_integral_toReal_smul (measurable_cutKer i).ennreal_ofReal
    (by simp)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (cutKer_nonneg i hr)]

lemma kerMeas_pos (i : Fin (n + 1)) : ∀ᵐ r ∂kerMeas i, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- `∏_{i ∈ S} a_i(r_i) dr_i`, with `r_i = 0` for `i ∉ S`. -/
noncomputable def ray (S : Finset (Fin (n + 1))) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun i => if i ∈ S then kerMeas i else Measure.dirac 0

lemma Ker.fin' (h : Ker) (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    IsFiniteMeasure (if i ∈ S then kerMeas i else Measure.dirac 0) := by
  have := h.fin i
  split_ifs <;> infer_instance

lemma Ker.finRay (h : Ker) (S : Finset (Fin (n + 1))) : IsFiniteMeasure (ray S) := by
  have := h.fin' S
  unfold ray; infer_instance

/-- Integrals of products over `ray S`. -/
lemma Ker.integral_ray (h : Ker) (S : Finset (Fin (n + 1))) (g : Fin (n + 1) → ℝ → ℝ) :
    ∫ r, ∏ i ∈ S, g i (r i) ∂ray S = ∏ i ∈ S, ∫ r in Ioi (0 : ℝ), cutKer i r * g i r := by
  have := h.fin' S
  have e : ∀ r : Fin (n + 1) → ℝ, ∏ i ∈ S, g i (r i) =
      ∏ i, (if i ∈ S then g i else fun _ => 1) (r i) := by
    intro r
    refine (Finset.prod_ite_mem_eq S fun i => g i (r i)).symm.trans ?_
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  simp only [e]
  rw [ray, integral_fintype_prod_eq_prod]
  refine Eq.trans ?_ (Finset.prod_ite_mem_eq S fun i => ∫ r in Ioi (0 : ℝ), cutKer i r * g i r)
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, if_true, integral_kerMeas]
  · simp [hi]

lemma Ker.ray_pos (h : Ker) (S : Finset (Fin (n + 1))) : ∀ᵐ r ∂ray S, ∀ i ∈ S, 0 < r i := by
  have := h.fin' S
  refine ae_all_iff.2 fun i => ?_
  by_cases hi : i ∈ S
  · have := (Measure.quasiMeasurePreserving_eval
      (μ := fun i => if i ∈ S then kerMeas i else Measure.dirac 0) i).ae
      (p := fun t => 0 < t) (by simpa [hi] using kerMeas_pos i)
    exact this.mono fun x hx _ => hx
  · exact .of_forall fun _ h => absurd h hi

/-- `ray S` has mass `(1/(αc))^{|S|}`. -/
lemma Ker.mass (h : Ker) (S : Finset (Fin (n + 1))) :
    c ^ S.card * (ray S).real univ = (1 / alpha) ^ S.card := by
  have := h.integral_ray S fun _ _ => 1
  simp only [Finset.prod_const_one, integral_const, smul_eq_mul, mul_one] at this
  rw [this, ← Finset.prod_const c, ← Finset.prod_const (1 / alpha), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h.val i

/-- The weight `1/(1+r)`, made positive everywhere. -/
noncomputable def wgt (r : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ := 1 / (1 + max (r i) 0)

lemma wgt_pos (r : Fin (n + 1) → ℝ) (i) : 0 < wgt r i := by unfold wgt; positivity

lemma wgt_le (r : Fin (n + 1) → ℝ) (i) : wgt r i ≤ 1 := by
  unfold wgt
  rw [div_le_one (by positivity)]; linarith [le_max_right (r i) 0]

lemma measurable_wgt : Measurable (wgt (n := n)) := by unfold wgt; fun_prop

lemma sf_cut (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : SigmaFinite
    (if i ∈ S then (volume.restrict (Ioi (0 : ℝ))).withDensity fun r =>
      ENNReal.ofReal (cutKer i r / (1 + r)) else Measure.dirac 0) := by
  split_ifs
  · exact SigmaFinite.withDensity_ofReal _
  · infer_instance

lemma Ker.cutMeasure_eq (h : Ker) (S : Finset (Fin (n + 1))) :
    cutMeasure S = (ray S).withDensity fun r => ENNReal.ofReal (∏ i ∈ S, wgt r i) := by
  have := h.finRay S
  have := h.fin' S
  have := sf_cut S
  rw [cutMeasure]
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun r : Fin (n + 1) → ℝ => ∏ i ∈ S, wgt r i :=
    Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).comp measurable_wgt
  let g : Fin (n + 1) → ℝ → ℝ := fun i =>
    (s i).indicator fun t => if i ∈ S then 1 / (1 + max t 0) else 1
  have hg0 : ∀ i t, 0 ≤ g i t := fun i t =>
    indicator_nonneg (fun t _ => by split_ifs <;> positivity) _
  have hg1 : ∀ i t, g i t ≤ 1 := by
    intro i t
    simp only [g, indicator]
    split_ifs
    · rw [div_le_one (by positivity)]; linarith [le_max_right t 0]
    · exact le_rfl
    · exact zero_le_one
  have hgm : ∀ i, Measurable (g i) := by
    intro i
    refine Measurable.indicator ?_ (hs i)
    split_ifs <;> fun_prop
  have hgi : ∀ i (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable (g i) μ := fun i μ _ =>
    (integrable_const (1 : ℝ)).mono' (hgm i).aestronglyMeasurable
      (.of_forall fun t => by rw [Real.norm_of_nonneg (hg0 i t)]; exact hg1 i t)
  have hbox : ∀ r : Fin (n + 1) → ℝ, (univ.pi s).indicator
      (fun r => ENNReal.ofReal (∏ i ∈ S, wgt r i)) r = ENNReal.ofReal (∏ i, g i (r i)) := by
    intro r
    by_cases hr : r ∈ univ.pi s
    · rw [indicator_of_mem hr, ← Finset.prod_ite_mem_eq]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [g, indicator_of_mem (hr i trivial), wgt]
    · rw [indicator_of_notMem hr]
      simp only [mem_univ_pi, not_forall] at hr
      obtain ⟨i, hi⟩ := hr
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [g, indicator_of_notMem hi])]
      simp
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (.univ_pi hs),
    lintegral_congr hbox, ← ofReal_integral_eq_lintegral_ofReal ?_
      (.of_forall fun r => Finset.prod_nonneg fun i _ => hg0 i _)]
  · rw [ray, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg (hg0 i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hgi i _) (.of_forall (hg0 i))]
    by_cases hi : i ∈ S
    · simp only [hi, if_true]
      have hk : Measurable fun r => ENNReal.ofReal (cutKer i r) :=
        (measurable_cutKer i).ennreal_ofReal
      rw [kerMeas, lintegral_withDensity_eq_lintegral_mul _ hk (hgm i).ennreal_ofReal,
        withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr : 0 < r := hr
      by_cases hrs : r ∈ s i
      · simp only [Pi.mul_apply, g, indicator_of_mem hrs, hi, if_true, max_eq_left hr.le]
        rw [← ENNReal.ofReal_mul (cutKer_nonneg i hr), mul_one_div]
      · simp [g, indicator_of_notMem hrs]
    · simp only [hi, if_false]
      rw [lintegral_dirac' _ (hgm i).ennreal_ofReal, Measure.dirac_apply' _ (hs i)]
      by_cases h0 : (0 : ℝ) ∈ s i <;> simp [g, h0, hi]
  · refine (integrable_const (1 : ℝ)).mono' (Finset.measurable_prod _ fun i _ =>
      (hgm i).comp (measurable_pi_apply i)).aestronglyMeasurable (.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hg0 i _)]
    exact Finset.prod_le_one (fun i _ => hg0 i _) fun i _ => hg1 i _

end AIM397.S56
