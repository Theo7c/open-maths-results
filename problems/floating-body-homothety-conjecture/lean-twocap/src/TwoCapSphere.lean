import TStarSanity

/-! Surface measure of a cell `a < z < b`, longitude between `s` and `t` (either sign), and the
integral of a step function on the mesh of the program. -/

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Pointwise

noncomputable section
namespace TwoCap
open TStar

lemma mand {α : Type*} [MeasurableSpace α] {p q : α → Prop} (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x ∧ q x} := hp.inter hq

/-- polar coordinates in the plane for an integrand that factors -/
lemma polar_prod {F : ℝ × ℝ → ℝ≥0∞} {u v : ℝ → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (h : ∀ s, 0 < s → ∀ ψ ∈ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal s * F (s * Real.cos ψ, s * Real.sin ψ) = u s * v ψ) :
    ∫⁻ p, F p = (∫⁻ s in Ioi 0, u s) * ∫⁻ ψ in Ioo (-Real.pi) Real.pi, v ψ := by
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (g := fun p : ℝ × ℝ => u p.1 * v p.2) (fun p hp => by
      simpa [polarCoord_symm_apply] using h p.1 hp.1 p.2 hp.2)]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hu.aemeasurable hv.aemeasurable]

/-- the cone over a cell, in coordinates `(z,(x,y))` -/
def cone (a b s t : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {p | p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2) < 1 ∧
    a * √(p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) < p.1 ∧ p.1 < b * √(p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) ∧
    Real.cos t * √(p.2.1 ^ 2 + p.2.2 ^ 2) < p.2.1 ∧ p.2.1 < Real.cos s * √(p.2.1 ^ 2 + p.2.2 ^ 2)}

/-- the half-plane section of the cone -/
def wedge (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 ∧ a * √(p.1 ^ 2 + p.2 ^ 2) < p.1 ∧
    p.1 < b * √(p.1 ^ 2 + p.2 ^ 2)}

lemma measurableSet_cone (a b s t : ℝ) : MeasurableSet (cone a b s t) := by
  unfold cone
  refine mand (measurableSet_lt ?_ ?_) (mand (measurableSet_lt ?_ ?_) (mand (measurableSet_lt ?_ ?_)
    (mand (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_)))) <;> fun_prop

lemma measurableSet_wedge (a b : ℝ) : MeasurableSet (wedge a b) := by
  unfold wedge
  refine mand (measurableSet_lt ?_ ?_) (mand (measurableSet_lt ?_ ?_) (mand (measurableSet_lt ?_ ?_)
    (measurableSet_lt ?_ ?_))) <;> fun_prop

lemma polar_sq (s ψ : ℝ) : (s * Real.cos ψ) ^ 2 + (s * Real.sin ψ) ^ 2 = s ^ 2 := by
  linear_combination s ^ 2 * Real.sin_sq_add_cos_sq ψ

lemma longitude {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) :
    volume {ψ : ℝ | ψ ∈ Ioo (-Real.pi) Real.pi ∧ Real.cos t < Real.cos ψ ∧ Real.cos ψ < Real.cos s} =
      ENNReal.ofReal (2 * (t - s)) := by
  have e : {ψ : ℝ | ψ ∈ Ioo (-Real.pi) Real.pi ∧ Real.cos t < Real.cos ψ ∧ Real.cos ψ < Real.cos s} =
      Ioo s t ∪ Ioo (-t) (-s) := by
    ext ψ
    simp only [mem_ofPred_eq, mem_union, mem_Ioo]
    rw [← Real.cos_abs ψ]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have ha : |ψ| ≤ Real.pi := (abs_lt.2 h0).le
      have k1 : |ψ| < t := by
        by_contra hc
        exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi (hs.trans hst) ha (not_lt.1 hc))
          (not_le.2 h1)
      have k2 : s < |ψ| := by
        by_contra hc
        exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hst.trans ht) (not_lt.1 hc))
          (not_le.2 h2)
      rcases abs_cases ψ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at k1 k2
      · exact Or.inl ⟨k2, k1⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · intro h
      have k : s < |ψ| ∧ |ψ| < t := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
        · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      exact ⟨abs_lt.1 (by linarith), Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) ht k.2,
        Real.cos_lt_cos_of_nonneg_of_le_pi hs (by linarith) k.1⟩
  have hd : Disjoint (Ioo s t) (Ioo (-t) (-s)) := by
    rw [Set.disjoint_left]; intro x h1 h2
    linarith [h1.1, h2.2]
  rw [e, measure_union hd measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1; ring

lemma lintegral_wedge {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫⁻ p, (wedge a b).indicator (fun p => ENNReal.ofReal p.2) p = ENNReal.ofReal ((b - a) / 3) := by
  let u : ℝ → ℝ≥0∞ := (Iio 1).indicator fun s => ENNReal.ofReal (s ^ 2)
  let v : ℝ → ℝ≥0∞ := {ψ | 0 < Real.sin ψ ∧ a < Real.cos ψ ∧ Real.cos ψ < b}.indicator
    fun ψ => ENNReal.ofReal (Real.sin ψ)
  have hvm : MeasurableSet {ψ | 0 < Real.sin ψ ∧ a < Real.cos ψ ∧ Real.cos ψ < b} := by
    refine mand (measurableSet_lt ?_ ?_) (mand (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_)) <;> fun_prop
  have hu : Measurable u := Measurable.indicator (by fun_prop) measurableSet_Iio
  have hv : Measurable v := Measurable.indicator (by fun_prop) hvm
  rw [polar_prod hu hv]
  · have h1 : ∫⁻ s in Ioi 0, u s = ENNReal.ofReal (1 / 3) := by
      simp only [u]
      rw [setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal]
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
          integral_pow]; norm_num
      · exact ((by fun_prop : Continuous fun s : ℝ => s ^ 2).continuousOn.integrableOn_compact
          (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set Ioo_subset_Icc_self
      · exact Filter.Eventually.of_forall fun s => sq_nonneg s
    have h2 : ∫⁻ ψ in Ioo (-Real.pi) Real.pi, v ψ = ENNReal.ofReal (b - a) := by
      simp only [v]
      rw [setLIntegral_indicator hvm]
      have e : {ψ | 0 < Real.sin ψ ∧ a < Real.cos ψ ∧ Real.cos ψ < b} ∩ Ioo (-Real.pi) Real.pi =
          Ioo (Real.arccos b) (Real.arccos a) := by
        ext ψ
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨⟨h0, h1, h2⟩, h3, h4⟩
          have hp : 0 < ψ := by
            by_contra hc
            exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) h3.le) (not_le.2 h0)
          have e := Real.arccos_cos hp.le h4.le
          constructor
          · rw [← e]; exact Real.arccos_lt_arccos (by linarith) h2 hb |>.trans_le le_rfl
          · rw [← e]; exact Real.arccos_lt_arccos ha h1 (Real.cos_le_one _)
        · rintro ⟨h1, h2⟩
          have k0 := Real.arccos_nonneg b
          have k1 := Real.arccos_le_pi a
          refine ⟨⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_, ?_⟩,
            by linarith, by linarith⟩
          · have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) k1 h2
            rwa [Real.cos_arccos ha (by linarith)] at this
          · have := Real.cos_lt_cos_of_nonneg_of_le_pi k0 (by linarith) h1
            rwa [Real.cos_arccos (by linarith) hb] at this
      rw [e, ← ofReal_integral_eq_lintegral_ofReal]
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
          (Real.arccos_le_arccos hab), integral_sin, Real.cos_arccos (by linarith) hb,
          Real.cos_arccos ha (by linarith)]
      · exact (Real.continuous_sin.continuousOn.integrableOn_compact
          (isCompact_Icc (a := Real.arccos b) (b := Real.arccos a))).mono_set Ioo_subset_Icc_self
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun ψ hψ => ?_)
        exact Real.sin_nonneg_of_nonneg_of_le_pi ((Real.arccos_nonneg b).trans hψ.1.le)
          (hψ.2.le.trans (Real.arccos_le_pi a))
    rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  · intro s hs ψ _
    have hw : (s * Real.cos ψ, s * Real.sin ψ) ∈ wedge a b ↔
        s < 1 ∧ (0 < Real.sin ψ ∧ a < Real.cos ψ ∧ Real.cos ψ < b) := by
      simp only [wedge, mem_ofPred_eq, polar_sq, Real.sqrt_sq hs.le]
      rw [mul_pos_iff_of_pos_left hs, mul_comm a, mul_comm b, mul_lt_mul_iff_right₀ hs,
        mul_lt_mul_iff_right₀ hs, sq_lt_one_iff₀ hs.le]
      tauto
    by_cases h1 : s < 1
    · by_cases h2 : 0 < Real.sin ψ ∧ a < Real.cos ψ ∧ Real.cos ψ < b
      · rw [indicator_of_mem (hw.2 ⟨h1, h2⟩)]
        simp only [u, v]
        rw [indicator_of_mem (show s ∈ Iio 1 from h1), indicator_of_mem (show ψ ∈ {ψ | 0 < Real.sin ψ ∧ a < Real.cos ψ ∧ Real.cos ψ < b} from h2),
          ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (sq_nonneg s)]
        congr 1; ring
      · rw [indicator_of_notMem (fun h => h2 (hw.1 h).2)]
        simp only [v]
        rw [indicator_of_notMem (show ψ ∉ {ψ | 0 < Real.sin ψ ∧ a < Real.cos ψ ∧ Real.cos ψ < b} from h2),
          mul_zero, mul_zero]
    · rw [indicator_of_notMem (fun h => h1 (hw.1 h).1)]
      simp only [u]
      rw [indicator_of_notMem (show s ∉ Iio 1 from h1), mul_zero, zero_mul]

lemma volume_cone {a b s t : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) :
    volume (cone a b s t) = ENNReal.ofReal ((b - a) / 3) * ENNReal.ofReal (2 * (t - s)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_cone a b s t)]
  let P : Set ℝ := {ψ | Real.cos t < Real.cos ψ ∧ Real.cos ψ < Real.cos s}
  have hP : MeasurableSet P := by
    refine mand (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop
  have h1 : ∀ z : ℝ, volume (Prod.mk z ⁻¹' cone a b s t) =
      (∫⁻ r in Ioi 0, (wedge a b).indicator (fun p => ENNReal.ofReal p.2) (z, r)) *
        ENNReal.ofReal (2 * (t - s)) := by
    intro z
    have hm : MeasurableSet (Prod.mk z ⁻¹' cone a b s t) :=
      measurable_prodMk_left (measurableSet_cone a b s t)
    rw [← lintegral_indicator_one hm, polar_prod
      (u := fun r => (wedge a b).indicator (fun p => ENNReal.ofReal p.2) (z, r))
      (v := P.indicator 1)
      ((Measurable.indicator (by fun_prop) (measurableSet_wedge a b)).comp measurable_prodMk_left)
      (measurable_one.indicator hP)]
    · congr 1
      rw [setLIntegral_indicator hP, ← longitude hs hst ht]
      simp only [Pi.one_apply, setLIntegral_one]
      congr 1; ext ψ; simp only [P, mem_inter_iff, mem_ofPred_eq]; tauto
    · intro r hr ψ _
      have hw : (r * Real.cos ψ, r * Real.sin ψ) ∈ Prod.mk z ⁻¹' cone a b s t ↔
          (z, r) ∈ wedge a b ∧ ψ ∈ P := by
        simp only [cone, wedge, P, mem_preimage, mem_ofPred_eq, polar_sq, Real.sqrt_sq hr.le]
        rw [mul_comm (Real.cos t), mul_comm (Real.cos s), mul_lt_mul_iff_right₀ hr,
          mul_lt_mul_iff_right₀ hr]
        tauto
      by_cases h1 : (z, r) ∈ wedge a b
      · by_cases h2 : ψ ∈ P
        · rw [indicator_of_mem (hw.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2]; simp
        · rw [indicator_of_notMem (fun h => h2 (hw.1 h).2), indicator_of_notMem h2]; simp
      · rw [indicator_of_notMem (fun h => h1 (hw.1 h).1), indicator_of_notMem h1]; simp
  simp_rw [h1]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_wedge ha hab hb]
  congr 1
  rw [Measure.volume_eq_prod, lintegral_prod _
    ((Measurable.indicator (by fun_prop) (measurableSet_wedge a b)).aemeasurable)]
  refine lintegral_congr fun z => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hr]
  · rw [indicator_of_notMem hr, indicator_of_notMem (fun h => hr h.1)]

/-- open sphere cell: height between `a` and `b`, longitude (from the first axis) between `s` and `t`
in absolute value -/
def scell (a b s t : ℝ) : Set (sphere (0 : E3) 1) :=
  {θ | a < (θ : E3) 2 ∧ (θ : E3) 2 < b ∧
    Real.cos t * √((θ : E3) 0 ^ 2 + (θ : E3) 1 ^ 2) < (θ : E3) 0 ∧
    (θ : E3) 0 < Real.cos s * √((θ : E3) 0 ^ 2 + (θ : E3) 1 ^ 2)}

lemma measurableSet_scell (a b s t : ℝ) : MeasurableSet (scell a b s t) := by
  have h : ∀ i : Fin 3, Measurable fun θ : sphere (0 : E3) 1 => (θ : E3) i := fun i =>
    (by fun_prop : Continuous fun θ : sphere (0 : E3) 1 => (θ : E3) i).measurable
  have h' : Measurable fun θ : sphere (0 : E3) 1 => √((θ : E3) 0 ^ 2 + (θ : E3) 1 ^ 2) :=
    (((h 0).pow_const 2).add ((h 1).pow_const 2)).sqrt
  exact (measurableSet_lt measurable_const (h 2)).inter ((measurableSet_lt (h 2) measurable_const).inter
    ((measurableSet_lt (h'.const_mul _) (h 0)).inter (measurableSet_lt (h 0) (h'.const_mul _))))

/-- coordinates `(z,(x,y))` -/
def coords (y : E3) : ℝ × (ℝ × ℝ) := (y 2, (y 0, y 1))

lemma coords_mp : MeasurePreserving coords := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact (h2.comp h1).comp (PiLp.volume_preserving_ofLp (Fin 3))

lemma sigma_scell {a b s t : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) :
    sigma.real (scell a b s t) = 2 * (t - s) * (b - a) := by
  have hn : ∀ y : E3, ‖y‖ = √(y 2 ^ 2 + (y 0 ^ 2 + y 1 ^ 2)) := fun y => by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    congr 1; ring
  have e : Ioo (0 : ℝ) 1 • ((↑) '' scell a b s t : Set E3) = coords ⁻¹' cone a b s t := by
    ext y
    simp only [Set.mem_smul, mem_image, exists_exists_and_eq_and, mem_preimage, cone, coords,
      mem_ofPred_eq, ← hn]
    constructor
    · rintro ⟨r, hr, θ, ⟨h1, h2, h3, h4⟩, rfl⟩
      have hθ : ‖(θ : E3)‖ = 1 := by simp
      have hny : ‖r • (θ : E3)‖ = r := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hr.1.le]
      have hq : √((r * (θ : E3) 0) ^ 2 + (r * (θ : E3) 1) ^ 2) =
          r * √((θ : E3) 0 ^ 2 + (θ : E3) 1 ^ 2) := by
        rw [show (r * (θ : E3) 0) ^ 2 + (r * (θ : E3) 1) ^ 2 =
          r ^ 2 * ((θ : E3) 0 ^ 2 + (θ : E3) 1 ^ 2) by ring, Real.sqrt_mul (sq_nonneg r),
          Real.sqrt_sq hr.1.le]
      have hsq : (r • (θ : E3)) 2 ^ 2 + ((r • (θ : E3)) 0 ^ 2 + (r • (θ : E3)) 1 ^ 2) = r ^ 2 := by
        have h := congrArg (fun x : ℝ => x ^ 2) (hn (r • (θ : E3)))
        simp only at h
        rw [hny, Real.sq_sqrt (by positivity)] at h
        exact h.symm
      rw [hny, hsq]
      simp only [PiLp.smul_apply, smul_eq_mul, hq]
      have k := fun p q : ℝ => mul_lt_mul_iff_right₀ (b := p) (c := q) hr.1
      refine ⟨by nlinarith [hr.1, hr.2], ?_, ?_, ?_, ?_⟩
      · rw [mul_comm]; exact (k _ _).2 h1
      · rw [mul_comm b]; exact (k _ _).2 h2
      · calc _ = r * (Real.cos t * √((θ : E3) 0 ^ 2 + (θ : E3) 1 ^ 2)) := by ring
          _ < _ := (k _ _).2 h3
      · calc _ < r * (Real.cos s * √((θ : E3) 0 ^ 2 + (θ : E3) 1 ^ 2)) := (k _ _).2 h4
          _ = _ := by ring
    · rintro ⟨h0, h1, h2, h3, h4⟩
      have hy : 0 < ‖y‖ := by
        rcases (norm_nonneg y).eq_or_lt with h | h
        · rw [← h] at h1 h2; linarith
        · exact h
      have hlt : ‖y‖ < 1 := by
        rw [hn, Real.sqrt_lt' one_pos, one_pow]; exact h0
      have hi : 0 < ‖y‖⁻¹ := inv_pos.2 hy
      have k := fun p q : ℝ => mul_lt_mul_iff_right₀ (b := p) (c := q) hi
      have hq : √((‖y‖⁻¹ * y 0) ^ 2 + (‖y‖⁻¹ * y 1) ^ 2) = ‖y‖⁻¹ * √(y 0 ^ 2 + y 1 ^ 2) := by
        rw [show (‖y‖⁻¹ * y 0) ^ 2 + (‖y‖⁻¹ * y 1) ^ 2 = ‖y‖⁻¹ ^ 2 * (y 0 ^ 2 + y 1 ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hi.le]
      refine ⟨‖y‖, ⟨hy, hlt⟩, ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy.ne']⟩, ?_, ?_⟩
      · simp only [scell, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, hq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · calc a = ‖y‖⁻¹ * (a * ‖y‖) := by field_simp
            _ < _ := (k _ _).2 h1
        · calc _ < ‖y‖⁻¹ * (b * ‖y‖) := (k _ _).2 h2
            _ = b := by field_simp
        · calc _ = ‖y‖⁻¹ * (Real.cos t * √(y 0 ^ 2 + y 1 ^ 2)) := by ring
            _ < _ := (k _ _).2 h3
        · calc _ < ‖y‖⁻¹ * (Real.cos s * √(y 0 ^ 2 + y 1 ^ 2)) := (k _ _).2 h4
            _ = _ := by ring
      · simp [smul_smul, hy.ne']
  rw [measureReal_def, Measure.toSphere_apply' _ (measurableSet_scell a b s t), e,
    coords_mp.measure_preimage (measurableSet_cone a b s t).nullMeasurableSet,
    volume_cone ha hab hb hs hst ht, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp
  ring

end TwoCap
