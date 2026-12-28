import NEUMANN.Defs
/-! Integrals over the rectangle `R` and its boundary as iterated integrals. -/
open MeasureTheory Set
open scoped Real ENNReal
namespace Neumann

lemma pt_cont : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous

lemma R_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
lemma R_bdd : Bornology.IsBounded R := (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)

lemma R_prod {f : ℂ → ℝ} : ∫ z in R, f z =
    ∫ p in Ioo (-1:ℝ) 1 ×ˢ Ioo (-(1/2):ℝ) (1/2), f ⟨p.1, p.2⟩ := by
  have mp := Complex.volume_preserving_equiv_real_prod.symm
  have h := mp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding f R
  rw [← h]; rfl

lemma prod_int {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) (Ioo (-1:ℝ) 1 ×ˢ Ioo (-(1/2):ℝ) (1/2)) :=
  ((hf.comp pt_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

lemma R_xy {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z in R, f z = ∫ x in (-1:ℝ)..1, ∫ y in (-(1/2):ℝ)..(1/2), f ⟨x, y⟩ := by
  rw [R_prod, Measure.volume_eq_prod, setIntegral_prod _ (prod_int hf),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  simp only
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

lemma R_yx {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z in R, f z = ∫ y in (-(1/2):ℝ)..(1/2), ∫ x in (-1:ℝ)..1, f ⟨x, y⟩ := by
  have h := prod_int hf
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  rw [R_prod, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  simp only
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

/-- A segment by arclength: integral, integrability, compactness. -/
lemma seg (i : ℝ → ℂ) (hi : Isometry i) {a b : ℝ} (hab : a ≤ b) {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z in i '' Icc a b, f z ∂μH[1] = ∫ t in a..b, f (i t) ∧
    IntegrableOn f (i '' Icc a b) μH[1] ∧ MeasurableSet (i '' Icc a b) := by
  have he := hi.isClosedEmbedding.measurableEmbedding
  have hm := hi.map_hausdorffMeasure (d := 1) (Or.inl zero_le_one)
  have h1 : (μH[1] : Measure ℂ).restrict (i '' Icc a b) =
      (Measure.map i (volume : Measure ℝ)).restrict (i '' Icc a b) := by
    rw [← hausdorffMeasure_real, hm, Measure.restrict_restrict_of_subset (image_subset_range _ _)]
  refine ⟨?_, ?_, (isCompact_Icc.image hi.continuous).measurableSet⟩
  · rw [h1, he.setIntegral_map, he.injective.preimage_image, intervalIntegral.integral_of_le hab,
      integral_Icc_eq_integral_Ioc]
  · rw [IntegrableOn, h1, ← IntegrableOn, he.integrableOn_map_iff, he.injective.preimage_image]
    exact (hf.comp hi.continuous).continuousOn.integrableOn_compact isCompact_Icc

lemma isoH (e : ℝ) : Isometry fun x : ℝ => (⟨x, e⟩ : ℂ) := by
  refine Isometry.of_dist_eq fun x y => ?_
  exact Complex.dist_of_im_eq rfl
lemma isoV (e : ℝ) : Isometry fun y : ℝ => (⟨e, y⟩ : ℂ) := by
  refine Isometry.of_dist_eq fun x y => ?_
  exact Complex.dist_of_re_eq rfl

lemma frontier_R : frontier R =
    (((fun x : ℝ => (⟨x, -(1/2)⟩ : ℂ)) '' Icc (-1) 1) ∪ ((fun x : ℝ => (⟨x, 1/2⟩ : ℂ)) '' Icc (-1) 1)) ∪
    (((fun y : ℝ => (⟨-1, y⟩ : ℂ)) '' Icc (-(1/2)) (1/2)) ∪ ((fun y : ℝ => (⟨1, y⟩ : ℂ)) '' Icc (-(1/2)) (1/2))) := by
  rw [R, Complex.frontier_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    frontier_Ioo (by norm_num), frontier_Ioo (by norm_num)]
  ext ⟨x, y⟩
  simp only [Complex.mem_reProdIm, mem_union, mem_image, mem_insert_iff, mem_singleton_iff,
    Complex.mk.injEq]
  constructor
  · rintro (⟨h, h1 | h1⟩ | ⟨h1 | h1, h⟩)
    · exact .inl (.inl ⟨x, h, rfl, h1.symm⟩)
    · exact .inl (.inr ⟨x, h, rfl, h1.symm⟩)
    · exact .inr (.inl ⟨y, h, h1.symm, rfl⟩)
    · exact .inr (.inr ⟨y, h, h1.symm, rfl⟩)
  · rintro ((⟨t, h, rfl, rfl⟩ | ⟨t, h, rfl, rfl⟩) | (⟨t, h, rfl, rfl⟩ | ⟨t, h, rfl, rfl⟩)) <;> simp_all

lemma bdry_R {f : ℂ → ℝ} (hf : Continuous f) : bdry R f =
    ((∫ x in (-1:ℝ)..1, f ⟨x, -(1/2)⟩) + ∫ x in (-1:ℝ)..1, f ⟨x, 1/2⟩) +
    ((∫ y in (-(1/2):ℝ)..(1/2), f ⟨-1, y⟩) + ∫ y in (-(1/2):ℝ)..(1/2), f ⟨1, y⟩) := by
  obtain ⟨a1, b1, c1⟩ := seg _ (isoH (-(1/2))) (a := -1) (b := 1) (by norm_num) hf
  obtain ⟨a2, b2, c2⟩ := seg _ (isoH (1/2)) (a := -1) (b := 1) (by norm_num) hf
  obtain ⟨a3, b3, c3⟩ := seg _ (isoV (-1)) (a := -(1/2)) (b := 1/2) (by norm_num) hf
  obtain ⟨a4, b4, c4⟩ := seg _ (isoV 1) (a := -(1/2)) (b := 1/2) (by norm_num) hf
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  rw [bdry, frontier_R, setIntegral_union₀ _ (c3.union c4).nullMeasurableSet (b1.union b2) (b3.union b4),
    setIntegral_union _ c2 b1 b2, setIntegral_union _ c4 b3 b4, a1, a2, a3, a4]
  · rw [disjoint_left]; rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    have := congrArg Complex.re h; norm_num at this
  · rw [disjoint_left]; rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    have := congrArg Complex.im h; norm_num at this
  · have hfin : ({⟨-1, -(1/2)⟩, ⟨-1, 1/2⟩, ⟨1, -(1/2)⟩, ⟨1, 1/2⟩} : Set ℂ).Finite := by simp
    refine measure_mono_null ?_ (hfin.measure_zero (μH[1]))
    rintro _ ⟨⟨x, -, rfl⟩ | ⟨x, -, rfl⟩, ⟨y, -, h⟩ | ⟨y, -, h⟩⟩ <;>
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only at h1 h2
      subst h1; simp

/-! Partial derivatives. -/
lemma inner_grad (u v : ℂ → ℝ) (z : ℂ) : inner ℝ (gradient u z) (gradient v z) =
    fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z Complex.I * fderiv ℝ v z Complex.I := by
  have k : ∀ a b : ℂ, inner ℝ a b = a.re * b.re + a.im * b.im := by
    intro a b
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have h : ∀ w : ℂ → ℝ, fderiv ℝ w z 1 = (gradient w z).re ∧ fderiv ℝ w z Complex.I = (gradient w z).im := by
    intro w
    rw [← inner_gradient_left, ← inner_gradient_left, k, k]
    constructor <;> simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] <;> ring
  rw [(h u).1, (h u).2, (h v).1, (h v).2, k]

lemma dx {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) (x y : ℝ) :
    HasDerivAt (fun x : ℝ => p ⟨x, y⟩) (fderiv ℝ p ⟨x, y⟩ 1) x := by
  have h1 : HasDerivAt (fun x : ℝ => (⟨x, y⟩ : ℂ)) 1 x := by
    have := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y * Complex.I)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    apply Complex.ext <;> simp
  exact (hp.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x h1

lemma dy {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) (x y : ℝ) :
    HasDerivAt (fun y : ℝ => p ⟨x, y⟩) (fderiv ℝ p ⟨x, y⟩ Complex.I) y := by
  have h1 : HasDerivAt (fun y : ℝ => (⟨x, y⟩ : ℂ)) Complex.I y := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x:ℂ)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    apply Complex.ext <;> simp
  exact (hp.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y h1

lemma pd_cont {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) (w : ℂ) : Continuous fun z => fderiv ℝ p z w :=
  (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma cx {f : ℂ → ℝ} (hf : Continuous f) (y : ℝ) : Continuous fun x : ℝ => f ⟨x, y⟩ :=
  hf.comp (isoH y).continuous
lemma cy {f : ℂ → ℝ} (hf : Continuous f) (x : ℝ) : Continuous fun y : ℝ => f ⟨x, y⟩ :=
  hf.comp (isoV x).continuous

end Neumann
