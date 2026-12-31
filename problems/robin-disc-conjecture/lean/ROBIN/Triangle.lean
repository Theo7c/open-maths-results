import ROBIN.Defs
open MeasureTheory Set Metric
open scoped Real ENNReal

/-! The triangle `tri h`: area, perimeter, and integrals of functions of `x`. -/
namespace RobinDisc
variable {h : ℝ}

lemma tri_open (h : ℝ) : IsOpen (tri h) := by
  have h1 := Complex.continuous_re
  have h2 := Complex.continuous_im
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt h2.abs (h1.const_mul _)))

lemma tri_convex (h : ℝ) : Convex ℝ (tri h) := by
  rintro z ⟨h1, h2, h3⟩ w ⟨k1, k2, k3⟩ a b ha hb hab
  rw [abs_lt] at h3 k3
  simp only [tri, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_lt]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simp only [zero_mul, zero_add, one_mul]; exact ⟨k1, k2, k3⟩
  · have := mul_pos ha h1
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma tri_sub_ball (hh : 0 < h) : tri h ⊆ ball 0 (1 + h) := by
  rintro z ⟨h1, h2, h3⟩
  rw [mem_ball_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
  rw [abs_of_pos h1]; nlinarith

lemma dom_tri (hh : 0 < h) : Dom (tri h) :=
  ⟨tri_open h, tri_convex h, isBounded_ball.subset (tri_sub_ball hh),
    ⟨1/2, by simp [tri]; exact ⟨by norm_num, hh⟩⟩⟩

lemma tri_integral (hh : 0 < h) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ z in tri h, φ z.re = 2 * h * ∫ x in (0:ℝ)..1, φ x * x := by
  have hT := (tri_open h).measurableSet
  have hi : IntegrableOn (fun z : ℂ => φ z.re) (tri h) :=
    ((hφ.comp Complex.continuous_re).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) (1+h))).mono_set ((tri_sub_ball hh).trans ball_subset_closedBall)
  rw [← integral_indicator hT, ← intervalIntegral.integral_const_mul]
  have mp := Complex.volume_preserving_equiv_real_prod.symm
  rw [← mp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding,
    Measure.volume_eq_prod, integral_prod]
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · have : (fun y : ℝ => (tri h).indicator (fun z : ℂ => φ z.re) (Complex.measurableEquivRealProd.symm (x, y)))
          = (Ioo (-(h*x)) (h*x)).indicator fun _ => φ x := by
        ext y
        simp [indicator, tri, hx.1, hx.2, abs_lt]
      have hp := mul_pos hh hx.1
      rw [this, integral_indicator measurableSet_Ioo, indicator_of_mem hx, setIntegral_const,
        Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
      ring
    · have : (fun y : ℝ => (tri h).indicator (fun z : ℂ => φ z.re) (Complex.measurableEquivRealProd.symm (x, y)))
          = fun _ => 0 := by
        ext y
        refine indicator_of_notMem (fun h => hx ⟨?_, ?_⟩) _
        · simpa using h.1
        · simpa using h.2.1
      rw [this, indicator_of_notMem hx, integral_zero]
  · exact mp.integrable_comp_of_integrable ((integrable_indicator_iff hT).2 hi)

lemma tri_area (hh : 0 < h) : area (tri h) = h := by
  have := tri_integral hh (fun _ => 1) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, Measure.real, integral_id] at this
  rw [area, this]; ring

/-- The boundary: two slanted sides and the vertical side. -/
lemma tri_frontier (hh : 0 < h) {s : ℝ} (hs : 0 < s) :
    frontier (tri h) = (fun t : ℝ => (0:ℂ) + t * (⟨1/s, h/s⟩ : ℂ)) '' Icc 0 s ∪
      ((fun t : ℝ => (0:ℂ) + t * (⟨1/s, -(h/s)⟩ : ℂ)) '' Icc 0 s ∪
        (fun t : ℝ => (1:ℂ) + t * Complex.I) '' Icc (-h) h) := by
  have hcl : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |z.im| ≤ h * z.re → z ∈ closure (tri h) := by
    intro z h1 h2 h3
    have hc : Continuous fun c : ℝ => (c:ℂ) * z + ((1 - c : ℝ) : ℂ) * (1/2 : ℂ) := by fun_prop
    have hm : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
    have := map_mem_closure hc hm (t := tri h) (fun c hc' => ?_)
    · simpa using this
    · obtain ⟨c0, c1⟩ := hc'
      have re : ((c:ℂ) * z + ((1 - c : ℝ) : ℂ) * (1/2 : ℂ)).re = c * z.re + (1-c)/2 := by
        have : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by push_cast; rfl
        rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
      have im : ((c:ℂ) * z + ((1 - c : ℝ) : ℂ) * (1/2 : ℂ)).im = c * z.im := by
        have : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by push_cast; rfl
        rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_im]; ring
      simp only [tri, mem_ofPred_eq, re, im]
      have p1 := mul_nonneg c0.le h1
      have p2 := mul_le_mul_of_nonneg_left h2 c0.le
      have p3 := mul_le_mul_of_nonneg_left h3 c0.le
      have p4 := mul_pos hh (sub_pos.2 c1)
      refine ⟨by linarith, by linarith, ?_⟩
      rw [abs_mul, abs_of_pos c0]; nlinarith
  apply Subset.antisymm
  · intro z hz
    rw [(tri_open h).frontier_eq] at hz
    have hc : z ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ h * z.re} := by
      refine closure_minimal ?_ ?_ hz.1
      · rintro w ⟨h1, h2, h3⟩; exact ⟨h1.le, h2.le, h3.le⟩
      · have h1 := Complex.continuous_re
        have h2 := Complex.continuous_im
        exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
          (isClosed_le h2.abs (h1.const_mul _)))
    obtain ⟨h1, h2, h3⟩ := hc
    have h4 := abs_le.1 h3
    have key : z.im = h * z.re ∨ z.im = -(h * z.re) ∨ z.re = 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      have l1 : z.im < h * z.re := lt_of_le_of_ne h4.2 c1
      have l2 : -(h * z.re) < z.im := lt_of_le_of_ne h4.1 (Ne.symm c2)
      exact hz.2 ⟨by nlinarith, lt_of_le_of_ne h2 c3, abs_lt.2 ⟨l2, l1⟩⟩
    rcases key with e | e | e
    · refine Or.inl ⟨z.re * s, ⟨by positivity, by nlinarith⟩, ?_⟩
      apply Complex.ext <;> simp [e] <;> field_simp
    · refine Or.inr (Or.inl ⟨z.re * s, ⟨by positivity, by nlinarith⟩, ?_⟩)
      apply Complex.ext <;> simp [e] <;> field_simp
    · rw [e, mul_one] at h4
      refine Or.inr (Or.inr ⟨z.im, h4, ?_⟩)
      apply Complex.ext <;> simp [e]
  · rw [(tri_open h).frontier_eq]
    have mk : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |z.im| ≤ h * z.re → (|z.im| = h * z.re ∨ z.re = 1) →
        z ∈ closure (tri h) \ tri h := fun z h1 h2 h3 h4 => ⟨hcl z h1 h2 h3, fun h5 => by
      rcases h4 with h4 | h4
      · exact h5.2.2.ne h4
      · exact h5.2.1.ne h4⟩
    rintro z (⟨t, ⟨t0, t1⟩, rfl⟩ | ⟨t, ⟨t0, t1⟩, rfl⟩ | ⟨t, ht, rfl⟩)
    · have a1 : ((0:ℂ) + t * (⟨1/s, h/s⟩ : ℂ)).re = t/s := by simp; ring
      have a2 : |((0:ℂ) + t * (⟨1/s, h/s⟩ : ℂ)).im| = h * (t/s) := by
        rw [show ((0:ℂ) + t * (⟨1/s, h/s⟩ : ℂ)).im = h * (t/s) by simp; ring, abs_of_nonneg (by positivity)]
      exact mk _ (by rw [a1]; positivity) (by rw [a1]; exact (div_le_one hs).2 t1)
        (by rw [a1, a2]) (by rw [a1, a2]; exact Or.inl rfl)
    · have a1 : ((0:ℂ) + t * (⟨1/s, -(h/s)⟩ : ℂ)).re = t/s := by simp; ring
      have a2 : |((0:ℂ) + t * (⟨1/s, -(h/s)⟩ : ℂ)).im| = h * (t/s) := by
        rw [show ((0:ℂ) + t * (⟨1/s, -(h/s)⟩ : ℂ)).im = -(h * (t/s)) by simp; ring, abs_neg,
          abs_of_nonneg (by positivity)]
      exact mk _ (by rw [a1]; positivity) (by rw [a1]; exact (div_le_one hs).2 t1)
        (by rw [a1, a2]) (by rw [a1, a2]; exact Or.inl rfl)
    · exact mk _ (by simp) (by simp) (by simpa using abs_le.2 ht) (by simp)

/-- Exact boundary integral of a function of `x`. -/
lemma tri_boundary (hh : 0 < h) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ z in frontier (tri h), φ z.re ∂μH[1] =
      2 * √(1 + h^2) * (∫ x in (0:ℝ)..1, φ x) + 2 * h * φ 1 := by
  set s := √(1 + h^2) with hsdef
  have hs2 : s^2 = 1 + h^2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hn : ∀ e : ℝ, e = h/s ∨ e = -(h/s) → ‖(⟨1/s, e⟩ : ℂ)‖ = 1 := by
    intro e he
    have h2 : ‖(⟨1/s, e⟩ : ℂ)‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      rcases he with rfl | rfl <;> field_simp <;> linarith
    nlinarith [norm_nonneg (⟨1/s, e⟩ : ℂ)]
  have fin : ∀ (p v : ℂ) (a b : ℝ), μH[1] ((fun t : ℝ => p + t * v) '' Icc a b) < ∞ := by
    intro p v a b
    have hl : LipschitzWith ‖v‖₊ fun t : ℝ => p + t * v :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
          Complex.norm_real, Real.dist_eq, Real.norm_eq_abs, mul_comm]; rfl
    refine (hl.hausdorffMeasure_image_le zero_le_one _).trans_lt ?_
    rw [hausdorffMeasure_real, Real.volume_Icc]
    simp [ENNReal.mul_lt_top_iff]
  have cpt : ∀ (p v : ℂ) (a b : ℝ), IsCompact ((fun t : ℝ => p + t * v) '' Icc a b) := fun p v a b =>
    isCompact_Icc.image (by fun_prop)
  have hc : Continuous fun z : ℂ => φ z.re := hφ.comp Complex.continuous_re
  have int : ∀ A : Set ℂ, IsCompact A → μH[1] A < ∞ → IntegrableOn (fun z : ℂ => φ z.re) A μH[1] := by
    intro A hA hf
    obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hc.continuousOn
    exact Measure.integrableOn_of_bounded hf.ne hc.aestronglyMeasurable
      ((ae_restrict_iff' hA.measurableSet).2 (.of_forall hC))
  rw [tri_frontier hh hs]
  set S1 := (fun t : ℝ => (0:ℂ) + t * (⟨1/s, h/s⟩ : ℂ)) '' Icc 0 s with hS1
  set S2 := (fun t : ℝ => (0:ℂ) + t * (⟨1/s, -(h/s)⟩ : ℂ)) '' Icc 0 s with hS2
  set S3 := (fun t : ℝ => (1:ℂ) + t * Complex.I) '' Icc (-h) h with hS3
  have i1 := int S1 (cpt _ _ _ _) (fin _ _ _ _)
  have i2 := int S2 (cpt _ _ _ _) (fin _ _ _ _)
  have i3 := int S3 (cpt _ _ _ _) (fin _ _ _ _)
  have slant : ∀ e : ℝ, ∫ t in Icc 0 s, φ ((0:ℂ) + t * (⟨1/s, e⟩ : ℂ)).re = s * ∫ x in (0:ℝ)..1, φ x := by
    intro e
    have : ∀ t : ℝ, ((0:ℂ) + t * (⟨1/s, e⟩ : ℂ)).re = t / s := by intro t; simp; ring
    simp_rw [this]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_comp_div φ hs.ne', zero_div, div_self hs.ne', smul_eq_mul]
  have e1 : ∫ z in S1, φ z.re ∂μH[1] = s * ∫ x in (0:ℝ)..1, φ x := by
    rw [hS1, line_integral _ _ (hn _ (Or.inl rfl)) _ _ (fun z => φ z.re)]; exact slant _
  have e2 : ∫ z in S2, φ z.re ∂μH[1] = s * ∫ x in (0:ℝ)..1, φ x := by
    rw [hS2, line_integral _ _ (hn _ (Or.inr rfl)) _ _ (fun z => φ z.re)]; exact slant _
  have e3 : ∫ z in S3, φ z.re ∂μH[1] = 2 * h * φ 1 := by
    rw [hS3, line_integral _ _ Complex.norm_I _ _ (fun z => φ z.re)]
    have : ∀ t : ℝ, ((1:ℂ) + t * Complex.I).re = 1 := by intro t; simp
    simp_rw [this]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  have m1 : ∀ z ∈ S1, z.im = h * z.re := by
    rintro _ ⟨t, -, rfl⟩; simp; ring
  have m2 : ∀ z ∈ S2, z.im = -(h * z.re) := by
    rintro _ ⟨t, -, rfl⟩; simp; ring
  have m3 : ∀ z ∈ S3, z.re = 1 := by
    rintro _ ⟨t, -, rfl⟩; simp
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  have d23 : AEDisjoint μH[1] S2 S3 := by
    refine measure_mono_null (t := {(⟨1, -h⟩ : ℂ)}) ?_ (measure_singleton _)
    rintro z ⟨a, b⟩
    have a := m2 z a; have b := m3 z b
    apply Complex.ext <;> simp [a, b]
  have d1 : AEDisjoint μH[1] S1 (S2 ∪ S3) := by
    refine measure_mono_null (t := {(0:ℂ), (⟨1, h⟩ : ℂ)}) ?_ ((Set.toFinite _).measure_zero _)
    rintro z ⟨a, b | b⟩
    · have a := m1 z a; have b := m2 z b
      have hz : z.re = 0 := by
        have : h * z.re = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hh.ne'
      left; apply Complex.ext <;> simp [a, hz]
    · have a := m1 z a; have b := m3 z b
      right; apply Complex.ext <;> simp [a, b]
  rw [setIntegral_union₀ d1 ((cpt _ _ _ _).union (cpt _ _ _ _)).measurableSet.nullMeasurableSet i1 (i2.union i3),
    setIntegral_union₀ d23 (cpt _ _ _ _).measurableSet.nullMeasurableSet i2 i3, e1, e2, e3]
  ring

lemma tri_perimeter (hh : 0 < h) : perimeter (tri h) = 2 * √(1 + h^2) + 2 * h := by
  have := tri_boundary hh (fun _ => 1) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    intervalIntegral.integral_const, sub_zero] at this
  rw [perimeter, this]

/-- Energy of a trial function depending on `x` only. -/
lemma tri_energy (hh : 0 < h) (β : ℝ) (φ φ' : ℝ → ℝ) (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (hc : Continuous φ') :
    energy (tri h) β (fun z => φ z.re) = 2 * h * (∫ x in (0:ℝ)..1, φ' x ^ 2 * x) +
      β * (2 * √(1 + h^2) * (∫ x in (0:ℝ)..1, φ x ^ 2) + 2 * h * φ 1 ^ 2) := by
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hf : ∀ z : ℂ, ‖fderiv ℝ (fun z : ℂ => φ z.re) z‖ ^ 2 = φ' z.re ^ 2 := by
    intro z
    have := ((hd z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).fderiv
    have e : fderiv ℝ (fun z : ℂ => φ z.re) z = φ' z.re • Complex.reCLM := by
      refine Eq.trans this ?_
      ext <;> simp [mul_comm]
    rw [e, norm_smul, Complex.reCLM_norm, mul_one, Real.norm_eq_abs, sq_abs]
  rw [energy]
  simp_rw [hf]
  rw [tri_integral hh (fun x => φ' x ^ 2) (by fun_prop),
    tri_boundary hh (fun x => φ x ^ 2) (by fun_prop)]

end RobinDisc
