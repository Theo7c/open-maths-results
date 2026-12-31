import NEUMANN.Rint
/-! Arclength (one-dimensional Hausdorff measure) on arcs of the unit circle, length at most 2. -/
open MeasureTheory Set
open scoped Real ENNReal NNReal
namespace Neumann

/-- The unit circle, by angle. -/
noncomputable def cis (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma cis_cont : Continuous cis := by unfold cis; fun_prop
lemma cis_eq (t : ℝ) : cis t = ⟨Real.cos t, Real.sin t⟩ := by
  apply Complex.ext
  · simp [cis, Complex.exp_ofReal_mul_I_re]
  · simp [cis, Complex.exp_ofReal_mul_I_im]
lemma cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

lemma cis_dist (s t : ℝ) : dist (cis s) (cis t) = 2 * |Real.sin ((s-t)/2)| := by
  rw [Complex.dist_eq_re_im, cis_eq, cis_eq]
  have h : (Real.cos s - Real.cos t)^2 + (Real.sin s - Real.sin t)^2 = (2 * Real.sin ((s-t)/2))^2 := by
    have h1 : Real.cos (s - t) = 1 - 2 * Real.sin ((s-t)/2)^2 := by
      have := Real.cos_two_mul ((s-t)/2)
      rw [mul_div_cancel₀ _ (two_ne_zero)] at this
      have := Real.sin_sq_add_cos_sq ((s-t)/2)
      linarith
    rw [Real.cos_sub] at h1
    nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]
  simp only
  rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma cis_lip : LipschitzWith 1 cis := LipschitzWith.of_dist_le_mul fun s t => by
  rw [cis_dist, Real.dist_eq, NNReal.coe_one, one_mul]
  have := Real.abs_sin_le_abs (x := (s-t)/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at this
  linarith

lemma cis_inj {b : ℝ} (hb : b ≤ 1) : InjOn cis (Icc (-b) b) := by
  intro s hs t ht h
  have h1 := cis_dist s t
  rw [h, dist_self] at h1
  have h2 : Real.sin ((s-t)/2) = 0 := by
    have := abs_nonneg (Real.sin ((s-t)/2)); exact abs_eq_zero.1 (by linarith)
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_gt_three, hs.1, hs.2, ht.1, ht.2])
    (by linarith [Real.pi_gt_three, hs.1, hs.2, ht.1, ht.2])).1 h2
  linarith

/-- Chords are almost as long as arcs. -/
lemma chord {d s t : ℝ} (hd : |s - t| ≤ d) (hd1 : d ≤ 1) : (1 - d^2) * |s - t| ≤ dist (cis s) (cis t) := by
  have k : ∀ u : ℝ, 0 ≤ u → u ≤ d → (1 - d^2) * u ≤ 2 * Real.sin (u/2) := by
    intro u h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · simp
    · have := Real.sin_gt_sub_cube (x := u/2) (by linarith)
      have h2 : u^2 ≤ d^2 := pow_le_pow_left₀ h0.le h1 2
      nlinarith [mul_le_mul_of_nonneg_right h2 h0.le, pow_pos h0 3]
  rw [cis_dist]
  rcases le_total 0 (s-t) with h | h
  · rw [abs_of_nonneg h] at hd ⊢
    exact (k _ h hd).trans (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le)
  · rw [abs_of_nonpos h] at hd ⊢
    refine (k _ (neg_nonneg.2 h) hd).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    rw [neg_div, Real.sin_neg]; exact neg_le_abs _

lemma arc_small {x y d : ℝ} (hxy : y - x ≤ d) (h0 : 0 < d) (hd1 : d < 1) :
    ENNReal.ofReal (1 - d^2) * volume (Ioc x y) ≤ μH[1] (cis '' Ioc x y) := by
  have hk : 0 < 1 - d^2 := by nlinarith
  let K : ℝ≥0 := ⟨(1 - d^2)⁻¹, (inv_pos.2 hk).le⟩
  have hK : (K : ℝ) = (1 - d^2)⁻¹ := rfl
  let g : Ioc x y → ℂ := fun t => cis t
  have ha : AntilipschitzWith K g := AntilipschitzWith.of_le_mul_dist fun s t => by
    have hs := s.2; have ht := t.2
    have := chord (d := d) (s := s) (t := t) (abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩) hd1.le
    rw [hK, Subtype.dist_eq, Real.dist_eq, ← div_eq_inv_mul, le_div_iff₀ hk, mul_comm]; exact this
  have h := ha.le_hausdorffMeasure_image zero_le_one univ
  have e1 : g '' univ = cis '' Ioc x y := by
    ext z; constructor
    · rintro ⟨t, -, rfl⟩; exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, mem_univ _, rfl⟩
  have e2 : μH[1] (univ : Set (Ioc x y)) = volume (Ioc x y) := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one), image_univ,
      Subtype.range_coe, hausdorffMeasure_real]
  rw [e1, e2, ENNReal.rpow_one] at h
  refine (mul_le_mul' le_rfl h).trans ?_
  have : ENNReal.ofReal (1 - d^2) * (K : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, hK, ← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, this, one_mul]

lemma arc_meas {b : ℝ} (hb : b ≤ 1) {T : Set ℝ} (hT : MeasurableSet T) (h : T ⊆ Icc (-b) b) :
    MeasurableSet (cis '' T) :=
  hT.image_of_continuousOn_injOn cis_cont.continuousOn ((cis_inj hb).mono h)

lemma arc_bisect {b d : ℝ} (hb : b ≤ 1) (h0 : 0 < d) (hd1 : d < 1) (n : ℕ) :
    ∀ x y, Ioc x y ⊆ Icc (-b) b → y - x ≤ 2^n * d →
      ENNReal.ofReal (1 - d^2) * volume (Ioc x y) ≤ μH[1] (cis '' Ioc x y) := by
  induction n with
  | zero => intro x y _ h; exact arc_small (by simpa using h) h0 hd1
  | succ n ih =>
    intro x y hs h
    rcases le_or_gt y x with hxy | hxy
    · simp [Ioc_eq_empty_of_le hxy]
    have e : Ioc x y = Ioc x ((x+y)/2) ∪ Ioc ((x+y)/2) y :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have s1 : Ioc x ((x+y)/2) ⊆ Icc (-b) b := (by rw [e] at hs; exact subset_union_left.trans hs)
    have s2 : Ioc ((x+y)/2) y ⊆ Icc (-b) b := (by rw [e] at hs; exact subset_union_right.trans hs)
    have dj : Disjoint (Ioc x ((x+y)/2)) (Ioc ((x+y)/2) y) := Ioc_disjoint_Ioc_of_le le_rfl
    have dj' : Disjoint (cis '' Ioc x ((x+y)/2)) (cis '' Ioc ((x+y)/2) y) :=
      by
      rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
      rw [cis_inj hb (s2 hv) (s1 hu) h] at hv
      exact disjoint_left.1 dj hu hv
    rw [pow_succ] at h
    rw [e, image_union, measure_union dj measurableSet_Ioc, mul_add,
      measure_union dj' (arc_meas hb measurableSet_Ioc s2)]
    exact add_le_add (ih _ _ s1 (by linarith)) (ih _ _ s2 (by linarith))

lemma arc_total {b : ℝ} (hb : b ≤ 1) : volume (Icc (-b) b) ≤ μH[1] (cis '' Icc (-b) b) := by
  have h : ∀ d ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (1 - d^2) * volume (Ioc (-b) b) ≤ μH[1] (cis '' Ioc (-b) b) := by
    intro d hd
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b - -b) / d) (one_lt_two (α := ℝ))
    exact arc_bisect hb hd.1 hd.2 n _ _ Ioc_subset_Icc_self ((div_lt_iff₀ hd.1).1 hn).le
  have ht : Filter.Tendsto (fun d : ℝ => ENNReal.ofReal (1 - d^2) * volume (Ioc (-b) b)) (nhdsWithin 0 (Ioi 0))
      (nhds (ENNReal.ofReal (1 - 0^2) * volume (Ioc (-b) b))) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr (by simp))
    exact ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun d : ℝ => 1 - d^2)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h2 := le_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) h)
  have e : volume (Icc (-b) b) = volume (Ioc (-b) b) := by simp
  rw [e]
  refine le_trans ?_ (h2.trans (measure_mono (image_mono Ioc_subset_Icc_self)))
  simp

/-- Arclength on an arc is the angle. -/
lemma arc_measure {b : ℝ} (hb : b ≤ 1) (hb0 : 0 ≤ b) :
    (μH[1] : Measure ℂ).restrict (cis '' Icc (-b) b) = Measure.map cis (volume.restrict (Icc (-b) b)) := by
  ext s hs
  have up : ∀ T : Set ℝ, μH[1] (cis '' T) ≤ volume T := fun T => by
    simpa [hausdorffMeasure_real] using cis_lip.hausdorffMeasure_image_le zero_le_one T
  rw [Measure.restrict_apply hs, Measure.map_apply cis_cont.measurable hs,
    Measure.restrict_apply (cis_cont.measurable hs)]
  set T := cis ⁻¹' s ∩ Icc (-b) b with hT
  have mT : MeasurableSet T := (cis_cont.measurable hs).inter measurableSet_Icc
  have e : s ∩ cis '' Icc (-b) b = cis '' T := by
    rw [hT, inter_comm (cis ⁻¹' s), image_inter_preimage, inter_comm]
  rw [e]
  refine le_antisymm (up T) ?_
  have mD : MeasurableSet (Icc (-b) b \ T) := measurableSet_Icc.diff mT
  have hTs : T ⊆ Icc (-b) b := inter_subset_right
  have h1 : volume T + volume (Icc (-b) b \ T) ≤ μH[1] (cis '' T) + volume (Icc (-b) b \ T) := by
    rw [show volume T + volume (Icc (-b) b \ T) = volume (Icc (-b) b) by
      rw [← measure_union disjoint_sdiff_right mD, union_sdiff_cancel hTs]]
    calc volume (Icc (-b) b) ≤ μH[1] (cis '' Icc (-b) b) := arc_total hb
      _ = μH[1] (cis '' T ∪ cis '' (Icc (-b) b \ T)) := by rw [← image_union, union_sdiff_cancel hTs]
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl (up _))
  refine (ENNReal.add_le_add_iff_right ?_).1 h1
  exact ((measure_mono sdiff_subset).trans_lt (by simp)).ne

lemma arc {b : ℝ} (hb : b ≤ 1) (hb0 : 0 ≤ b) {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ z in cis '' Icc (-b) b, f z ∂μH[1] = ∫ t in (-b)..b, f (cis t) ∧
    IntegrableOn f (cis '' Icc (-b) b) μH[1] ∧ MeasurableSet (cis '' Icc (-b) b) := by
  have i : IntegrableOn (fun t => f (cis t)) (Icc (-b) b) :=
    (hf.comp cis_cont).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨?_, ?_, (isCompact_Icc.image cis_cont).measurableSet⟩
  · rw [arc_measure hb hb0, integral_map cis_cont.aemeasurable hf.aestronglyMeasurable,
      intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  · rw [IntegrableOn, arc_measure hb hb0]
    exact (integrable_map_measure hf.aestronglyMeasurable cis_cont.aemeasurable).2 i

end Neumann
