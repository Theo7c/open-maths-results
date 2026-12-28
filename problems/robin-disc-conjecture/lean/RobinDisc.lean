import Mathlib
open MeasureTheory Set Metric
open scoped Real ENNReal

/-! The Freitas–Laugesen statement: among bounded convex planar domains, the disc minimises
`A · λ₁(Ω; α/L)` for every real `α`. The plane is `ℂ` with its Euclidean norm. -/
namespace RobinDisc

/-- Area: Lebesgue measure. -/
noncomputable def area (Ω : Set ℂ) : ℝ := (volume Ω).toReal

/-- Perimeter: one-dimensional Hausdorff measure of the boundary. -/
noncomputable def perimeter (Ω : Set ℂ) : ℝ := (μH[1] (frontier Ω)).toReal

/-- Robin energy: Dirichlet integral plus `β` times the boundary integral of `u²`. -/
noncomputable def energy (Ω : Set ℂ) (β : ℝ) (u : ℂ → ℝ) : ℝ :=
  (∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2) + β * ∫ z in frontier Ω, u z ^ 2 ∂μH[1]

/-- First Robin eigenvalue: infimum of the Rayleigh quotient over `C¹` functions on the plane.
For a bounded convex domain their restrictions are dense in `H¹(Ω)`, so this is the usual value. -/
noncomputable def robinEigenvalue (Ω : Set ℂ) (β : ℝ) : ℝ :=
  sInf {q | ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ 0 < (∫ z in Ω, u z ^ 2) ∧
    q = energy Ω β u / ∫ z in Ω, u z ^ 2}

/-- The scale-invariant quantity `A · λ₁(Ω; α/L)`. -/
noncomputable def F (Ω : Set ℂ) (α : ℝ) : ℝ := area Ω * robinEigenvalue Ω (α / perimeter Ω)

/-- The conjecture. -/
def Conjecture : Prop := ∀ (α : ℝ) (Ω : Set ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  Ω.Nonempty → F (ball 0 1) α ≤ F Ω α

end RobinDisc

/-! ### The disc -/
namespace RobinDisc

lemma circ_lt_top : μH[1] (sphere (0:ℂ) 1) < ∞ := by
  have h : sphere (0:ℂ) 1 ⊆ circleMap 0 1 '' Icc 0 (2*π) := by
    intro z hz
    have : z ∈ range (circleMap 0 1) := by rw [range_circleMap]; simpa using hz
    obtain ⟨t, rfl⟩ := this
    obtain ⟨y, hy, he⟩ := (periodic_circleMap 0 1).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨y, Ico_subset_Icc_self hy, he.symm⟩
  refine (measure_mono h).trans_lt ?_
  refine ((lipschitzWith_circleMap 0 1).hausdorffMeasure_image_le zero_le_one _).trans_lt ?_
  rw [hausdorffMeasure_real]
  simp [ENNReal.mul_lt_top_iff]

lemma circ_pos : 0 < μH[1] (sphere (0:ℂ) 1) := by
  have hl : LipschitzWith 1 Complex.re :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Complex.dist_eq, Real.dist_eq] using Complex.abs_re_le_norm (x - y)
  have h := hl.hausdorffMeasure_image_le zero_le_one (sphere (0:ℂ) 1)
  have h2 : Icc (-1:ℝ) 1 ⊆ Complex.re '' sphere (0:ℂ) 1 := by
    intro x hx
    refine ⟨Complex.exp (Real.arccos x * Complex.I), by simp, ?_⟩
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hx.1 hx.2]
  have h3 := (measure_mono (μ := (μH[1] : Measure ℝ)) h2).trans h
  rw [hausdorffMeasure_real, Real.volume_Icc] at h3
  refine lt_of_lt_of_le ?_ (by simpa using h3)
  norm_num

/-- The boundary integral on the unit circle is `L/(2π)` times the angular integral. -/
lemma circ_integral (g : ℂ → ℝ) (hg : Continuous g) :
    2*π * ∫ z in sphere (0:ℂ) 1, g z ∂μH[1] =
      (μH[1] (sphere (0:ℂ) 1)).toReal * ∫ t in (-π)..π, g (circleMap 0 1 t) := by
  set S := sphere (0:ℂ) 1
  have hS : MeasurableSet S := isClosed_sphere.measurableSet
  have : IsFiniteMeasure (μH[1].restrict S) := ⟨by simpa using circ_lt_top⟩
  have rot : ∀ t : ℝ, ∫ z in S, g (circleMap 0 1 t * z) ∂μH[1] = ∫ z in S, g z ∂μH[1] := by
    intro t
    let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp t)
    have he : ∀ z, e z = circleMap 0 1 t * z := by intro z; simp [e, circleMap, rotation_apply]
    have hp : MeasurePreserving e μH[1] μH[1] :=
      ⟨e.continuous.measurable, e.toIsometryEquiv.map_hausdorffMeasure 1⟩
    have hpre : e ⁻¹' S = S := by ext z; simp [S]
    have := hp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding g S
    rw [hpre] at this
    simpa [he] using this
  have hc : Continuous (Function.uncurry fun (t:ℝ) (z:ℂ) => g (circleMap 0 1 t * z)) :=
    hg.comp (((continuous_circleMap 0 1).comp continuous_fst).mul continuous_snd)
  have per : ∀ z ∈ S, ∫ t in (-π)..π, g (circleMap 0 1 t * z) = ∫ t in (-π)..π, g (circleMap 0 1 t) := by
    intro z hz
    obtain ⟨s, rfl⟩ : z ∈ range (circleMap 0 1) := by rw [range_circleMap]; simpa [S] using hz
    have hm : ∀ t, circleMap 0 1 t * circleMap 0 1 s = circleMap 0 1 (t+s) := by
      intro t; simp [circleMap, ← Complex.exp_add, add_mul]
    simp_rw [hm]
    rw [intervalIntegral.integral_comp_add_right (fun t => g (circleMap 0 1 t)) s]
    have hq : Function.Periodic (fun t => g (circleMap 0 1 t)) (2*π) :=
      fun t => by simp only [periodic_circleMap 0 1 t]
    have := hq.intervalIntegral_add_eq (-π + s) (-π)
    convert this using 2 <;> ring
  have sw : ∫ t in (-π)..π, ∫ z in S, g (circleMap 0 1 t * z) ∂μH[1] =
      ∫ z in S, (∫ t in (-π)..π, g (circleMap 0 1 t * z)) ∂μH[1] := by
    refine intervalIntegral_integral_swap ?_
    obtain ⟨C, hC⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
    have : IsFiniteMeasure (volume.restrict (uIoc (-π) π)) := ⟨by simp [uIoc]⟩
    refine Integrable.of_bound hc.aestronglyMeasurable C ?_
    have hz : ∀ᵐ z ∂(μH[1].restrict S), z ∈ S := ae_restrict_mem hS
    refine (Measure.quasiMeasurePreserving_snd.ae hz).mono ?_
    rintro ⟨t, z⟩ hz
    exact hC _ (by simpa [S] using hz)
  simp_rw [rot] at sw
  rw [setIntegral_congr_fun hS per] at sw
  simp only [intervalIntegral.integral_const, setIntegral_const, smul_eq_mul, Measure.real] at sw
  rw [← sw]; ring

/-- Divergence identity on the disc. -/
lemma disc_div (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    ∫ t in (-π)..π, u (circleMap 0 1 t) ^ 2 =
      ∫ z in ball (0:ℂ) 1, (2 * u z ^ 2 + 2 * u z * fderiv ℝ u z z) := by
  set G : ℂ → ℝ := fun z => 2 * u z ^ 2 + 2 * u z * fderiv ℝ u z z
  have hG : Continuous G := by
    have := hu.continuous
    have := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_id
    fun_prop
  have hcs : Continuous fun p : ℝ × ℝ => (p.1:ℂ) * Complex.exp (p.2 * Complex.I) := by fun_prop
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have e1 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p.1 • (ball (0:ℂ) 1).indicator G (Complex.polarCoord.symm p) =
      ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π, p.1 * G ((p.1:ℂ) * Complex.exp (p.2 * Complex.I)) := by
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨r, t⟩
    have hs : Complex.polarCoord.symm (r, t) = (r:ℂ) * Complex.exp (t * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]; push_cast; ring
    by_cases h0 : 0 < r
    · by_cases ht : t ∈ Ioo (-π) π
      · by_cases h1 : r < 1
        · simp [indicator, h0, h1, ht.1, ht.2, hs, abs_of_pos h0]
        · simp [indicator, h0, h1, ht.1, ht.2, hs, abs_of_pos h0]
      · simp only [indicator, mem_prod, ht, and_false, ite_false]
    · simp [indicator, h0]
  rw [e1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm]
  · rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    have hd : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r : ℝ => r^2 * u (r * Complex.exp (t*Complex.I))^2)
        (r * G ((r:ℂ) * Complex.exp (t*Complex.I))) r := by
      intro r _
      have h1 : HasDerivAt (fun r : ℝ => (r:ℂ) * Complex.exp (t*Complex.I))
          (Complex.exp (t*Complex.I)) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (t*Complex.I))
      have h2 := ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r h1
      have h3 : fderiv ℝ u ((r:ℂ) * Complex.exp (t*Complex.I)) ((r:ℂ) * Complex.exp (t*Complex.I))
          = r * fderiv ℝ u ((r:ℂ) * Complex.exp (t*Complex.I)) (Complex.exp (t*Complex.I)) := by
        rw [← Complex.real_smul, map_smul, smul_eq_mul]
      refine ((hasDerivAt_pow 2 r).mul (h2.pow 2)).congr_deriv ?_
      simp only [G, h3, Function.comp_apply, Pi.pow_apply]; push_cast; ring
    have hci : Continuous fun r : ℝ => r * G ((r:ℂ) * Complex.exp (t*Complex.I)) := by
      have := hG.comp (hcs.comp (Continuous.prodMk_left t)); exact continuous_id.mul this
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at this
    simp only [this]; simp [circleMap]
  · have : Continuous fun p : ℝ × ℝ => p.1 * G ((p.1:ℂ) * Complex.exp (p.2 * Complex.I)) :=
      continuous_fst.mul (hG.comp hcs)
    rw [Measure.prod_restrict]
    exact (this.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

lemma intOn_ball {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f (ball 0 1) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall

/-- Lower bound for the disc, `α = 2πb`, `b ≥ 0`. -/
lemma disc_energy (b : ℝ) (hb : 0 ≤ b) (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) :
    (2*b - b^2) * (∫ z in ball (0:ℂ) 1, u z ^ 2) ≤
      energy (ball 0 1) (2*π*b / perimeter (ball 0 1)) u := by
  have hf : frontier (ball (0:ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hL : 0 < perimeter (ball 0 1) := by
    rw [perimeter, hf]; exact ENNReal.toReal_pos circ_pos.ne' circ_lt_top.ne
  have h1 := circ_integral (fun z => u z ^ 2) (hu.continuous.pow 2)
  rw [disc_div u hu] at h1
  have h2 : 2*π*b / perimeter (ball 0 1) * ∫ z in frontier (ball (0:ℂ) 1), u z ^ 2 ∂μH[1] =
      b * ∫ z in ball (0:ℂ) 1, (2 * u z ^ 2 + 2 * u z * fderiv ℝ u z z) := by
    have : (μH[1] (sphere (0:ℂ) 1)).toReal = perimeter (ball 0 1) := by rw [perimeter, hf]
    rw [this] at h1
    rw [hf, div_mul_eq_mul_div, div_eq_iff hL.ne']; linear_combination b * h1
  have c0 := hu.continuous
  have c1 := hu.continuous_fderiv one_ne_zero
  have c2 := c1.clm_apply continuous_id
  simp only [id] at c2
  rw [energy, h2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (intOn_ball (by fun_prop)) (intOn_ball (by fun_prop))]
  refine setIntegral_mono_on (intOn_ball (by fun_prop)) (intOn_ball (by fun_prop))
    measurableSet_ball fun z hz => ?_
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
  have k1 : |fderiv ℝ u z z| ≤ ‖fderiv ℝ u z‖ := by
    have := (fderiv ℝ u z).le_opNorm z
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (fderiv ℝ u z)]
  have k2 : -(|u z| * ‖fderiv ℝ u z‖) ≤ u z * fderiv ℝ u z z := by
    have := neg_abs_le (u z * fderiv ℝ u z z)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (u z)]
  nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - b * |u z|), sq_abs (u z), mul_le_mul_of_nonneg_left k2 hb]

lemma disc_lower (b : ℝ) (hb : 0 ≤ b) : π * (2*b - b^2) ≤ F (ball 0 1) (2*π*b) := by
  have hA : area (ball 0 1) = π := by simp [area, Complex.volume_ball]
  rw [F, hA]
  refine mul_le_mul_of_nonneg_left (le_csInf ?_ ?_) Real.pi_pos.le
  · refine ⟨_, fun _ => 1, contDiff_const, ?_, rfl⟩
    have := Real.pi_pos
    simpa [Measure.real, Complex.volume_ball] using this
  · rintro q ⟨u, hu, hpos, rfl⟩
    exact (le_div_iff₀ hpos).2 (disc_energy b hb u hu)

end RobinDisc

/-! ### The triangle with vertices `0`, `1 ± i/100` -/
namespace RobinDisc

/-- The open triangle `0 < x < 1`, `|y| < x/100`. -/
def T : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ |z.im| < z.re / 100}

lemma T_open : IsOpen T := by
  have h1 := Complex.continuous_re
  have h2 := Complex.continuous_im
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt h2.abs (h1.div_const _)))

lemma T_convex : Convex ℝ T := by
  rintro z ⟨h1, h2, h3⟩ w ⟨k1, k2, k3⟩ a b ha hb hab
  rw [abs_lt] at h3 k3
  simp only [T, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_lt]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simp only [zero_mul, zero_add, one_mul]; exact ⟨k1, k2, k3⟩
  · have := mul_pos ha h1
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma T_nonempty : T.Nonempty := ⟨1/2, by simp [T]; norm_num⟩

lemma T_sub_ball : T ⊆ ball 0 2 := by
  rintro z ⟨h1, h2, h3⟩
  rw [mem_ball_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
  rw [abs_of_pos h1]; linarith

lemma T_integral (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ z in T, φ z.re = ∫ x in (0:ℝ)..1, φ x * (x / 50) := by
  have hT := T_open.measurableSet
  have hi : IntegrableOn (fun z : ℂ => φ z.re) T :=
    ((hφ.comp Complex.continuous_re).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 2)).mono_set (T_sub_ball.trans ball_subset_closedBall)
  rw [← integral_indicator hT]
  have mp := Complex.volume_preserving_equiv_real_prod.symm
  rw [← mp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding,
    Measure.volume_eq_prod, integral_prod]
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · have : (fun y : ℝ => T.indicator (fun z : ℂ => φ z.re) (Complex.measurableEquivRealProd.symm (x, y)))
          = (Ioo (-(x/100)) (x/100)).indicator fun _ => φ x := by
        ext y
        simp [indicator, T, hx.1, hx.2, abs_lt]
      rw [this, integral_indicator measurableSet_Ioo, indicator_of_mem hx, setIntegral_const,
        Real.volume_real_Ioo_of_le (by linarith [hx.1]), smul_eq_mul]
      ring
    · have : (fun y : ℝ => T.indicator (fun z : ℂ => φ z.re) (Complex.measurableEquivRealProd.symm (x, y)))
          = fun _ => 0 := by
        ext y
        refine indicator_of_notMem (fun h => hx ⟨?_, ?_⟩) _
        · simpa using h.1
        · simpa using h.2.1
      rw [this, indicator_of_notMem hx, integral_zero]
  · exact mp.integrable_comp_of_integrable ((integrable_indicator_iff hT).2 hi)

lemma T_area : area T = 1/100 := by
  have h := T_integral (fun _ => 1) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, Measure.real] at h
  rw [area, h, intervalIntegral.integral_div, integral_id]; norm_num

lemma T_sq : ∫ z in T, z.re ^ 2 = 1/200 := by
  rw [T_integral (fun x => x^2) (continuous_pow 2)]
  have : ∀ x : ℝ, x^2 * (x/50) = x^3 / 50 := fun x => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_div, integral_pow]; norm_num

/-- Integral over a straight segment, by arclength. -/
lemma line_integral (p v : ℂ) (hv : ‖v‖ = 1) (a b : ℝ) (g : ℂ → ℝ) :
    ∫ z in (fun t : ℝ => p + t * v) '' Icc a b, g z ∂μH[1] = ∫ t in Icc a b, g (p + t * v) := by
  have hi : Isometry fun t : ℝ => p + t * v := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, hv, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]
  have he := hi.isClosedEmbedding.measurableEmbedding
  have hm := hi.map_hausdorffMeasure (d := 1) (Or.inl zero_le_one)
  have h1 : μH[1].restrict ((fun t : ℝ => p + t * v) '' Icc a b) =
      (Measure.map (fun t : ℝ => p + t * v) μH[1]).restrict ((fun t : ℝ => p + t * v) '' Icc a b) := by
    rw [hm, Measure.restrict_restrict_of_subset (image_subset_range _ _)]
  rw [h1, he.setIntegral_map, he.injective.preimage_image, hausdorffMeasure_real]

/-- A point of the closed triangle outside the open one is on one of three segments. -/
lemma frontier_sub (s : ℝ) (hs : 0 < s) :
    frontier T ⊆ (fun t : ℝ => (0:ℂ) + t * (⟨1/s, 1/(100*s)⟩ : ℂ)) '' Icc 0 s ∪
      ((fun t : ℝ => (0:ℂ) + t * (⟨1/s, -(1/(100*s))⟩ : ℂ)) '' Icc 0 s ∪
        (fun t : ℝ => (1:ℂ) + t * Complex.I) '' Icc (-(1/100)) (1/100)) := by
  intro z hz
  rw [T_open.frontier_eq] at hz
  have hc : z ∈ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ z.re / 100} := by
    refine closure_minimal ?_ ?_ hz.1
    · rintro w ⟨h1, h2, h3⟩; exact ⟨h1.le, h2.le, h3.le⟩
    · have h1 := Complex.continuous_re
      have h2 := Complex.continuous_im
      exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
        (isClosed_le h2.abs (h1.div_const _)))
  obtain ⟨h1, h2, h3⟩ := hc
  have h4 := abs_le.1 h3
  have key : z.im = z.re/100 ∨ z.im = -(z.re/100) ∨ z.re = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    have l1 : z.im < z.re/100 := lt_of_le_of_ne h4.2 c1
    have l2 : -(z.re/100) < z.im := lt_of_le_of_ne h4.1 (Ne.symm c2)
    exact hz.2 ⟨by linarith, lt_of_le_of_ne h2 c3, abs_lt.2 ⟨l2, l1⟩⟩
  rcases key with h | h | h
  · refine Or.inl ⟨z.re * s, ⟨by positivity, by nlinarith⟩, ?_⟩
    apply Complex.ext <;> simp [h] <;> field_simp
  · refine Or.inr (Or.inl ⟨z.re * s, ⟨by positivity, by nlinarith⟩, ?_⟩)
    apply Complex.ext <;> simp [h] <;> field_simp
  · refine Or.inr (Or.inr ⟨z.im, ⟨by linarith, by linarith⟩, ?_⟩)
    apply Complex.ext <;> simp [h]

lemma re_lip : LipschitzWith 1 Complex.re :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Complex.dist_eq, Real.dist_eq] using Complex.abs_re_le_norm (x - y)

/-- Each slanted side is in the boundary and has length at least `1`. -/
lemma perim_lower : 2 ≤ μH[1] (frontier T) := by
  have side : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ x ∈ Ioo (0:ℝ) 1, (⟨x, e*x/100⟩ : ℂ) ∈ frontier T := by
    intro e he x hx
    rw [T_open.frontier_eq]
    constructor
    · have hc : Continuous fun c : ℝ => (⟨x, c*(e*x/100)⟩ : ℂ) := by
        have : (fun c : ℝ => (⟨x, c*(e*x/100)⟩ : ℂ)) = fun c : ℝ => (x:ℂ) + ((c*(e*x/100) : ℝ):ℂ) * Complex.I := by
          ext c; apply Complex.ext <;> simp
        rw [this]; fun_prop
      have hm : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
      have := map_mem_closure hc hm (t := T) (fun c hc' => ?_)
      · simpa using this
      · refine ⟨hx.1, hx.2, ?_⟩
        have hp := mul_pos hc'.1 hx.1
        rcases he with rfl | rfl <;> rw [abs_lt] <;> constructor <;> dsimp only <;> nlinarith [hc'.2, hx.1]
    · rintro ⟨-, -, h⟩
      have := hx.1
      rcases he with rfl | rfl
      · have e : (1*x/100 : ℝ) = x/100 := by ring
        simp only [e, abs_of_pos (by linarith : 0 < x/100), lt_irrefl] at h
      · have e : (-1*x/100 : ℝ) = -(x/100) := by ring
        simp only [e, abs_neg, abs_of_pos (by linarith : 0 < x/100), lt_irrefl] at h
  have len : ∀ A : Set ℂ, Ioo (0:ℝ) 1 ⊆ Complex.re '' A → 1 ≤ μH[1] A := by
    intro A hA
    have h := (measure_mono (μ := (μH[1] : Measure ℝ)) hA).trans
      (re_lip.hausdorffMeasure_image_le zero_le_one A)
    rw [hausdorffMeasure_real, Real.volume_Ioo] at h
    simpa using h
  have hm : MeasurableSet {z : ℂ | 0 < z.im} := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  rw [← measure_inter_add_sdiff (frontier T) hm, ← one_add_one_eq_two]
  refine add_le_add (len _ fun x hx => ?_) (len _ fun x hx => ?_)
  · refine ⟨⟨x, 1*x/100⟩, ⟨side 1 (Or.inl rfl) x hx, ?_⟩, rfl⟩
    have := hx.1; simp only [mem_ofPred_eq]; linarith
  · refine ⟨⟨x, -1*x/100⟩, ⟨side (-1) (Or.inr rfl) x hx, ?_⟩, rfl⟩
    have := hx.1; simp only [mem_ofPred_eq, not_lt]; linarith

end RobinDisc

/-! ### The counterexample at `α = 1` -/
namespace RobinDisc

/-- Boundary integral of `x²` over the triangle: at most `0.69`. -/
lemma T_boundary : ∫ z in frontier T, z.re ^ 2 ∂μH[1] ≤ 0.69 ∧ μH[1] (frontier T) < ∞ := by
  set s := √(1 + (1/100)^2) with hsdef
  have hs2 : s^2 = 1 + (1/100)^2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs1 : s ≤ 1.001 := by nlinarith
  have hn : ∀ e : ℝ, e = 1/(100*s) ∨ e = -(1/(100*s)) → ‖(⟨1/s, e⟩ : ℂ)‖ = 1 := by
    intro e he
    have h2 : ‖(⟨1/s, e⟩ : ℂ)‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      rcases he with rfl | rfl <;> field_simp <;> nlinarith
    nlinarith [norm_nonneg (⟨1/s, e⟩ : ℂ)]
  set S1 := (fun t : ℝ => (0:ℂ) + t * (⟨1/s, 1/(100*s)⟩ : ℂ)) '' Icc 0 s with hS1
  set S2 := (fun t : ℝ => (0:ℂ) + t * (⟨1/s, -(1/(100*s))⟩ : ℂ)) '' Icc 0 s with hS2
  set S3 := (fun t : ℝ => (1:ℂ) + t * Complex.I) '' Icc (-(1/100)) (1/100) with hS3
  have hsub : frontier T ⊆ S1 ∪ (S2 ∪ S3) := frontier_sub s hs
  have fin : ∀ (p v : ℂ) (a b : ℝ), μH[1] ((fun t : ℝ => p + t * v) '' Icc a b) < ∞ := by
    intro p v a b
    have hl : LipschitzWith ‖v‖₊ fun t : ℝ => p + t * v :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
          Complex.norm_real, Real.dist_eq, Real.norm_eq_abs, mul_comm]; rfl
    refine (hl.hausdorffMeasure_image_le zero_le_one _).trans_lt ?_
    rw [hausdorffMeasure_real, Real.volume_Icc]
    simp [ENNReal.mul_lt_top_iff]
  have f1 : μH[1] S1 < ∞ := fin _ _ _ _
  have f2 : μH[1] S2 < ∞ := fin _ _ _ _
  have f3 : μH[1] S3 < ∞ := fin _ _ _ _
  have cpt : ∀ (p v : ℂ) (a b : ℝ), IsCompact ((fun t : ℝ => p + t * v) '' Icc a b) := fun p v a b =>
    isCompact_Icc.image (by fun_prop)
  have hc : Continuous fun z : ℂ => z.re ^ 2 := Complex.continuous_re.pow 2
  have int : ∀ A : Set ℂ, IsCompact A → μH[1] A < ∞ → IntegrableOn (fun z : ℂ => z.re^2) A μH[1] := by
    intro A hA hf
    obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hc.continuousOn
    exact Measure.integrableOn_of_bounded hf.ne hc.aestronglyMeasurable
      ((ae_restrict_iff' hA.measurableSet).2 (.of_forall hC))
  have i1 := int S1 (cpt _ _ _ _) f1
  have i2 := int S2 (cpt _ _ _ _) f2
  have i3 := int S3 (cpt _ _ _ _) f3
  have slant : ∀ e : ℝ, ∫ t in Icc 0 s, ((0:ℂ) + t * (⟨1/s, e⟩ : ℂ)).re ^ 2 = s/3 := by
    intro e
    have : ∀ t : ℝ, ((0:ℂ) + t * (⟨1/s, e⟩ : ℂ)).re ^ 2 = t^2 / s^2 := by
      intro t; simp; field_simp
    simp_rw [this]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_div, integral_pow]
    field_simp; ring
  have e1 : ∫ z in S1, z.re^2 ∂μH[1] = s/3 := by
    rw [hS1, line_integral _ _ (hn _ (Or.inl rfl)) _ _ (fun z => z.re^2)]; exact slant _
  have e2 : ∫ z in S2, z.re^2 ∂μH[1] = s/3 := by
    rw [hS2, line_integral _ _ (hn _ (Or.inr rfl)) _ _ (fun z => z.re^2)]; exact slant _
  have e3 : ∫ z in S3, z.re^2 ∂μH[1] = 1/50 := by
    rw [hS3, line_integral _ _ Complex.norm_I _ _ (fun z => z.re^2)]
    simp; norm_num
  have nn : ∀ μ : Measure ℂ, 0 ≤ᵐ[μ] fun z : ℂ => z.re^2 := fun μ => .of_forall fun z => sq_nonneg _
  have un : ∀ A B : Set ℂ, IntegrableOn (fun z : ℂ => z.re^2) A μH[1] →
      IntegrableOn (fun z : ℂ => z.re^2) B μH[1] →
      ∫ z in A ∪ B, z.re^2 ∂μH[1] ≤ (∫ z in A, z.re^2 ∂μH[1]) + ∫ z in B, z.re^2 ∂μH[1] := by
    intro A B hA hB
    rw [← integral_add_measure hA hB]
    exact integral_mono_measure (Measure.restrict_union_le A B) (nn _) (Integrable.add_measure hA hB)
  refine ⟨?_, (measure_mono hsub).trans_lt ?_⟩
  · have h1 := setIntegral_mono_set (i1.union (i2.union i3)) (nn _) (LE.le.eventuallySubset hsub)
    have h2 := un S1 (S2 ∪ S3) i1 (i2.union i3)
    have h3 := un S2 S3 i2 i3
    rw [e1] at h2; rw [e2, e3] at h3
    linarith
  · exact (measure_union_lt_top f1 (measure_union_lt_top f2 f3))

lemma T_upper : F T 1 ≤ 0.71 := by
  obtain ⟨hb, hfin⟩ := T_boundary
  have hL : 2 ≤ perimeter T := by
    have := ENNReal.toReal_mono hfin.ne perim_lower
    simpa [perimeter] using this
  have hE : energy T (1 / perimeter T) Complex.re ≤ 0.355 := by
    have h1 : ∫ z in T, ‖fderiv ℝ Complex.re z‖ ^ 2 = 1/100 := by
      have : ∀ z : ℂ, fderiv ℝ Complex.re z = Complex.reCLM := fun z => Complex.reCLM.fderiv
      simp_rw [this, Complex.reCLM_norm]
      have := T_area
      simp only [area] at this
      simp [Measure.real, this]
    have h2 : 1 / perimeter T ≤ 1/2 := one_div_le_one_div_of_le two_pos hL
    have h3 : 0 ≤ 1 / perimeter T := by positivity
    have h4 : 0 ≤ ∫ z in frontier T, z.re ^ 2 ∂μH[1] := integral_nonneg fun z => sq_nonneg _
    rw [energy, h1]
    nlinarith
  have hin : robinEigenvalue T (1 / perimeter T) ≤ energy T (1 / perimeter T) Complex.re / (1/200) := by
    refine csInf_le ⟨0, ?_⟩ ⟨Complex.re, Complex.reCLM.contDiff, by rw [T_sq]; norm_num, by rw [T_sq]⟩
    rintro q ⟨u, -, hpos, rfl⟩
    refine div_nonneg (add_nonneg (integral_nonneg fun z => sq_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun z => sq_nonneg _))) hpos.le
  rw [F, T_area]
  linarith

lemma disc_value : 0.92 < F (ball 0 1) 1 := by
  have hp := Real.pi_pos
  have h := disc_lower (1/(2*π)) (by positivity)
  have e1 : 2*π*(1/(2*π)) = 1 := by field_simp
  have e2 : π * (2*(1/(2*π)) - (1/(2*π))^2) = 1 - 1/(4*π) := by field_simp; ring
  rw [e1, e2] at h
  refine lt_of_lt_of_le ?_ h
  have : 1/(4*π) < 1/(4*3.14) := one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.pi_gt_d2])
  norm_num at this ⊢; linarith

/-- An explicit thin triangle beats the disc at `α = 1`. -/
theorem triangle_beats_disc : F T 1 ≤ 0.71 ∧ 0.92 < F (ball 0 1) 1 := ⟨T_upper, disc_value⟩

/-- The Freitas–Laugesen statement, for all real `α`, is false. -/
theorem not_conjecture : ¬ Conjecture := by
  intro h
  have := h 1 T T_open T_convex (isBounded_ball.subset T_sub_ball) T_nonempty
  linarith [T_upper, disc_value]

end RobinDisc

#print axioms RobinDisc.not_conjecture
