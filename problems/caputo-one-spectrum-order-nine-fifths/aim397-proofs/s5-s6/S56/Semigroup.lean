import S56.XSpace

/-!
# The semigroup law `I^κ I^λ = I^{κ+λ}` of the Riemann-Liouville integrals
-/

open MeasureTheory Set

namespace AIM397.S56

open Assembly

/-- The Beta integral on `(u,v)`. -/
lemma beta_int {κ lam u v : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (huv : u < v) :
    ∫ s in Ioo u v, (v - s) ^ (κ - 1) * (s - u) ^ (lam - 1) =
      (v - u) ^ (κ + lam - 1) * (Real.Gamma κ * Real.Gamma lam / Real.Gamma (κ + lam)) := by
  have hx : 0 < v - u := by linarith
  have hG : (Real.Gamma (κ + lam) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1 := Complex.betaIntegral_scaled (lam : ℂ) (κ : ℂ) hx
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (lam : ℂ)) (t := (κ : ℂ))
    (by simpa using hl) (by simpa using hκ)
  have h3 : Complex.betaIntegral lam κ =
      ((Real.Gamma κ * Real.Gamma lam / Real.Gamma (κ + lam) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      add_comm lam κ] at h2
    push_cast
    rw [eq_div_iff hG, mul_comm (Real.Gamma κ : ℂ), h2]
    ring
  have h4 : ∫ s in Ioo u v, (v - s) ^ (κ - 1) * (s - u) ^ (lam - 1) =
      ∫ t in Ioo 0 (v - u), (v - u - t) ^ (κ - 1) * t ^ (lam - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le huv.le, ← intervalIntegral.integral_of_le hx.le]
    have := intervalIntegral.integral_comp_sub_right (a := u) (b := v)
      (fun t => (v - u - t) ^ (κ - 1) * t ^ (lam - 1)) u
    rw [sub_self] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 2; ring
  rw [h4]
  rw [h3, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo] at h1
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_cpow hx.le]
  convert h1 using 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [ht.2]), Complex.ofReal_cpow ht.1.le]
    push_cast
    ring
  · push_cast
    ring_nf

lemma integrable_sub_rpow {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    IntegrableOn (fun s => (v - s) ^ (κ - 1)) (Ioo 0 v) := by
  rcases le_or_gt v 0 with hv | hv
  · simp [Ioo_eq_empty_of_le hv]
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v)
    (by linarith : -1 < κ - 1)).comp_sub_left v
  simp only [sub_zero, sub_self] at h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).1 h.symm

lemma integral_sub_rpow {κ v : ℝ} (hκ : 0 < κ) (hv : 0 ≤ v) :
    ∫ s in Ioo 0 v, (v - s) ^ (κ - 1) = v ^ κ / κ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv]
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := v) (fun t => t ^ (κ - 1)) v
  rw [this, sub_self, sub_zero, integral_rpow (.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hκ.ne', sub_zero]

lemma RL_congr {κ v : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (Ioo 0 v)) : RL κ f v = RL κ g v := by
  unfold RL
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [h hs]

lemma RL_zero (κ : ℝ) (f : ℝ → ℝ) : RL κ f 0 = 0 := by simp [RL]

/-- The semigroup law, for bounded continuous `f`. -/
lemma RL_RL {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (v : ℝ) : RL κ (RL lam f) v = RL (κ + lam) f v := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hG1 := Real.Gamma_pos_of_pos hκ
  have hG2 := Real.Gamma_pos_of_pos hl
  have hG3 := Real.Gamma_pos_of_pos (add_pos hκ hl)
  let k : ℝ × ℝ → ℝ := {q : ℝ × ℝ | q.2 < q.1}.indicator fun q =>
    (v - q.1) ^ (κ - 1) * ((q.1 - q.2) ^ (lam - 1) * f q.2)
  have hD : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} := measurableSet_lt measurable_snd measurable_fst
  have hk : Measurable k := by
    refine Measurable.indicator ?_ hD
    exact ((measurable_const.sub measurable_fst).pow_const _).mul
      (((measurable_fst.sub measurable_snd).pow_const _).mul (hf.measurable.comp measurable_snd))
  set I := volume.restrict (Ioo (0 : ℝ) v)
  have hks : ∀ s ∈ Ioo (0 : ℝ) v, ∀ g : ℝ → ℝ,
      ∫ u, (Iio s).indicator g u ∂I = ∫ u in Ioo (0 : ℝ) s, g u := by
    intro s hs g
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    congr 2; ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs.2⟩⟩
  have hint : Integrable k (I.prod I) := by
    rw [integrable_prod_iff hk.aestronglyMeasurable]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => ?_)
      have h1 : Integrable ((Iio s).indicator fun u => (v - s) ^ (κ - 1) *
          ((s - u) ^ (lam - 1) * f u)) I := by
        rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
          Measure.restrict_restrict measurableSet_Iio]
        refine Integrable.const_mul ?_ _
        have h2 : IntegrableOn (fun u => (s - u) ^ (lam - 1) * f u) (Ioo 0 s) :=
          (integrable_sub_rpow hl s).mul_bdd (c := M) hf.aestronglyMeasurable (.of_forall hM)
        refine h2.mono_set fun u hu => ⟨hu.2.1, hu.1⟩
      exact h1
    · have hG : Integrable (fun s => (v - s) ^ (κ - 1) * (M * (v ^ lam / lam))) I :=
        (integrable_sub_rpow hκ v).mul_const _
      refine hG.mono' hk.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => ?_))
      have e : ∀ u, ‖k (s, u)‖ = (Iio s).indicator (fun u => (v - s) ^ (κ - 1) *
          ((s - u) ^ (lam - 1) * |f u|)) u := by
        intro u
        by_cases hu : u < s
        · have : (s, u) ∈ {q : ℝ × ℝ | q.2 < q.1} := hu
          have h3 : 0 ≤ v - s := by linarith [hs.2]
          have h4 : 0 ≤ s - u := by linarith
          simp only [k, indicator_of_mem this, indicator_of_mem (show u ∈ Iio s from hu)]
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        · have : (s, u) ∉ {q : ℝ × ℝ | q.2 < q.1} := hu
          simp only [k, indicator_of_notMem this, indicator_of_notMem (show u ∉ Iio s from hu),
            norm_zero]
      simp only [e]
      rw [hks s hs, integral_const_mul, Real.norm_eq_abs]
      have h3 : 0 < v - s := by linarith [hs.2]
      have h5 : ∫ u in Ioo 0 s, (s - u) ^ (lam - 1) * |f u| ≤ M * (v ^ lam / lam) := by
        calc _ ≤ ∫ u in Ioo 0 s, (s - u) ^ (lam - 1) * M := by
              refine setIntegral_mono_on ?_ ((integrable_sub_rpow hl s).mul_const _)
                measurableSet_Ioo fun u hu => ?_
              · exact (integrable_sub_rpow hl s).mul_bdd (c := M) hf.abs.aestronglyMeasurable
                  (.of_forall fun t => by simpa using hM t)
              · have : 0 ≤ s - u := by linarith [hu.2]
                gcongr; exact hM u
          _ = M * (s ^ lam / lam) := by
              rw [integral_mul_const, integral_sub_rpow hl hs.1.le]; ring
          _ ≤ _ := by
              have := hs.1.le; have := hs.2.le
              gcongr
      have h6 : 0 ≤ ∫ u in Ioo 0 s, (s - u) ^ (lam - 1) * |f u| :=
        setIntegral_nonneg measurableSet_Ioo fun u hu => by
          have : 0 ≤ s - u := by linarith [hu.2]
          positivity
      rw [abs_of_nonneg (by positivity)]
      gcongr
  have e1 : RL κ (RL lam f) v = 1 / Real.Gamma κ * (1 / Real.Gamma lam) *
      ∫ s, ∫ u, k (s, u) ∂I ∂I := by
    unfold RL
    rw [mul_assoc, ← integral_const_mul (1 / Real.Gamma lam)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioo (a := (0 : ℝ)) (b := v)) fun s hs => ?_
    have : ∀ u, k (s, u) = (Iio s).indicator (fun u => (v - s) ^ (κ - 1) *
        ((s - u) ^ (lam - 1) * f u)) u := fun u => rfl
    simp only [this]
    rw [hks s hs, integral_const_mul]; ring
  have e2 : ∫ u, ∫ s, k (s, u) ∂I ∂I = ∫ u in Ioo 0 v,
      (Real.Gamma κ * Real.Gamma lam / Real.Gamma (κ + lam)) * ((v - u) ^ (κ + lam - 1) * f u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have : ∀ s, k (s, u) = (Ioi u).indicator (fun s => (v - s) ^ (κ - 1) *
        ((s - u) ^ (lam - 1) * f u)) s := fun s => rfl
    simp only [this]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hset : Ioi u ∩ Ioo 0 v = Ioo u v := by
      ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu.1.trans h.1, h.2⟩⟩
    rw [hset]
    simp only [← mul_assoc]
    rw [integral_mul_const, beta_int hκ hl hu.2]; ring
  rw [e1, integral_integral_swap (f := fun s u => k (s, u)) hint, e2, integral_const_mul, RL]
  field_simp

/-- The semigroup law, for `f` continuous on `[0,1]`. -/
lemma RL_RL' {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : RL κ (RL lam f) v = RL (κ + lam) f v := by
  let q : ℝ → ℝ := fun t => f (projIcc 0 1 zero_le_one t)
  have hq : Continuous q := hf.comp_continuous (by fun_prop) fun t => (projIcc 0 1 _ t).2
  have hfq : EqOn f q (Icc 0 1) := fun t ht => by
    simp only [q]; rw [projIcc_of_mem zero_le_one ht]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hs : ∀ w ≤ (1 : ℝ), EqOn f q (Ioo 0 w) := fun w hw t ht =>
    hfq ⟨ht.1.le, ht.2.le.trans hw⟩
  rw [RL_congr (hs v hv.2), ← RL_RL hκ hl hq (M := M) (fun t => hM _ (projIcc 0 1 _ t).2)]
  exact RL_congr fun s hs' => RL_congr (hs s (hs'.2.le.trans hv.2))

end AIM397.S56
