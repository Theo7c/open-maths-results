import NonrealZero.Defs

/-!
# General facts shared by the packages

* The symbol `∫_0^∞ κ(r) (1+r)^{-s} dr` of a density `κ ≥ 0`: measurability, absolute convergence and
  complex differentiability.
* The substitutions `r = e^y - 1` on `(0,∞)` and `t = e^{-z}` on `(0,1)`.
-/

open MeasureTheory Set Filter Topology

namespace AIM397.NonrealZero

/-! ## The symbol of a density -/

lemma one_add_cpow (r : ℝ) (s : ℂ) :
    (1 + (r : ℂ)) ^ s = (((1 + r : ℝ)) : ℂ) ^ s := by push_cast; rfl

section Density

variable {κ : ℝ → ℝ}

lemma density_norm (h0 : ∀ r, 0 < r → 0 ≤ κ r) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    ‖(κ r : ℂ) * (1 + (r : ℂ)) ^ (-s)‖ = κ r * (1 + r) ^ (-s.re) := by
  rw [one_add_cpow r, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.norm_real, Real.norm_of_nonneg (h0 r hr), Complex.neg_re]

lemma density_meas (hc : ContinuousOn κ (Ioi 0)) (s : ℂ) :
    AEStronglyMeasurable (fun r : ℝ => (κ r : ℂ) * (1 + (r : ℂ)) ^ (-s))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine (Complex.continuous_ofReal.comp_continuousOn hc).mul fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  refine ContinuousAt.continuousWithinAt (ContinuousAt.cpow (by fun_prop) (by fun_prop) (Or.inl ?_))
  simp; linarith

lemma density_integrable (hc : ContinuousOn κ (Ioi 0)) (h0 : ∀ r, 0 < r → 0 ≤ κ r) {s : ℂ}
    (hi : IntegrableOn (fun r => κ r * (1 + r) ^ (-s.re)) (Ioi 0)) :
    IntegrableOn (fun r : ℝ => (κ r : ℂ) * (1 + (r : ℂ)) ^ (-s)) (Ioi 0) :=
  Integrable.mono' hi (density_meas hc s)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hr => (density_norm h0 hr s).le)

/-- The symbol is differentiable to the right of any `t` for which `κ(r)(1+r)^{-t}` is integrable. -/
lemma density_differentiableAt (hc : ContinuousOn κ (Ioi 0)) (h0 : ∀ r, 0 < r → 0 ≤ κ r) {t : ℝ}
    (hi : IntegrableOn (fun r => κ r * (1 + r) ^ (-t)) (Ioi 0)) {s : ℂ} (hs : t < s.re) :
    DifferentiableAt ℂ (fun w : ℂ => ∫ r in Ioi (0 : ℝ), (κ r : ℂ) * (1 + (r : ℂ)) ^ (-w)) s := by
  obtain ⟨t', h3, h2⟩ := exists_between hs
  have hint : IntegrableOn (fun r => κ r * (1 + r) ^ (-s.re)) (Ioi 0) := by
    refine Integrable.mono' hi ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_)
    · exact (density_meas hc s).norm.congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => density_norm h0 hr s)
    · have hr : (0 : ℝ) < r := hr
      have hk := h0 r hr
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      linarith
  have hU : {w : ℂ | t' < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2
  have hlog : ContinuousOn (fun r : ℝ => (-(Real.log (1 + r)) : ℂ)) (Ioi 0) := by
    intro r hr
    have hr : (0 : ℝ) < r := hr
    refine (ContinuousAt.neg (Complex.continuous_ofReal.continuousAt.comp ?_)).continuousWithinAt
    exact ContinuousAt.log (by fun_prop) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (w : ℂ) (r : ℝ) =>
      (-(Real.log (1 + r)) : ℂ) * ((κ r : ℂ) * (1 + (r : ℂ)) ^ (-w)))
    (bound := fun r => 1 / (t' - t) * (κ r * (1 + r) ^ (-t)))
    hU (Eventually.of_forall (density_meas hc)) (density_integrable hc h0 hint)
    ((hlog.aestronglyMeasurable measurableSet_Ioi).mul (density_meas hc s))
    ?_ (hi.const_mul _) ?_).2.differentiableAt
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr w hw => ?_
    have hr : (0 : ℝ) < r := hr
    have hw : t' < w.re := hw
    have hl0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
    have hl : Real.log (1 + r) ≤ (1 + r) ^ (t' - t) / (t' - t) :=
      Real.log_le_rpow_div (by linarith) (by linarith)
    have hk := h0 r hr
    have hp : 0 < 1 + r := by linarith
    have ht : 0 < t' - t := by linarith
    rw [norm_mul, density_norm h0 hr, norm_neg, Complex.norm_real, Real.norm_of_nonneg hl0]
    have e : (1 + r) ^ (-t) = (1 + r) ^ (t' - t) * (1 + r) ^ (-t') := by
      rw [← Real.rpow_add hp]; ring_nf
    rw [e]
    calc _ ≤ (1 + r) ^ (t' - t) / (t' - t) * (κ r * (1 + r) ^ (-t')) := by
          refine mul_le_mul hl (mul_le_mul_of_nonneg_left ?_ hk) (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := by ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr w _ => ?_
    have hr : (0 : ℝ) < r := hr
    have h1 : (1 + (r : ℂ)) ≠ 0 := by
      have : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      simpa using this
    have hl : Complex.log (1 + (r : ℂ)) = (Real.log (1 + r) : ℂ) := by
      rw [Complex.ofReal_log (by linarith)]; push_cast; rfl
    have h := (((hasDerivAt_id w).neg).const_cpow (c := 1 + (r : ℂ)) (Or.inl h1)).const_mul (κ r : ℂ)
    refine h.congr_deriv ?_
    rw [hl]; simp; ring

end Density

lemma int_eq_zero {n : ℤ} (h1 : (-1 : ℝ) < n) (h2 : (n : ℝ) < 1) : n = 0 := by
  have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

/-! ## Substitutions -/

lemma image_exp : (fun u : ℝ => Real.exp u - 1) '' Ioi 0 = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    have : 1 < Real.exp u := Real.one_lt_exp_iff.2 hu
    simpa using this
  · intro hr
    have hr : (0 : ℝ) < r := hr
    refine ⟨Real.log (1 + r), Real.log_pos (by linarith), ?_⟩
    simp only [Real.exp_log (by linarith : 0 < 1 + r)]; ring

/-- Substitution `r = e^y - 1` on `(0,∞)`. -/
lemma subst_exp (g : ℝ → ℂ) :
    (IntegrableOn g (Ioi 0) ↔ IntegrableOn (fun y => Real.exp y • g (Real.exp y - 1)) (Ioi 0)) ∧
      ∫ r in Ioi (0 : ℝ), g r = ∫ y in Ioi (0 : ℝ), Real.exp y • g (Real.exp y - 1) := by
  have hd : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ => Real.exp u - 1) (Real.exp u) (Ioi 0) u :=
    fun u _ => ((Real.hasDerivAt_exp u).sub_const 1).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => Real.exp u - 1) (Ioi 0) := fun a _ c _ h =>
    Real.exp_injective (sub_left_inj.1 h)
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj g
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  rw [image_exp] at h1 h2
  simp only [abs_of_pos (Real.exp_pos _)] at h1 h2
  exact ⟨h1, h2⟩

lemma cpow_exp (P : ℂ) (y : ℝ) :
    (1 + ((Real.exp y - 1 : ℝ) : ℂ)) ^ (-P) = Complex.exp (-(P * y)) := by
  rw [show (1 + ((Real.exp y - 1 : ℝ) : ℂ)) = ((Real.exp y : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]
  congr 1; ring

lemma expneg_deriv (z : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
  simpa using (hasDerivAt_id z).neg.exp

lemma image_expneg : (fun z : ℝ => Real.exp (-z)) '' Ioi 0 = Ioo 0 1 := by
  ext t; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hz)⟩
  · intro ht
    refine ⟨-Real.log t, ?_, ?_⟩
    · exact mem_Ioi.2 (neg_pos.2 (Real.log_neg ht.1 ht.2))
    · simp only [neg_neg]; exact Real.exp_log ht.1

lemma expneg_inj (S : Set ℝ) : InjOn (fun z : ℝ => Real.exp (-z)) S := fun _ _ _ _ h =>
  neg_injective (Real.exp_injective h)

/-- Substitution `t = e^{-z}`. -/
lemma subst_expneg (g : ℝ → ℂ) :
    (IntegrableOn g (Ioo 0 1) ↔ IntegrableOn (fun z => Real.exp (-z) • g (Real.exp (-z))) (Ioi 0)) ∧
      ∫ t in Ioo (0 : ℝ) 1, g t = ∫ z in Ioi (0 : ℝ), Real.exp (-z) • g (Real.exp (-z)) := by
  have hd : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z))
    (Ioi 0) z := fun z _ => (expneg_deriv z).hasDerivWithinAt
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    (expneg_inj _) g
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd (expneg_inj _) g
  rw [image_expneg] at h1 h2
  simp only [abs_neg, abs_of_pos (Real.exp_pos _)] at h1 h2
  exact ⟨h1, h2⟩

end AIM397.NonrealZero
