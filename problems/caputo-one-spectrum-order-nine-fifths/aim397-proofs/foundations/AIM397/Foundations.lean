import AIM397.Definitions

/-!
# AIM 397: foundations (private)

NOT CERTIFIED as a solution of AIM 397.  This file proves the basic facts about equation (V): the
two guards, Theorems A, A′, Q and the sanity checks, for every order and every potential.
It imports the frozen definitions only, never `Challenge`.  Statements are copied from `Challenge`.
-/

open MeasureTheory Set Filter Topology

namespace AIM397.Foundations

/-! ## Guards -/

theorem gamma_pos (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) : 0 < Real.Gamma α :=
  Real.Gamma_pos_of_pos (by linarith)

/-- An essential bound for `q - lam`. -/
lemma exists_bound {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖(q t : ℂ) - lam‖ ≤ C := by
  obtain ⟨M, hM⟩ := hq.2
  refine ⟨|M| + ‖lam‖, by positivity, hM.mono fun t ht => ?_⟩
  calc ‖(q t : ℂ) - lam‖ ≤ ‖(q t : ℂ)‖ + ‖lam‖ := norm_sub_le _ _
    _ ≤ |M| + ‖lam‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [le_abs_self M]

lemma restrict_le {x : ℝ} (hx : x ≤ 1) :
    volume.restrict (Ioo (0 : ℝ) x) ≤ volume.restrict (Ioo (0 : ℝ) 1) :=
  Measure.restrict_mono (Ioo_subset_Ioo_right hx) le_rfl

lemma aesm_integrand {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    {u : ℝ → ℂ} (hu : ContinuousOn u (Icc (0 : ℝ) 1)) (x : ℝ) :
    AEStronglyMeasurable (volterraIntegrand α q lam u x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 : Continuous fun t : ℝ => (((x - t) ^ (α - 1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith))
  have h2 : AEStronglyMeasurable (fun t => (q t : ℂ) - lam) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Complex.measurable_ofReal.comp_aemeasurable hq.1).aestronglyMeasurable.sub
      aestronglyMeasurable_const
  have h3 : AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  exact (h1.aestronglyMeasurable.mul h2).mul h3

lemma kernel_bound {α : ℝ} (hα₁ : 1 < α) {x t : ℝ} (hx : x ≤ 1) (ht : t ∈ Ioo (0 : ℝ) x) :
    ‖(((x - t) ^ (α - 1) : ℝ) : ℂ)‖ ≤ 1 := by
  have h : 0 ≤ x - t := by linarith [ht.2]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h _)]
  exact Real.rpow_le_one h (by linarith [ht.1]) (by linarith)

lemma integrand_bound {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} {lam : ℂ} {C : ℝ}
    (hC : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖(q t : ℂ) - lam‖ ≤ C)
    (u : ℝ → ℂ) {x : ℝ} (hx : x ≤ 1) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)),
      ‖volterraIntegrand α q lam u x t‖ ≤ C * ‖u t‖ := by
  filter_upwards [ae_mono (restrict_le hx) hC, ae_restrict_mem measurableSet_Ioo] with t h1 h2
  unfold volterraIntegrand
  rw [norm_mul, norm_mul]
  have := mul_le_mul (kernel_bound hα₁ hx h2) h1 (norm_nonneg _) zero_le_one
  rw [one_mul] at this
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

theorem integrand_integrable (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ)
    (hq : IsPotential q) (lam : ℂ) (u : ℝ → ℂ) (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (volterraIntegrand α q lam u x) (Ioo (0 : ℝ) x) volume := by
  obtain ⟨C, hC0, hC⟩ := exists_bound hq lam
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine Integrable.of_bound ((aesm_integrand hα₁ hq lam hu x).mono_measure (restrict_le hx.2))
    (C * B) ?_
  filter_upwards [integrand_bound hα₁ hC u hx.2, ae_restrict_mem measurableSet_Ioo] with t h1 h2
  exact h1.trans (mul_le_mul_of_nonneg_left (hB t ⟨h2.1.le, h2.2.le.trans hx.2⟩) hC0)

/-! ## The Volterra operator on `C([0,1], ℂ)` -/

/-- The integrand with the kernel cut off at `t = x`, so that the domain does not depend on `x`. -/
noncomputable def cutIntegrand (α : ℝ) (q : ℝ → ℝ) (lam : ℂ) (u : ℝ → ℂ) (x t : ℝ) : ℂ :=
  (((max (x - t) 0) ^ (α - 1) : ℝ) : ℂ) * ((q t : ℂ) - lam) * u t

lemma integral_cut {α : ℝ} (hα₁ : 1 < α) (q : ℝ → ℝ) (lam : ℂ) (u : ℝ → ℂ) {x : ℝ}
    (hx : x ≤ 1) :
    ∫ t in Ioo (0 : ℝ) 1, cutIntegrand α q lam u x t =
      ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam u x t := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (Ioo_subset_Ioo_right hx)]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [cutIntegrand, volterraIntegrand]
    rw [max_eq_left (by linarith [ht.2])]
  · intro t ht
    have h : x ≤ t := by
      by_contra h
      exact ht.2 ⟨ht.1.1, not_le.mp h⟩
    simp only [cutIntegrand]
    rw [max_eq_right (by linarith), Real.zero_rpow (by linarith)]
    simp

lemma continuous_cut {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    {u : ℝ → ℂ} (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    Continuous fun x : Icc (0 : ℝ) 1 => ∫ t in Ioo (0 : ℝ) 1, cutIntegrand α q lam u x t := by
  obtain ⟨C, hC0, hC⟩ := exists_bound hq lam
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hk : Continuous fun p : ℝ × ℝ => (((max (p.1 - p.2) 0) ^ (α - 1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (((continuous_fst.sub continuous_snd).max continuous_const).rpow_const
        fun _ => Or.inr (by linarith))
  refine continuous_of_dominated (bound := fun _ => C * B) (fun x => ?_) (fun x => ?_)
    (integrable_const _) (Eventually.of_forall fun t => ?_)
  · have h2 : AEStronglyMeasurable (fun t => (q t : ℂ) - lam)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Complex.measurable_ofReal.comp_aemeasurable hq.1).aestronglyMeasurable.sub
        aestronglyMeasurable_const
    have h3 : AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have h1 : Continuous fun t : ℝ => (((max ((x : ℝ) - t) 0) ^ (α - 1) : ℝ) : ℂ) :=
      hk.comp (continuous_const.prodMk continuous_id)
    exact (h1.aestronglyMeasurable.mul h2).mul h3
  · filter_upwards [hC, ae_restrict_mem measurableSet_Ioo] with t h1 h2
    have hm : 0 ≤ max ((x : ℝ) - t) 0 := le_max_right _ _
    have hk1 : ‖(((max ((x : ℝ) - t) 0) ^ (α - 1) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hm _)]
      exact Real.rpow_le_one hm (max_le (by linarith [x.2.2, h2.1]) zero_le_one) (by linarith)
    simp only [cutIntegrand]
    rw [norm_mul, norm_mul]
    have h3 := mul_le_mul hk1 h1 (norm_nonneg _) zero_le_one
    rw [one_mul] at h3
    exact mul_le_mul h3 (hB t ⟨h2.1.le, h2.2.le⟩) (norm_nonneg _) hC0
  · have h1 : Continuous fun x : Icc (0 : ℝ) 1 =>
        (((max ((x : ℝ) - t) 0) ^ (α - 1) : ℝ) : ℂ) :=
      hk.comp (continuous_subtype_val.prodMk continuous_const)
    exact (h1.mul continuous_const).mul continuous_const

/-- Extension of a function on `[0,1]` by constants. -/
noncomputable def ext (U : C(Icc (0 : ℝ) 1, ℂ)) : ℝ → ℂ := IccExtend zero_le_one U

lemma ext_cont (U : C(Icc (0 : ℝ) 1, ℂ)) : ContinuousOn (ext U) (Icc (0 : ℝ) 1) :=
  (U.continuous.Icc_extend' (h := zero_le_one)).continuousOn

lemma ext_apply (U : C(Icc (0 : ℝ) 1, ℂ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ext U t = U ⟨t, ht⟩ := IccExtend_of_mem _ _ ht

/-- The right-hand side of (V) as a self-map of `C([0,1], ℂ)`. -/
noncomputable def volterraMap {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    (U : C(Icc (0 : ℝ) 1, ℂ)) : C(Icc (0 : ℝ) 1, ℂ) where
  toFun x := ((x : ℝ) : ℂ) + ((1 / Real.Gamma α : ℝ) : ℂ) *
    ∫ t in Ioo (0 : ℝ) 1, cutIntegrand α q lam (ext U) x t
  continuous_toFun := (Complex.continuous_ofReal.comp continuous_subtype_val).add
    (continuous_const.mul (continuous_cut hα₁ hq lam (ext_cont U)))

lemma volterraMap_apply {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    (U : C(Icc (0 : ℝ) 1, ℂ)) (x : Icc (0 : ℝ) 1) :
    volterraMap hα₁ hq lam U x = ((x : ℝ) : ℂ) + ((1 / Real.Gamma α : ℝ) : ℂ) *
      ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam (ext U) x t := by
  rw [← integral_cut hα₁ q lam (ext U) x.2.2]
  rfl

lemma integral_congr_u {α : ℝ} {q : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ}
    (h : EqOn u v (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ≤ 1) :
    ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam u x t =
      ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam v x t := by
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [volterraIntegrand]
  rw [h ⟨ht.1.le, ht.2.le.trans hx⟩]

/-- Fixed points are solutions. -/
lemma isSolution_ext {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    {U : C(Icc (0 : ℝ) 1, ℂ)} (hU : volterraMap hα₁ hq lam U = U) :
    IsSolution α q lam (ext U) := by
  refine ⟨ext_cont U, fun x hx => ?_⟩
  have h := volterraMap_apply hα₁ hq lam U ⟨x, hx⟩
  rw [hU] at h
  rw [ext_apply U hx, h]

/-- Solutions restrict to fixed points. -/
lemma fixed_of_isSolution {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    {u : ℝ → ℂ} (hu : IsSolution α q lam u) :
    volterraMap hα₁ hq lam ⟨(Icc (0 : ℝ) 1).domRestrict u, hu.1.domRestrict⟩ =
      ⟨(Icc (0 : ℝ) 1).domRestrict u, hu.1.domRestrict⟩ := by
  ext x
  rw [volterraMap_apply]
  have he : EqOn (ext ⟨(Icc (0 : ℝ) 1).domRestrict u, hu.1.domRestrict⟩) u (Icc (0 : ℝ) 1) :=
    fun t ht => by rw [ext_apply _ ht]; rfl
  rw [integral_congr_u he x.2.2]
  exact (hu.2 x x.2).symm

/-- One step of the factorial estimate. -/
lemma step_bound {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖(q t : ℂ) - lam‖ ≤ C)
    (U V : C(Icc (0 : ℝ) 1, ℂ)) (D : ℝ) (n : ℕ)
    (h : ∀ x : Icc (0 : ℝ) 1,
      ‖U x - V x‖ ≤ D * (1 / Real.Gamma α * C * x) ^ n / n.factorial) (x : Icc (0 : ℝ) 1) :
    ‖volterraMap hα₁ hq lam U x - volterraMap hα₁ hq lam V x‖ ≤
      D * (1 / Real.Gamma α * C * x) ^ (n + 1) / (n + 1).factorial := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  set c := 1 / Real.Gamma α with hc
  have hc0 : 0 ≤ c := by positivity
  have hint : ∀ W : C(Icc (0 : ℝ) 1, ℂ),
      IntegrableOn (volterraIntegrand α q lam (ext W) x) (Ioo (0 : ℝ) x) volume := fun W => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (ext_cont W)
    refine Integrable.of_bound
      ((aesm_integrand hα₁ hq lam (ext_cont W) x).mono_measure (restrict_le x.2.2)) (C * B) ?_
    filter_upwards [integrand_bound hα₁ hC (ext W) x.2.2, ae_restrict_mem measurableSet_Ioo]
      with t h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left (hB t ⟨h2.1.le, h2.2.le.trans x.2.2⟩) hC0)
  have hle : ‖∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam (fun s => ext U s - ext V s) x t‖ ≤
      ∫ t in Ioo (0 : ℝ) x, C * (D * (c * C * t) ^ n / n.factorial) := by
    refine norm_integral_le_of_norm_le ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ => C * (D * (c * C * t) ^ n / n.factorial))
        |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · filter_upwards [integrand_bound hα₁ hC (fun s => ext U s - ext V s) x.2.2,
        ae_restrict_mem measurableSet_Ioo] with t h1 h2
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h2.1.le, h2.2.le.trans x.2.2⟩
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rw [ext_apply U ht, ext_apply V ht]
      exact h ⟨t, ht⟩
  have hval : ∫ t in Ioo (0 : ℝ) x, C * (D * (c * C * t) ^ n / n.factorial) =
      C * D * (c * C) ^ n / n.factorial * ((x : ℝ) ^ (n + 1) / (n + 1)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le x.2.1]
    have : ∀ t : ℝ, C * (D * (c * C * t) ^ n / n.factorial) =
        C * D * (c * C) ^ n / n.factorial * t ^ n := fun t => by rw [mul_pow]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  have hsub : volterraMap hα₁ hq lam U x - volterraMap hα₁ hq lam V x =
      (c : ℂ) * ∫ t in Ioo (0 : ℝ) x,
        volterraIntegrand α q lam (fun s => ext U s - ext V s) x t := by
    rw [volterraMap_apply, volterraMap_apply]
    have : ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam (fun s => ext U s - ext V s) x t =
        (∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam (ext U) x t) -
          ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam (ext V) x t := by
      rw [← integral_sub (hint U) (hint V)]
      congr 1
      ext t
      simp only [volterraIntegrand]
      ring
    rw [this]
    ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
  refine (mul_le_mul_of_nonneg_left (hle.trans_eq hval) hc0).trans_eq ?_
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma iterate_bound {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖(q t : ℂ) - lam‖ ≤ C)
    (U V : C(Icc (0 : ℝ) 1, ℂ)) (n : ℕ) : ∀ x : Icc (0 : ℝ) 1,
    ‖(volterraMap hα₁ hq lam)^[n] U x - (volterraMap hα₁ hq lam)^[n] V x‖ ≤
      dist U V * (1 / Real.Gamma α * C * x) ^ n / n.factorial := by
  induction n with
  | zero =>
    intro x
    simpa [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := U) (g := V) x
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_bound hα₁ hq lam hC0 hC _ _ _ n ih x

lemma exists_contracting {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ) :
    ∃ (n : ℕ) (K : NNReal), ContractingWith K (volterraMap hα₁ hq lam)^[n] := by
  obtain ⟨C, hC0, hC⟩ := exists_bound hq lam
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hA : 0 ≤ 1 / Real.Gamma α * C := by positivity
  have hit := iterate_bound hα₁ hq lam hC0 hC
  generalize 1 / Real.Gamma α * C = A at hA hit
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop A).eventually (gt_mem_nhds zero_lt_one)).exists
  have hK0 : 0 ≤ A ^ n / n.factorial := by positivity
  refine ⟨n, ⟨A ^ n / n.factorial, hK0⟩, ?_, ?_⟩
  · exact_mod_cast hn
  · refine LipschitzWith.of_dist_le_mul fun U V => ?_
    change _ ≤ A ^ n / n.factorial * dist U V
    refine (ContinuousMap.dist_le (mul_nonneg hK0 dist_nonneg)).2 fun x => ?_
    rw [dist_eq_norm]
    refine (hit U V n x).trans ?_
    have h1 : (A * x) ^ n ≤ A ^ n :=
      pow_le_pow_left₀ (mul_nonneg hA x.2.1) (mul_le_of_le_one_right hA x.2.2) n
    rw [div_mul_eq_mul_div, mul_comm (A ^ n) (dist U V)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 dist_nonneg)
      (Nat.cast_nonneg _)

/-! ## Theorems A, A′, Q -/

theorem theorem_A (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (lam : ℂ) :
    (∃ u : ℝ → ℂ, IsSolution α q lam u) ∧
      ∀ u v : ℝ → ℂ, IsSolution α q lam u → IsSolution α q lam v →
        EqOn u v (Icc (0 : ℝ) 1) := by
  obtain ⟨n, K, hK⟩ := exists_contracting hα₁ hq lam
  refine ⟨⟨_, isSolution_ext hα₁ hq lam (ContractingWith.isFixedPt_fixedPoint_iterate hK)⟩, ?_⟩
  intro u v hu hv x hx
  have hu' : Function.IsFixedPt (volterraMap hα₁ hq lam) _ := fixed_of_isSolution hα₁ hq lam hu
  have hv' : Function.IsFixedPt (volterraMap hα₁ hq lam) _ := fixed_of_isSolution hα₁ hq lam hv
  have h := hK.fixedPoint_unique' (hu'.iterate n) (hv'.iterate n)
  exact DFunLike.congr_fun h ⟨x, hx⟩

theorem theorem_A' (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q) :
    ∃! D : ℂ → ℂ, IsCharFun α q D := by
  choose u hu using fun lam => (theorem_A α hα₁ hα₂ q hq lam).1
  refine ⟨fun lam => u lam 1, fun lam => ⟨u lam, hu lam, rfl⟩, fun D hD => ?_⟩
  funext lam
  obtain ⟨v, hv, hv1⟩ := hD lam
  rw [← hv1]
  exact (theorem_A α hα₁ hα₂ q hq lam).2 v (u lam) hv (hu lam) ⟨zero_le_one, le_rfl⟩

theorem theorem_Q (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q q' : ℝ → ℝ) (hq : IsPotential q)
    (hq' : IsPotential q') (h : PotentialEq q q') :
    (∀ (lam : ℂ) (u : ℝ → ℂ), IsSolution α q lam u ↔ IsSolution α q' lam u) ∧
      ∀ D : ℂ → ℂ, IsCharFun α q D ↔ IsCharFun α q' D := by
  have key : ∀ (lam : ℂ) (u : ℝ → ℂ), IsSolution α q lam u ↔ IsSolution α q' lam u := by
    intro lam u
    refine and_congr_right fun _ => forall₂_congr fun x hx => ?_
    have : ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam u x t =
        ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q' lam u x t := by
      have h' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)), q t = q' t :=
        ae_mono (restrict_le hx.2) h
      refine integral_congr_ae (h'.mono fun t ht => ?_)
      simp only [volterraIntegrand]
      rw [ht]
    rw [this]
  exact ⟨key, fun D => forall_congr' fun lam => exists_congr fun u =>
    and_congr_left fun _ => key lam u⟩

/-! ## The zero potential: the explicit series -/

lemma isPotential_const (c : ℝ) : IsPotential fun _ => c :=
  ⟨aemeasurable_const, |c|, Eventually.of_forall fun _ => le_rfl⟩

/-- A function continuous on `[0,1]` is a potential. -/
lemma isPotential_of_continuousOn {p : ℝ → ℝ} (hp : ContinuousOn p (Icc (0 : ℝ) 1)) :
    IsPotential p := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  exact ⟨(hp.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo, M,
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hM t (Ioo_subset_Icc_self ht)⟩

/-- Real beta integral on `(0, x)`. -/
lemma beta_integral_of_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ∫ t in Ioo (0 : ℝ) x, (x - t) ^ (a - 1) * t ^ (b - 1) =
      x ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hG : (Real.Gamma (a + b) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1 := Complex.betaIntegral_scaled (b : ℂ) (a : ℂ) hx
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (b : ℂ)) (t := (a : ℂ))
    (by simpa using hb) (by simpa using ha)
  have h3 : Complex.betaIntegral b a =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      add_comm b a] at h2
    push_cast
    rw [eq_div_iff hG, mul_comm (Real.Gamma a : ℂ), h2]
    ring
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

/-- For `a > 1` the formula also holds at `x = 0`. -/
lemma beta_integral {a b x : ℝ} (ha : 1 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    ∫ t in Ioo (0 : ℝ) x, (x - t) ^ (a - 1) * t ^ (b - 1) =
      x ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.zero_rpow (by linarith : a + b - 1 ≠ 0)]
  · exact beta_integral_of_pos (by linarith) hb hx

/-- Coefficients of the series. -/
noncomputable def coef (α : ℝ) (lam : ℂ) (k : ℕ) : ℂ :=
  (-lam) ^ k / ((Real.Gamma (α * k + 2) : ℝ) : ℂ)

lemma gamma_term_pos {α : ℝ} (hα₁ : 1 < α) (k : ℕ) : 0 < Real.Gamma (α * k + 2) :=
  Real.Gamma_pos_of_pos (by positivity)

lemma factorial_le_gamma {α : ℝ} (hα₁ : 1 < α) (k : ℕ) :
    (k.factorial : ℝ) ≤ Real.Gamma (α * k + 2) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : ((k + 1).factorial : ℝ) ≤ Real.Gamma (α * k + 2) := by
    rw [← Real.Gamma_nat_eq_factorial]
    refine Real.Gamma_strictMonoOn_Ici.monotoneOn ?_ ?_ ?_
    · simp only [mem_Ici]; push_cast; linarith
    · simp only [mem_Ici]; nlinarith
    · push_cast; nlinarith
  exact le_trans (by exact_mod_cast Nat.factorial_le k.le_succ) h1

lemma summable_coef {α : ℝ} (hα₁ : 1 < α) (lam : ℂ) : Summable fun k => ‖coef α lam k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (Real.summable_pow_div_factorial ‖lam‖)
  rw [coef, norm_div, norm_pow, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (gamma_term_pos hα₁ k).le]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_le_gamma hα₁ k)

/-- Terms of the series solution. -/
noncomputable def term (α : ℝ) (lam : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  coef α lam k * ((x ^ (α * k + 1) : ℝ) : ℂ)

lemma term_bound {α : ℝ} (hα₁ : 1 < α) (lam : ℂ) (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖term α lam k x‖ ≤ ‖coef α lam k‖ := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one hx.1 hx.2 (by positivity))

lemma term_cont {α : ℝ} (hα₁ : 1 < α) (lam : ℂ) (k : ℕ) : Continuous (term α lam k) :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_id.rpow_const fun _ => Or.inr (by positivity)))

lemma term_step {α : ℝ} (hα₁ : 1 < α) (lam : ℂ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((1 / Real.Gamma α : ℝ) : ℂ) *
      ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α (fun _ => 0) lam (term α lam k) x t =
        term α lam (k + 1) x := by
  have hb := beta_integral (a := α) (b := α * k + 2) hα₁ (by positivity) hx
  have h1 : ∀ t : ℝ, volterraIntegrand α (fun _ => 0) lam (term α lam k) x t =
      (-lam * coef α lam k) * (((x - t) ^ (α - 1) * t ^ (α * k + 2 - 1) : ℝ) : ℂ) := fun t => by
    rw [show α * k + 2 - 1 = α * k + 1 by ring]
    simp only [volterraIntegrand, term]
    push_cast
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_complex_ofReal, hb]
  have e1 : α + (α * k + 2) - 1 = α * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : α + (α * k + 2) = α * ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [e1, e2, term, coef, coef]
  have g1 : (Real.Gamma α : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g2 : (Real.Gamma (α * k + 2) : ℂ) ≠ 0 := by exact_mod_cast (gamma_term_pos hα₁ k).ne'
  have g3 : (Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 2) : ℂ) ≠ 0 := by
    exact_mod_cast (gamma_term_pos hα₁ (k + 1)).ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  field_simp
  ring

lemma series_isSolution {α : ℝ} (hα₁ : 1 < α) (lam : ℂ) :
    IsSolution α (fun _ => 0) lam (fun x => ∑' k, term α lam k x) := by
  have hs := summable_coef hα₁ lam
  refine ⟨continuousOn_tsum (fun k => (term_cont hα₁ lam k).continuousOn) hs
    fun k x hx => term_bound hα₁ lam k hx, fun x hx => ?_⟩
  have hsum : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun k => term α lam k t) (∑' k, term α lam k t) :=
    fun t ht => (Summable.of_norm_bounded hs fun k => term_bound hα₁ lam k ht).hasSum
  have hI : HasSum
      (fun k => ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α (fun _ => 0) lam (term α lam k) x t)
      (∫ t in Ioo (0 : ℝ) x,
        volterraIntegrand α (fun _ => 0) lam (fun x => ∑' k, term α lam k x) x t) := by
    refine hasSum_integral_of_dominated_convergence (fun k _ => ‖lam‖ * ‖coef α lam k‖)
      (fun k => ?_) (fun k => ?_) (Eventually.of_forall fun _ => hs.mul_left _)
      (integrable_const _) ?_
    · exact (aesm_integrand hα₁ (isPotential_const 0) lam
        (term_cont hα₁ lam k).continuousOn x).mono_measure (restrict_le hx.2)
    · filter_upwards [integrand_bound (q := fun _ => 0) (lam := lam) (C := ‖lam‖) hα₁
        (Eventually.of_forall fun t => by simp) (term α lam k) hx.2,
        ae_restrict_mem measurableSet_Ioo] with t h1 h2
      exact h1.trans (mul_le_mul_of_nonneg_left
        (term_bound hα₁ lam k ⟨h2.1.le, h2.2.le.trans hx.2⟩) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h2
      exact (hsum t ⟨h2.1.le, h2.2.le.trans hx.2⟩).mul_left _
  have hI' := hI.mul_left ((1 / Real.Gamma α : ℝ) : ℂ)
  simp_rw [term_step hα₁ lam _ hx.1] at hI'
  have h0 : term α lam 0 x = x := by simp [term, coef]
  have h := (hasSum_nat_add_iff' (f := fun k => term α lam k x) 1).2 (hsum x hx)
  rw [Finset.sum_range_one, h0] at h
  rw [← h.unique hI']
  ring

/-! ## Sanity checks -/

theorem sanity_series (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (D : ℂ → ℂ)
    (hD : IsCharFun α (fun _ => 0) D) :
    (∀ lam : ℂ,
      Summable (fun k : ℕ => ‖(-lam) ^ k / ((Real.Gamma (α * k + 2) : ℝ) : ℂ)‖) ∧
        HasSum (fun k : ℕ => (-lam) ^ k / ((Real.Gamma (α * k + 2) : ℝ) : ℂ)) (D lam)) ∧
      D 0 = 1 := by
  have key : ∀ lam : ℂ, HasSum (coef α lam) (D lam) := by
    intro lam
    obtain ⟨u, hu, hu1⟩ := hD lam
    have h := (theorem_A α hα₁ hα₂ _ (isPotential_const 0) lam).2 _ _ hu
      (series_isSolution hα₁ lam) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    rw [← hu1, h]
    simp only [term, Real.one_rpow, Complex.ofReal_one, mul_one]
    exact (summable_coef hα₁ lam).of_norm.hasSum
  refine ⟨fun lam => ⟨summable_coef hα₁ lam, key lam⟩, (key 0).unique ?_⟩
  have h := hasSum_single (f := coef α 0) 0 fun k hk => by simp [coef, hk]
  simpa [coef] using h

theorem sanity_shift (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (c : ℝ) (D D₀ : ℂ → ℂ)
    (hD : IsCharFun α (fun _ => c) D) (hD₀ : IsCharFun α (fun _ => 0) D₀) (lam : ℂ) :
    D lam = D₀ (lam - (c : ℂ)) := by
  obtain ⟨u, hu, hu1⟩ := hD lam
  obtain ⟨v, hv, hv1⟩ := hD₀ (lam - c)
  have he : volterraIntegrand α (fun _ => c) lam u =
      volterraIntegrand α (fun _ => 0) (lam - c) u := by
    funext x t
    simp only [volterraIntegrand, Complex.ofReal_zero]
    ring
  have hu' : IsSolution α (fun _ => 0) (lam - c) u := ⟨hu.1, by rw [← he]; exact hu.2⟩
  rw [← hu1, ← hv1]
  exact (theorem_A α hα₁ hα₂ _ (isPotential_const 0) _).2 u v hu' hv ⟨zero_le_one, le_rfl⟩

theorem sanity_strictMono (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (D₀ : ℂ → ℂ)
    (hD₀ : IsCharFun α (fun _ => 0) D₀) :
    (∀ s : ℝ, 0 ≤ s → (D₀ (-(s : ℂ))).im = 0) ∧
      StrictMonoOn (fun s : ℝ => (D₀ (-(s : ℂ))).re) (Ici 0) := by
  have key : ∀ s : ℝ, HasSum
      (fun k : ℕ => ((s ^ k / Real.Gamma (α * k + 2) : ℝ) : ℂ)) (D₀ (-(s : ℂ))) := fun s => by
    simpa using ((sanity_series α hα₁ hα₂ D₀ hD₀).1 (-(s : ℂ))).2
  refine ⟨fun s _ => ?_, fun s hs t ht hst => ?_⟩
  · have h := Complex.hasSum_im (key s)
    simp only [Complex.ofReal_im] at h
    exact h.unique hasSum_zero
  · have h1 := Complex.hasSum_re (key s)
    have h2 := Complex.hasSum_re (key t)
    simp only [Complex.ofReal_re] at h1 h2
    refine hasSum_lt (i := 1) (fun k => ?_) ?_ h1 h2
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst.le k) (gamma_term_pos hα₁ k).le
    · exact div_lt_div_of_pos_right (by simpa using hst) (gamma_term_pos hα₁ 1)

theorem sanity_constants (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (c₁ c₂ : ℝ) (hc : c₁ ≠ c₂)
    (D₁ D₂ : ℂ → ℂ) (hD₁ : IsCharFun α (fun _ => c₁) D₁) (hD₂ : IsCharFun α (fun _ => c₂) D₂) :
    D₁ ≠ D₂ := by
  obtain ⟨D₀, hD₀, -⟩ := theorem_A' α hα₁ hα₂ _ (isPotential_const 0)
  have hm := (sanity_strictMono α hα₁ hα₂ D₀ hD₀).2
  have main : ∀ a b : ℝ, a < b → D₀ ((a : ℂ) - a) ≠ D₀ ((a : ℂ) - b) := by
    intro a b hab h
    have h1 := hm (mem_Ici.2 le_rfl) (mem_Ici.2 (sub_nonneg.2 hab.le)) (sub_pos.2 hab)
    simp only [Complex.ofReal_zero, neg_zero, Complex.ofReal_sub, neg_sub] at h1
    rw [sub_self] at h
    rw [h] at h1
    exact lt_irrefl _ h1
  rintro rfl
  have h : ∀ lam : ℂ, D₀ (lam - c₁) = D₀ (lam - c₂) := fun lam =>
    (sanity_shift α hα₁ hα₂ c₁ D₁ D₀ hD₁ hD₀ lam).symm.trans
      (sanity_shift α hα₁ hα₂ c₂ D₁ D₀ hD₂ hD₀ lam)
  rcases lt_or_gt_of_ne hc with hlt | hlt
  · exact main c₁ c₂ hlt (h c₁)
  · exact main c₂ c₁ hlt (h c₂).symm

end AIM397.Foundations
