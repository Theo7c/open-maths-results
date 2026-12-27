import AIM397.Definitions
import AIM397.Foundations

/-!
# AIM 397: properties of the characteristic function (private)

NOT CERTIFIED as a solution of AIM 397.  Theorems B, C, D, the consequence of B and C on orders,
and the two equivalent forms of the target.  Nothing here bears on Theorems M or N.
Imports the frozen definitions and `Foundations`, never `Challenge`.  Statements are copied from
`Challenge`.
-/

open MeasureTheory Set Filter Topology

namespace AIM397.Isospectral

open AIM397.Foundations

local notation "𝓒" => C(Icc (0 : ℝ) 1, ℂ)

/-! ## Two facts on a general Banach space -/

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma isUnit_one_sub_of_pow (T : E →L[ℂ] E) (n : ℕ) (h : ‖T ^ n‖ < 1) : IsUnit (1 - T) := by
  have h := isUnit_one_sub_of_norm_lt_one h
  rw [← mul_neg_geom_sum] at h
  refine ((Commute.isUnit_mul_iff ?_).1 h).1
  rw [Commute, SemiconjBy, mul_neg_geom_sum, geom_sum_mul_neg]

lemma differentiable_resolvent (A B : E →L[ℂ] E) (h : ∀ lam : ℂ, IsUnit (1 - (A - lam • B)))
    (L : E →L[ℂ] ℂ) (e : E) :
    Differentiable ℂ fun lam : ℂ => L (Ring.inverse (1 - (A - lam • B)) e) := by
  have hT : Differentiable ℂ fun lam : ℂ => 1 - (A - lam • B) := by fun_prop
  have hI : Differentiable ℂ fun lam : ℂ => Ring.inverse (1 - (A - lam • B)) := fun lam =>
    DifferentiableAt.comp (g := Ring.inverse) lam
      (differentiableAt_inverse (𝕜 := ℂ) (h lam)) (hT lam)
  exact L.differentiable.comp (hI.clm_apply (differentiable_const e))

end Banach

/-! ## The Volterra operator as a bounded linear map -/

lemma volterraMap_sub_zero {α : ℝ} (hα₁ : 1 < α) {q : ℝ → ℝ} (hq : IsPotential q) (lam : ℂ)
    (U : 𝓒) (x : Icc (0 : ℝ) 1) :
    (volterraMap hα₁ hq lam U - volterraMap hα₁ hq lam 0) x = ((1 / Real.Gamma α : ℝ) : ℂ) *
      ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam (ext U) x t := by
  have h0 : ∀ t, ext (0 : 𝓒) t = 0 := fun t => rfl
  rw [ContinuousMap.sub_apply, volterraMap_apply, volterraMap_apply]
  simp [volterraIntegrand, h0]

/-- The linear part of the right-hand side of (V). -/
noncomputable def linOp {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q)
    (lam : ℂ) : 𝓒 →L[ℂ] 𝓒 :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun U => volterraMap hα₁ hq lam U - volterraMap hα₁ hq lam 0
      map_add' := fun U V => by
        ext x
        rw [ContinuousMap.add_apply, volterraMap_sub_zero, volterraMap_sub_zero,
          volterraMap_sub_zero, ← mul_add,
          ← integral_add (integrand_integrable α hα₁ hα₂ q hq lam _ (ext_cont U) x x.2)
            (integrand_integrable α hα₁ hα₂ q hq lam _ (ext_cont V) x x.2)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        have : ext (U + V) t = ext U t + ext V t := rfl
        simp only [volterraIntegrand, this]
        ring
      map_smul' := fun a U => by
        ext x
        rw [RingHom.id_apply, ContinuousMap.smul_apply, volterraMap_sub_zero,
          volterraMap_sub_zero, smul_eq_mul, mul_left_comm a, ← integral_const_mul a]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        have : ext (a • U) t = a * ext U t := rfl
        simp only [volterraIntegrand, this]
        ring }
    (by
      obtain ⟨C, hC0, hC⟩ := exists_bound hq lam
      have hG : 0 < Real.Gamma α := gamma_pos α hα₁ hα₂
      refine ⟨1 / Real.Gamma α * C, fun U => ?_⟩
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      have h := step_bound hα₁ hq lam hC0 hC U 0 ‖U‖ 0
        (fun y => by simpa using U.norm_coe_le_norm y) x
      refine h.trans ?_
      have h1 : 1 / Real.Gamma α * C * (x : ℝ) ≤ 1 / Real.Gamma α * C :=
        mul_le_of_le_one_right (by positivity) x.2.2
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h1 (norm_nonneg U))

lemma linOp_eq {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q)
    (lam : ℂ) (U : 𝓒) :
    linOp hα₁ hα₂ hq lam U = volterraMap hα₁ hq lam U - volterraMap hα₁ hq lam 0 := rfl

lemma linOp_apply {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q)
    (lam : ℂ) (U : 𝓒) (x : Icc (0 : ℝ) 1) :
    linOp hα₁ hα₂ hq lam U x = ((1 / Real.Gamma α : ℝ) : ℂ) *
      ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam (ext U) x t :=
  volterraMap_sub_zero hα₁ hq lam U x

/-- The operator is affine in `lam`. -/
lemma linOp_affine {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q)
    (lam : ℂ) :
    linOp hα₁ hα₂ hq lam =
      linOp hα₁ hα₂ hq 0 - lam • linOp hα₁ hα₂ (isPotential_const 1) 0 := by
  ext U x
  rw [_root_.sub_apply, _root_.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, linOp_apply, linOp_apply, linOp_apply, smul_eq_mul,
    mul_left_comm lam, ← integral_const_mul lam, ← mul_sub,
    ← integral_sub (integrand_integrable α hα₁ hα₂ q hq 0 _ (ext_cont U) x x.2)
      ((integrand_integrable α hα₁ hα₂ _ (isPotential_const 1) 0 _ (ext_cont U) x x.2).const_mul
        lam)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [volterraIntegrand, Complex.ofReal_one]
  ring

lemma iterate_sub {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q)
    (lam : ℂ) (U : 𝓒) (n : ℕ) :
    (linOp hα₁ hα₂ hq lam ^ n) U =
      (volterraMap hα₁ hq lam)^[n] U - (volterraMap hα₁ hq lam)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sub, linOp_eq, linOp_eq,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    abel

lemma isUnit_one_sub_linOp {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ}
    (hq : IsPotential q) (lam : ℂ) : IsUnit (1 - linOp hα₁ hα₂ hq lam) := by
  obtain ⟨n, K, hK⟩ := exists_contracting hα₁ hq lam
  have hn : ‖linOp hα₁ hα₂ hq lam ^ n‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ K.2 fun U => ?_)
      (show (K : ℝ) < 1 by exact_mod_cast hK.1)
    rw [iterate_sub, ← dist_eq_norm]
    simpa using hK.2.dist_le_mul U 0
  exact isUnit_one_sub_of_pow _ n hn

/-- The free term of (V). -/
noncomputable def freeTerm : 𝓒 := ⟨fun x => ((x : ℝ) : ℂ), by fun_prop⟩

lemma volterraMap_eq {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q)
    (lam : ℂ) (U : 𝓒) :
    volterraMap hα₁ hq lam U = freeTerm + linOp hα₁ hα₂ hq lam U := by
  ext x
  rw [ContinuousMap.add_apply, linOp_apply, volterraMap_apply]
  rfl

/-! ## Theorem B -/

/-- The resolvent formula for the characteristic function. -/
lemma charFun_eq {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q)
    {D : ℂ → ℂ} (hD : IsCharFun α q D) (lam : ℂ) :
    D lam = (Ring.inverse (1 - linOp hα₁ hα₂ hq lam) freeTerm) ⟨1, zero_le_one, le_rfl⟩ := by
  obtain ⟨u, hu, hu1⟩ := hD lam
  have hf := fixed_of_isSolution hα₁ hq lam hu
  set U : 𝓒 := ⟨(Icc (0 : ℝ) 1).domRestrict u, hu.1.domRestrict⟩ with hU
  have h1 : (1 - linOp hα₁ hα₂ hq lam) U = freeTerm := by
    rw [volterraMap_eq hα₁ hα₂] at hf
    rw [_root_.sub_apply, one_apply_eq_self]
    exact sub_eq_of_eq_add hf.symm
  rw [← h1, ← mul_apply_eq_comp,
    Ring.inverse_mul_cancel _ (isUnit_one_sub_linOp hα₁ hα₂ hq lam), ← hu1]
  rfl

theorem theorem_B (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (D : ℂ → ℂ) (hD : IsCharFun α q D) : Differentiable ℂ D := by
  have h := differentiable_resolvent (linOp hα₁ hα₂ hq 0) (linOp hα₁ hα₂ (isPotential_const 1) 0)
    (fun lam => by rw [← linOp_affine]; exact isUnit_one_sub_linOp hα₁ hα₂ hq lam)
    (ContinuousMap.evalCLM ℂ (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)) freeTerm
  convert h using 2 with lam
  rw [charFun_eq hα₁ hα₂ hq hD lam, linOp_affine hα₁ hα₂ hq lam]
  rfl

/-! ## Theorem C -/

/-- Real functions on `[0,1]` lying above the identity. -/
def aboveId : Set 𝓒 := {U | ∀ x : Icc (0 : ℝ) 1, (U x).im = 0 ∧ (x : ℝ) ≤ (U x).re}

lemma isClosed_aboveId : IsClosed aboveId := by
  simp only [aboveId, ofPred_forall]
  refine isClosed_iInter fun x => ?_
  have hx : Continuous fun U : 𝓒 => U x := continuous_eval_const x
  exact (isClosed_eq (Complex.continuous_im.comp hx) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hx))

lemma mapsTo_aboveId {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {q : ℝ → ℝ} (hq : IsPotential q)
    {s : ℝ} (hqs : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), |q t| ≤ s) :
    MapsTo (volterraMap hα₁ hq (-(s : ℂ))) aboveId aboveId := by
  intro U hU x
  have hG : 0 < Real.Gamma α := gamma_pos α hα₁ hα₂
  set g : ℝ → ℝ := fun t => (x - t) ^ (α - 1) * (q t + s) * (ext U t).re with hg
  have hI : ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q (-(s : ℂ)) (ext U) x t =
      ((∫ t in Ioo (0 : ℝ) x, g t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans x.2.2⟩
    have hr : ext U t = ((ext U t).re : ℂ) := by
      apply Complex.ext
      · simp
      · rw [ext_apply U ht']; simpa using (hU ⟨t, ht'⟩).1
    simp only [volterraIntegrand, hg]
    rw [hr]
    push_cast
    simp
  have h0 : 0 ≤ ∫ t in Ioo (0 : ℝ) x, g t := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_mono (restrict_le x.2.2) hqs, ae_restrict_mem measurableSet_Ioo]
      with t h1 h2
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨h2.1.le, h2.2.le.trans x.2.2⟩
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [h2.2]) _)
      (by linarith [(abs_le.1 h1).1])) ?_
    rw [ext_apply U ht']
    exact ht'.1.trans (hU ⟨t, ht'⟩).2
  rw [volterraMap_apply, hI, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have : 0 ≤ 1 / Real.Gamma α * ∫ t in Ioo (0 : ℝ) x, g t := by positivity
  linarith

theorem theorem_C (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (D : ℂ → ℂ) (hD : IsCharFun α q D) (s : ℝ) (hs : 0 < s)
    (hqs : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), |q t| ≤ s) :
    (D (-(s : ℂ))).im = 0 ∧ 1 ≤ (D (-(s : ℂ))).re := by
  obtain ⟨u, hu, hu1⟩ := hD (-(s : ℂ))
  have hf : Function.IsFixedPt (volterraMap hα₁ hq (-(s : ℂ))) _ :=
    fixed_of_isSolution hα₁ hq _ hu
  obtain ⟨n, K, hK⟩ := exists_contracting hα₁ hq (-(s : ℂ))
  have hlim := hK.tendsto_iterate_fixedPoint freeTerm
  rw [← hK.fixedPoint_unique (hf.iterate n)] at hlim
  have h0 : freeTerm ∈ aboveId := fun x => ⟨Complex.ofReal_im _, (Complex.ofReal_re _).ge⟩
  have hmem := isClosed_aboveId.mem_of_tendsto hlim (Eventually.of_forall fun m =>
    ((mapsTo_aboveId hα₁ hα₂ hq hqs).iterate n).iterate m h0)
  have h1 := hmem ⟨1, zero_le_one, le_rfl⟩
  rw [← hu1]
  exact h1

theorem theorem_C_orders (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (D : ℂ → ℂ) (hD : IsCharFun α q D) (lam : ℂ) :
    ord D lam ≠ ⊤ ∧ (ord D lam = 0 ↔ D lam ≠ 0) ∧
      ∀ᶠ z in nhdsWithin lam {lam}ᶜ, D z ≠ 0 := by
  have han : ∀ z, AnalyticAt ℂ D z := fun z => (theorem_B α hα₁ hα₂ q hq D hD).analyticAt z
  have hne : ¬ ∀ᶠ z in 𝓝 lam, D z = 0 := by
    intro h
    have hz : D = fun _ => 0 := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := lam)
      (fun z _ => han z) (fun z _ => analyticAt_const) h
    obtain ⟨M, hM⟩ := hq.2
    have hC := (theorem_C α hα₁ hα₂ q hq D hD (|M| + 1) (by positivity)
      (hM.mono fun t ht => by linarith [le_abs_self M])).2
    rw [hz] at hC
    simp at hC
    linarith
  exact ⟨fun h => hne (analyticOrderAt_eq_top.1 h), (han lam).analyticOrderAt_eq_zero,
    (han lam).eventually_eq_zero_or_eventually_ne_zero.resolve_left hne⟩

/-! ## Theorem D -/

theorem theorem_D (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (q : ℝ → ℝ) (hq : IsPotential q)
    (D : ℂ → ℂ) (hD : IsCharFun α q D) (lam : ℂ) :
    D (starRingEnd ℂ lam) = starRingEnd ℂ (D lam) := by
  obtain ⟨u, hu, hu1⟩ := hD lam
  obtain ⟨v, hv, hv1⟩ := hD (starRingEnd ℂ lam)
  have hw : IsSolution α q (starRingEnd ℂ lam) fun x => starRingEnd ℂ (u x) := by
    refine ⟨Complex.continuous_conj.comp_continuousOn hu.1, fun x hx => ?_⟩
    have hi : ∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q (starRingEnd ℂ lam)
        (fun x => starRingEnd ℂ (u x)) x t =
        starRingEnd ℂ (∫ t in Ioo (0 : ℝ) x, volterraIntegrand α q lam u x t) := by
      rw [← integral_conj]
      congr 1
      ext t
      simp only [volterraIntegrand, map_mul, map_sub, Complex.conj_ofReal]
    rw [hi]
    change starRingEnd ℂ (u x) = _
    rw [hu.2 x hx]
    simp only [map_add, map_mul, Complex.conj_ofReal]
  rw [← hv1, ← hu1]
  exact (theorem_A α hα₁ hα₂ q hq _).2 _ _ hv hw ⟨zero_le_one, le_rfl⟩

/-! ## Other forms of the target -/

lemma isPotential_of_strict {q : ℝ → ℝ} (h : IsStrictPotential q) : IsPotential q := by
  obtain ⟨hm, M, hM⟩ := h
  refine ⟨aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo hm, M, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hM t ht

/-- Every potential has a representative that is a potential in the strict sense. -/
lemma exists_strict {q : ℝ → ℝ} (hq : IsPotential q) :
    ∃ q', IsStrictPotential q' ∧ PotentialEq q q' := by
  obtain ⟨M, hM⟩ := hq.2
  refine ⟨fun t => max (-|M|) (min |M| (hq.1.mk q t)), ⟨?_, |M|, fun t _ => ?_⟩, ?_⟩
  · exact (measurable_const.max (measurable_const.min hq.1.measurable_mk)).comp
      measurable_subtype_coe
  · exact abs_le.2 ⟨le_max_left _ _,
      max_le (by linarith [abs_nonneg M]) (min_le_left _ _)⟩
  · filter_upwards [hM, hq.1.ae_eq_mk] with t h1 h2
    have h3 := abs_le.1 (h1.trans (le_abs_self M))
    rw [← h2, min_eq_right h3.2, max_eq_right h3.1]

theorem target_iff_strict :
    Target397 ↔
      ∀ α : ℝ, 1 < α → α < 2 →
        ∀ q₁ q₂ : ℝ → ℝ, IsStrictPotential q₁ → IsStrictPotential q₂ →
          ∀ D₁ D₂ : ℂ → ℂ, IsCharFun α q₁ D₁ → IsCharFun α q₂ D₂ →
            (∀ lam : ℂ, ord D₁ lam = ord D₂ lam) → PotentialEq q₁ q₂ := by
  constructor
  · intro h α hα₁ hα₂ q₁ q₂ h₁ h₂
    exact h α hα₁ hα₂ q₁ q₂ (isPotential_of_strict h₁) (isPotential_of_strict h₂)
  · intro h α hα₁ hα₂ q₁ q₂ h₁ h₂ D₁ D₂ hD₁ hD₂ ho
    obtain ⟨r₁, hr₁, he₁⟩ := exists_strict h₁
    obtain ⟨r₂, hr₂, he₂⟩ := exists_strict h₂
    have hr := h α hα₁ hα₂ r₁ r₂ hr₁ hr₂ D₁ D₂
      (((theorem_Q α hα₁ hα₂ _ _ h₁ (isPotential_of_strict hr₁) he₁).2 D₁).1 hD₁)
      (((theorem_Q α hα₁ hα₂ _ _ h₂ (isPotential_of_strict hr₂) he₂).2 D₂).1 hD₂) ho
    exact (he₁.trans hr).trans he₂.symm

lemma isPotential_Lp (q : Lp ℝ ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) : IsPotential q := by
  refine ⟨(Lp.aestronglyMeasurable q).aemeasurable, ‖q‖, ?_⟩
  have hfin : eLpNormEssSup q (volume.restrict (Ioo (0 : ℝ) 1)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    exact Lp.eLpNorm_ne_top q
  filter_upwards [ae_le_eLpNormEssSup (f := q) (μ := volume.restrict (Ioo (0 : ℝ) 1))] with t ht
  rw [Lp.norm_def, eLpNorm_exponent_top, ← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono hfin ht

theorem target_iff_Linfty :
    Target397 ↔
      ∀ α : ℝ, 1 < α → α < 2 →
        ∀ q₁ q₂ : Lp ℝ ⊤ (volume.restrict (Ioo (0 : ℝ) 1)),
          ∀ D₁ D₂ : ℂ → ℂ, IsCharFun α q₁ D₁ → IsCharFun α q₂ D₂ →
            (∀ lam : ℂ, ord D₁ lam = ord D₂ lam) → q₁ = q₂ := by
  constructor
  · intro h α hα₁ hα₂ q₁ q₂ D₁ D₂ hD₁ hD₂ ho
    exact Lp.ext (h α hα₁ hα₂ q₁ q₂ (isPotential_Lp q₁) (isPotential_Lp q₂) D₁ D₂ hD₁ hD₂ ho)
  · intro h α hα₁ hα₂ q₁ q₂ h₁ h₂ D₁ D₂ hD₁ hD₂ ho
    have key : ∀ {q : ℝ → ℝ}, IsPotential q →
        ∃ Q : Lp ℝ ⊤ (volume.restrict (Ioo (0 : ℝ) 1)), PotentialEq q Q := by
      intro q hq
      obtain ⟨M, hM⟩ := hq.2
      have hm : MemLp q ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) :=
        memLp_top_of_bound hq.1.aestronglyMeasurable M hM
      exact ⟨hm.toLp q, hm.coeFn_toLp.symm⟩
    obtain ⟨Q₁, he₁⟩ := key h₁
    obtain ⟨Q₂, he₂⟩ := key h₂
    have hQ := h α hα₁ hα₂ Q₁ Q₂ D₁ D₂
      (((theorem_Q α hα₁ hα₂ _ _ h₁ (isPotential_Lp Q₁) he₁).2 D₁).1 hD₁)
      (((theorem_Q α hα₁ hα₂ _ _ h₂ (isPotential_Lp Q₂) he₂).2 D₂).1 hD₂) ho
    subst hQ
    exact he₁.trans he₂.symm

end AIM397.Isospectral
