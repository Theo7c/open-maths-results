import AIM397.Interface
import AIM397.Foundations

/-!
# AIM 397: Theorem M′, Theorem N from Theorem M, and Section 10 of the paper

NOT CERTIFIED.
* `theorem_M'` is proved outright.
* `theorem_N_of_M` and `theorem_N_not_target_of_M` are CONDITIONAL on `StatementM`.
* `theorem_M_of_sections` is CONDITIONAL on the section statements it takes as hypotheses.

`Final.lean` supplies all of these hypotheses.  The file also holds the basic facts on `X` that the
later sections use.
-/

open MeasureTheory Set Filter Topology

namespace AIM397.Assembly

open NonrealZero (alpha c d b N_B)

/-! ## Theorem M′ -/

theorem theorem_M' (p : ℝ → ℝ) (hp : ContinuousOn p (Icc (0 : ℝ) 1))
    (hne : ∃ t₀ ∈ Icc (0 : ℝ) 1, p t₀ ≠ 0) :
    IsPotential p ∧ IsStrictPotential p ∧ ¬ PotentialEq p (fun _ => 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hb : ∀ t ∈ Ioo (0 : ℝ) 1, |p t| ≤ M := fun t ht => hM t (Ioo_subset_Icc_self ht)
  have hc := hp.mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  refine ⟨Foundations.isPotential_of_continuousOn hp, ⟨?_, M, hb⟩, ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.1 hc).measurable
  · intro h
    obtain ⟨t₀, ht₀, h0⟩ := hne
    unfold PotentialEq at h
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
    exact h0 (Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h hp continuousOn_const ht₀)

/-! ## Theorem N, conditional on Theorem M -/

/-- CONDITIONAL on `StatementM`. -/
theorem theorem_N_of_M (hM : StatementM) : NegTarget397 := by
  obtain ⟨p, hp, hne, D, h1, h0⟩ := hM
  obtain ⟨hq, -, hn⟩ := theorem_M' p hp hne
  exact ⟨9 / 5, by norm_num, by norm_num, p, fun _ => 0, hq,
    ⟨aemeasurable_const, 0, by simp⟩, D, D, h1, h0, fun _ => rfl, hn⟩

/-- CONDITIONAL on `StatementM`. -/
theorem theorem_N_not_target_of_M (hM : StatementM) : ¬ Target397 := by
  intro hT
  obtain ⟨α, h1, h2, q₁, q₂, hq₁, hq₂, D₁, D₂, hD₁, hD₂, ho, hn⟩ := theorem_N_of_M hM
  exact hn (hT α h1 h2 q₁ q₂ hq₁ hq₂ D₁ D₂ hD₁ hD₂ ho)

/-! ## Basic facts on `X` (part of Lemma 4.1) -/

lemma memLp_weight {δ : ℝ} (h1 : δ < 1 / 2) :
    MemLp (fun s : ℝ => s ^ (-δ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h : IntegrableOn (fun s : ℝ => s ^ (-δ * 2)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioo
  change s ^ (-δ * 2) = (s ^ (-δ)) ^ 2
  rw [Real.rpow_mul hs.1.le]; norm_num

lemma integrable_weight {δ : ℝ} (h1 : δ < 1 / 2) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntervalIntegrable (fun s => s ^ (-δ) * g s) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (memLp_weight h1).integrable_mul hg

lemma sub_interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2

lemma toFun_ac {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    AbsolutelyContinuousOnInterval (toFun δ x) 0 1 := by
  have h := (integrable_weight h1 (Lp.memLp x.2)).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => x.1) 0 1 := by
    simpa [AbsolutelyContinuousOnInterval] using tendsto_const_nhds
  exact hc.add h

lemma toFun_continuousOn {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    ContinuousOn (toFun δ x) (Icc 0 1) := by
  simpa [uIcc_of_le] using (toFun_ac h1 x).continuousOn

lemma toFun_hasDerivAt {δ : ℝ} (h1 : δ < 1 / 2) (x : X) :
    ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (toFun δ x) (t ^ (-δ) * x.2 t) t := by
  filter_upwards [(integrable_weight h1 (Lp.memLp x.2)).ae_hasDerivAt_integral] with t ht h
  have := ht (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self h) 0 (by simp)
  exact this.const_add x.1

/-- Two integrands that agree a.e. on `(0,1)` have the same integral over `(0,t)`. -/
lemma integral_congr_Ioo {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  apply intervalIntegral.integral_congr_ae
  have h := ae_restrict_iff' measurableSet_Ioo |>.1 h
  have hn : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h, hn] with s hs hs1 hst
  rw [uIoc_of_le ht.1] at hst
  exact hs ⟨hst.1, lt_of_le_of_ne (hst.2.trans ht.2) hs1⟩

lemma toFun_add {δ : ℝ} (h1 : δ < 1 / 2) (x y : X) :
    EqOn (toFun δ (x + y)) (fun t => toFun δ x t + toFun δ y t) (Icc 0 1) := by
  intro t ht
  have hx := (integrable_weight h1 (Lp.memLp x.2)).mono_set (sub_interval ht)
  have hy := (integrable_weight h1 (Lp.memLp y.2)).mono_set (sub_interval ht)
  have e : ∫ s in (0 : ℝ)..t, s ^ (-δ) * (x + y).2 s =
      ∫ s in (0 : ℝ)..t, (s ^ (-δ) * x.2 s + s ^ (-δ) * y.2 s) := by
    refine integral_congr_Ioo ?_ ht
    filter_upwards [Lp.coeFn_add x.2 y.2] with s hs
    rw [Prod.snd_add, hs, Pi.add_apply, mul_add]
  simp only [toFun, e, intervalIntegral.integral_add hx hy, Prod.fst_add]
  ring

lemma toFun_smul (δ : ℝ) (c : ℝ) (x : X) :
    EqOn (toFun δ (c • x)) (fun t => c * toFun δ x t) (Icc 0 1) := by
  intro t ht
  have e : ∫ s in (0 : ℝ)..t, s ^ (-δ) * (c • x).2 s =
      ∫ s in (0 : ℝ)..t, c * (s ^ (-δ) * x.2 s) := by
    refine integral_congr_Ioo ?_ ht
    filter_upwards [Lp.coeFn_smul c x.2] with s hs
    rw [Prod.smul_snd, hs, Pi.smul_apply, smul_eq_mul]; ring
  simp only [toFun, e, intervalIntegral.integral_const_mul, Prod.smul_fst, smul_eq_mul]
  ring

lemma toFun_toLp (δ : ℝ) (a : ℝ) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    toFun δ (a, hg.toLp g) t = a + ∫ s in (0 : ℝ)..t, s ^ (-δ) * g s := by
  rw [toFun, integral_congr_Ioo (hg.coeFn_toLp.mono fun s hs => by rw [hs]) ht]

/-- An element of `X` whose function vanishes on `(0,1)` is `0`. -/
lemma eq_zero_of_toFun {δ : ℝ} (h1 : δ < 1 / 2) {x : X}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, toFun δ x t = 0) : x = 0 := by
  have hcl : EqOn (toFun δ x) (fun _ => 0) (Icc 0 1) := by
    exact (show EqOn (toFun δ x) (fun _ => 0) (Ioo 0 1) from h).of_subset_closure
      (toFun_continuousOn h1 x) continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo (zero_ne_one (α := ℝ))).ge
  refine Prod.ext (by simpa [toFun] using hcl (x := 0) (by simp)) ?_
  rw [Prod.snd_zero, Lp.eq_zero_iff_ae_eq_zero]
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [toFun_hasDerivAt h1 x] with t ht hI
  have h0 : HasDerivAt (toFun δ x) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hI.1 hI.2] with s hs using h s hs
  have := (ht hI).unique h0
  exact (mul_eq_zero.1 this).resolve_left (Real.rpow_pos_of_pos hI.1 _).ne'

/-- Elements of `X` are determined by their functions on `[0,1]`. -/
lemma toFun_injective {δ : ℝ} (h1 : δ < 1 / 2) {x y : X}
    (h : EqOn (toFun δ x) (toFun δ y) (Icc 0 1)) : x = y := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℝ y]
  refine eq_zero_of_toFun h1 fun t ht => ?_
  have ht' := Ioo_subset_Icc_self ht
  rw [toFun_add h1 _ _ ht']; simp only [toFun_smul δ (-1) y ht', h ht']; ring

/-- The coordinates describe the paper's space: a function agrees on `[0,1]` with some `toFun δ x`
iff it is absolutely continuous on `[0,1]` with `t^δ p' ∈ L²(0,1)`. -/
theorem mem_X_iff {δ : ℝ} (h1 : δ < 1 / 2) (p : ℝ → ℝ) :
    (∃ x : X, EqOn p (toFun δ x) (Icc 0 1)) ↔
      AbsolutelyContinuousOnInterval p 0 1 ∧
        MemLp (fun t => t ^ δ * deriv p t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  constructor
  · rintro ⟨x, hx⟩
    constructor
    · have h := toFun_ac h1 x
      rw [absolutelyContinuousOnInterval_iff] at h ⊢
      intro ε hε
      obtain ⟨η, hη, H⟩ := h ε hε
      refine ⟨η, hη, fun F hF hs => ?_⟩
      convert H F hF hs using 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hF.1 i hi
      rw [uIcc_of_le zero_le_one] at this
      rw [hx this.1, hx this.2]
    · refine (Lp.memLp x.2).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
      filter_upwards [toFun_hasDerivAt h1 x] with t ht hI
      have hd : HasDerivAt p (t ^ (-δ) * x.2 t) t := by
        refine (ht hI).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hI.1 hI.2] with s hs using hx (Ioo_subset_Icc_self hs)
      rw [hd.deriv, ← mul_assoc, ← Real.rpow_add hI.1]
      simp
  · rintro ⟨hac, hL⟩
    refine ⟨(p 0, hL.toLp _), fun t ht => ?_⟩
    have hF := (hac.mono (sub_interval ht)).integral_deriv_eq_sub
    have e : ∫ s in (0 : ℝ)..t, s ^ (-δ) * (hL.toLp _ : ℝ → ℝ) s = ∫ s in (0 : ℝ)..t, deriv p s := by
      refine integral_congr_Ioo ?_ ht
      filter_upwards [hL.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with s hs hs0
      rw [hs, ← mul_assoc, ← Real.rpow_add hs0.1]
      simp
    simp only [toFun, e, hF]; ring

/-! ## `T_B` and `L` are unique, and `L` exists -/

lemma quot_mem {v r : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hr : 0 < r) : v / (1 + r) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hv.1 (by linarith), (div_le_one (by linarith)).2 (by linarith [hv.2])⟩

lemma TB_congr {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    TB f v = TB g v :=
  setIntegral_congr_fun measurableSet_Ioi fun r hr => by
    simp only [h (quot_mem hv hr)]

lemma RepTB.unique {δ : ℝ} (h1 : δ < 1 / 2) {T T' : X →L[ℝ] X} (h : RepTB δ T)
    (h' : RepTB δ T') : T = T' :=
  ContinuousLinearMap.ext fun x => toFun_injective h1 fun t ht => (h x ht).trans (h' x ht).symm

@[simp] lemma Yfun_mk (δ : ℝ) (T : X →L[ℝ] X) (s : X) :
    Yfun δ T (Submodule.Quotient.mk s) = toFun δ (T s) := rfl

lemma Yfun_injective {δ : ℝ} (h1 : δ < 1 / 2) (T : X →L[ℝ] X) {y z : Y T}
    (h : EqOn (Yfun δ T y) (Yfun δ T z) (Icc 0 1)) : y = z := by
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have := toFun_injective h1 (x := T s) (y := T r) h
  rw [Submodule.Quotient.eq]
  simp [LinearMap.mem_ker, this]

lemma RepL.unique {δ : ℝ} (h1 : δ < 1 / 2) {T : X →L[ℝ] X} {L L' : X →L[ℝ] Y T}
    (h : RepL δ T L) (h' : RepL δ T L') : L = L' :=
  ContinuousLinearMap.ext fun x => Yfun_injective h1 T fun t ht => (h x ht).trans (h' x ht).symm

/-- `L = T_B(I + A_0)`, the last sentence of Lemma 6.1. -/
lemma exists_L {δ : ℝ} (h1 : δ < 1 / 2) {T A₀ : X →L[ℝ] X} (hT : RepTB δ T)
    (hA : ∀ x : X, EqOn (toFun δ (T (A₀ x))) (TA (J (toFun δ x))) (Icc 0 1)) :
    ∃ L : X →L[ℝ] Y T, RepL δ T L := by
  refine ⟨T.ker.mkQL.comp (ContinuousLinearMap.id ℝ X + A₀), fun x t ht => ?_⟩
  change toFun δ (T (x + A₀ x)) t = _
  rw [map_add, toFun_add h1 _ _ ht]
  simp only [hT x ht, hA x ht, Lfun]

/-! ## Proposition 8.2 from Sections 4, 7 and Lemma 8.1 -/

theorem prop_8_2 (h4 : Sec4) (h7 : Sec7) (h8 : Sec8) {δ : ℝ} {T : X →L[ℝ] X} {L : X →L[ℝ] Y T}
    (hδ : Admissible δ) (hT : RepTB δ T) (hL : RepL δ T L) :
    L.range = ⊤ ∧ Module.finrank ℝ L.ker = Module.finrank ℝ T.ker ∧
      2 ≤ Module.finrank ℝ L.ker := by
  obtain ⟨hF, hi⟩ := h7 δ T L hδ hT hL
  have hd : Dense (L.range : Set (Y T)) := h8 δ T L hδ hT hL
  have ht : L.range = ⊤ := by
    apply SetLike.coe_injective
    rw [← hF.isClosed_range.closure_eq, hd.closure_eq]; rfl
  have h0 : Module.finrank ℝ (Y T ⧸ L.range) = 0 := by
    rw [ht]; exact Module.finrank_zero_of_subsingleton
  rw [h0] at hi
  have he : Module.finrank ℝ L.ker = Module.finrank ℝ T.ker := by push_cast at hi; omega
  exact ⟨ht, he, he ▸ ((h4 δ hδ).2.1 T hT).2⟩

/-! ## Section 10 -/

/-- The implicit function theorem step: near a zero with surjective derivative and nontrivial
complemented kernel there are nonzero solutions of arbitrarily small norm. -/
theorem exists_small_zero {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {f : V → W} {f' : V →L[ℝ] W}
    (hf : HasStrictFDerivAt f f' 0) (h0 : f 0 = 0) (hs : f'.range = ⊤)
    (hc : f'.ker.ClosedComplemented) [Nontrivial f'.ker] {ε : ℝ} (hε : 0 < ε) :
    ∃ x : V, x ≠ 0 ∧ ‖x‖ < ε ∧ f x = 0 := by
  let ψ : f'.ker → V := hf.implicitFunctionOfComplemented f f' hs hc (f 0)
  have hψ : HasFDerivAt ψ f'.ker.subtypeL 0 :=
    (hf.to_implicitFunctionOfComplemented hs hc).hasFDerivAt
  have hψ0 : ψ 0 = 0 := hf.implicitFunctionOfComplemented_apply_image hs hc
  have e1 : ∀ᶠ ν in 𝓝[≠] (0 : f'.ker), ψ ν ≠ 0 :=
    hψ.eventually_ne ⟨1, f'.ker.subtypeₗᵢ.isometry.antilipschitz⟩
  have e2 : ∀ᶠ ν in 𝓝[≠] (0 : f'.ker), ‖ψ ν‖ < ε := by
    have : Tendsto (fun ν => ‖ψ ν‖) (𝓝 0) (𝓝 0) := by
      simpa [hψ0] using hψ.continuousAt.norm.tendsto
    exact (this.eventually_lt_const hε).filter_mono nhdsWithin_le_nhds
  have e3 : ∀ᶠ ν in 𝓝[≠] (0 : f'.ker), f (ψ ν) = f 0 := by
    have ht : Tendsto (fun ν : f'.ker => (f 0, ν)) (𝓝 0) (𝓝 (f 0, 0)) :=
      (Continuous.prodMk_right (f 0)).tendsto 0
    exact (ht.eventually (hf.map_implicitFunctionOfComplemented_eq hs hc)).filter_mono
      nhdsWithin_le_nhds
  have : (𝓝[≠] (0 : f'.ker)).NeBot := Module.punctured_nhds_neBot ℝ f'.ker 0
  obtain ⟨ν, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  exact ⟨ψ ν, h1, h2, h3.trans h0⟩

/-- Section 10.  CONDITIONAL on the statements `Sec3`, `Sec4`, `Sec6`, `Sec7`, `Sec8`, `Sec9`.
(`Sec1Series`, `Sec1Kernels` and `Sec5` enter only through the proofs of those.) -/
theorem theorem_M_of_sections (h3 : Sec3) (h4 : Sec4) (h6 : Sec6) (h7 : Sec7) (h8 : Sec8)
    (h9 : Sec9) : StatementM := by
  obtain ⟨δ, hδ⟩ := h3.2.2.1
  have hδ1 := hδ.2.1
  obtain ⟨T, hT⟩ := (h4 δ hδ).1
  obtain ⟨⟨A₀, hA⟩, h6'⟩ := h6 δ T hδ hT
  obtain ⟨L, hL⟩ := exists_L hδ1 hT hA
  obtain ⟨r₀, Φ, hr, hΦ, hC, hΦ0, hD⟩ := h6' L hL
  obtain ⟨hs, -, h2⟩ := prop_8_2 h4 h7 h8 hδ hT hL
  obtain ⟨ε₀, hε, h9'⟩ := h9 δ hδ
  have : Nontrivial L.ker := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hst : HasStrictFDerivAt Φ L 0 :=
    (hC.contDiffAt (Metric.ball_mem_nhds 0 hr)).hasStrictFDerivAt' hD one_ne_zero
  obtain ⟨x, hx0, hxε, hx⟩ := exists_small_zero hst hΦ0 hs
    (h7 δ T L hδ hT hL).1.closedComplemented_ker (lt_min hr hε)
  have hz : ∀ v ∈ Ioo (0 : ℝ) 1, PhiFun (toFun δ x) v = 0 := by
    intro v hv
    rw [← ((hΦ x (hxε.trans_le (min_le_left _ _))).2 v hv).2, hx]
    change toFun δ (T 0) v = 0
    have hv' := Ioo_subset_Icc_self hv
    have := toFun_add hδ1 (T 0) (T 0) hv'
    simp only [map_zero, add_zero] at this ⊢
    linarith
  have hne : ∃ t₀ ∈ Icc (0 : ℝ) 1, toFun δ x t₀ ≠ 0 := by
    by_contra! h
    exact hx0 (eq_zero_of_toFun hδ1 fun t ht => h t (Ioo_subset_Icc_self ht))
  obtain ⟨D, hD0, -⟩ := Foundations.theorem_A' (9 / 5) (by norm_num) (by norm_num) (fun _ => 0)
    (Foundations.isPotential_const 0)
  exact ⟨toFun δ x, toFun_continuousOn hδ1 x, hne, D,
    h9' x (hxε.trans_le (min_le_right _ _)) hz D hD0, hD0⟩

/-- CONDITIONAL on the same statements. -/
theorem theorem_N_of_sections (h3 : Sec3) (h4 : Sec4) (h6 : Sec6) (h7 : Sec7) (h8 : Sec8)
    (h9 : Sec9) : NegTarget397 :=
  theorem_N_of_M (theorem_M_of_sections h3 h4 h6 h7 h8 h9)

end AIM397.Assembly
