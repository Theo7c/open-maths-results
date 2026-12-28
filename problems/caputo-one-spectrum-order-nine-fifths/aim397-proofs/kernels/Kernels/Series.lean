import Kernels.Simplex

/-! **Lemma 1.1**, second part: `Δ_q = ∑ f_n` with `f_n` the simplex integral (1.1); the bound
`|f_n| ≤ E^{n+1} Q^n / n!`; every `f_n` and `Δ_q` are entire. -/

open MeasureTheory Set Filter Topology

namespace AIM397.Kernels

open AIM397.Foundations

/-- `f_n(λ)`, formula (1.1):
`∫_{Σ_n} e(l_0)⋯e(l_{n-1}) w(l_n) ∏_{h=1}^n q(l_h + … + l_n) dl`. -/
noncomputable def fN (α : ℝ) (q : ℝ → ℝ) (n : ℕ) (lam : ℂ) : ℂ :=
  ∫ L, (∏ i : Fin n, eK α lam (L i.castSucc)) * wK α lam (L (Fin.last n)) *
    ∏ h : Fin n, (q (∑ j ∈ Finset.Ici h.succ, L j) : ℂ) ∂(simplexMeasure n)

lemma tail_sum {n : ℕ} (l : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.Ici i.succ, fullv l j = 1 - ps l i := by
  have h1 : ∑ j ∈ Finset.Ici i.succ, fullv l j =
      ∑ j, if i.succ ≤ j then fullv l j else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  have h2 : ps l i = ∑ j, if i.succ ≤ j then 0 else fullv l j := by
    rw [Fin.sum_univ_castSucc, ps]
    simp only [Fin.le_last, if_true, add_zero, fullv_castSucc]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j ≤ i
    · rw [if_pos h, if_neg (not_le.2 (Fin.castSucc_lt_succ_iff.2 h))]
    · rw [if_neg h, if_pos (not_lt.1 fun h' => h (Fin.castSucc_lt_succ_iff.1 h'))]
  have h3 : (∑ j, if i.succ ≤ j then fullv l j else 0) +
      (∑ j, if i.succ ≤ j then 0 else fullv l j) = 1 := by
    rw [← Finset.sum_add_distrib, ← fullv_sum l]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1, h2]; linarith

/-- (1.1) is the `n`-th iterate at `x = 1`. -/
lemma fN_eq (α : ℝ) (q : ℝ → ℝ) (n : ℕ) (lam : ℂ) :
    fN α q n lam = JJ (eK α lam) (wK α lam) q n 1 := by
  rw [fN, integral_simplex, JJ]
  congr 1; funext l
  simp only [gI, fullv_castSucc, fullv_last, tail_sum]

/-! ### Replacing `q` by a bounded Borel function -/

lemma exists_repr {q : ℝ → ℝ} (hq : IsPotential q) : ∃ (p : ℝ → ℝ) (Q : ℝ), Measurable p ∧
    0 ≤ Q ∧ (∀ t, |p t| ≤ Q) ∧ (∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → q t = p t) ∧ PotentialEq q p := by
  obtain ⟨hm, M, hM⟩ := hq
  have hae : q =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t => max (-|M|) (min |M| (hm.mk q t)) := by
    filter_upwards [hm.ae_eq_mk, hM] with t h1 h2
    have h3 := abs_le.1 (h2.trans (le_abs_self M))
    rw [← h1, min_eq_right h3.2, max_eq_right h3.1]
  refine ⟨_, |M|, measurable_const.max (measurable_const.min hm.measurable_mk), abs_nonneg _,
    fun t => ?_, ?_, hae⟩
  · have := abs_nonneg M
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · refine (ae_restrict_iff' measurableSet_Icc).1 ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hae

lemma JJ_congr (e w : ℝ → ℂ) {q p : ℝ → ℝ} (h : ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → q t = p t) (n : ℕ)
    {x : ℝ} (hx : x ≤ 1) : JJ e w q n x = JJ e w p n x := by
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ l : Fin n → ℝ, ∀ i, x - ps l i ∈ {t | t ∈ Icc (0 : ℝ) 1 → q t = p t} :=
    ae_all_iff.2 fun i => ae_ps h i x
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (measurableSet_reg n x)] with l h2 h3
  rw [gI, gI]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h2 i ⟨by linarith [ps_le h3 i], by linarith [ps_nonneg h3 i]⟩]

/-! ### Bounds on the kernels -/

lemma PK_bound {α : ℝ} (hα : 1 < α) {b : ℝ} (hb : 1 ≤ b) {Λ : ℝ} {lam : ℂ} (hl : ‖lam‖ ≤ Λ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖PK α lam b t‖ ≤ (cst b)⁻¹ * Real.exp Λ := by
  have h0 := cst_pos hb
  have h1 : t ^ (b - 1) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by linarith)
  have h2 : t ^ α ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by linarith)
  have h3 : 0 ≤ t ^ α := Real.rpow_nonneg ht.1 _
  have hz : ‖-lam * ((t ^ α : ℝ) : ℂ)‖ ≤ Λ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h3]
    exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans hl
  rw [PK, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((ML_norm_le hα hb _).trans ?_)
  gcongr

/-- One bound `E` for `e` and `w` on `[0,1]`, uniform for `|λ| ≤ Λ`. -/
lemma kernel_bounds {α : ℝ} (hα : 1 < α) (Λ : ℝ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ lam : ℂ, ‖lam‖ ≤ Λ →
    ∀ t ∈ Icc (0 : ℝ) 1, ‖eK α lam t‖ ≤ E ∧ ‖wK α lam t‖ ≤ E := by
  refine ⟨max ((cst α)⁻¹ * Real.exp Λ) ((cst 2)⁻¹ * Real.exp Λ), ?_, fun lam hl t ht => ⟨?_, ?_⟩⟩
  · have := cst_pos hα.le
    exact le_max_of_le_left (by positivity)
  · exact (PK_bound hα hα.le hl ht).trans (le_max_left _ _)
  · rw [wK_eq]; exact (PK_bound hα (by norm_num) hl ht).trans (le_max_right _ _)

lemma eK_zero {α : ℝ} (hα : 1 < α) (lam : ℂ) : eK α lam 0 = 0 := by
  rw [eK, Real.zero_rpow (by linarith)]; simp

/-! ### The series -/

/-- `x ↦ (f * h)(x)` is continuous on `[0,1]` when `f` is continuous and `f(0) = 0`. -/
lemma cv_continuousOn {f h : ℝ → ℂ} (hf : Continuous f) (f0 : f 0 = 0) (hh : Bd h) :
    ContinuousOn (cv f h) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have e : ∀ x ∈ Icc (0 : ℝ) 1, cv f h x = ∫ t in Ioo (0 : ℝ) 1, f (max (x - t) 0) * h t := by
    intro x hx
    symm
    rw [cv, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_right hx.2)]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      try dsimp only
      rw [max_eq_left (by linarith [ht.2])]
    · rintro t ⟨h1, h2⟩
      have : x ≤ t := by by_contra h3; exact h2 ⟨h1.1, not_le.1 h3⟩
      rw [max_eq_right (by linarith), f0, zero_mul]
  refine ContinuousOn.congr ?_ e
  have hc : ∀ x : ℝ, Continuous fun t : ℝ => f (max (x - t) 0) := fun x =>
    hf.comp ((continuous_const.sub continuous_id).max continuous_const)
  refine MeasureTheory.continuousOn_of_dominated (bound := fun t => M * ‖h t‖)
    (fun x _ => (hc x).aestronglyMeasurable.mul hh.1) (fun x hx => ?_)
    (hh.integrableOn.norm.const_mul M) (Eventually.of_forall fun t => ?_)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ ⟨le_max_right _ _,
      max_le (by linarith [hx.2, ht.1]) zero_le_one⟩) (norm_nonneg _)
  · exact ((hf.comp ((continuous_id.sub continuous_const).max continuous_const)).mul
      continuous_const).continuousOn

section Iterate

variable {e w u : ℝ → ℂ} {p : ℝ → ℝ} {Q : ℝ} (he : Continuous e) (e0 : e 0 = 0)
  (hw : Continuous w) (hp : Measurable p) (hQ : ∀ t, |p t| ≤ Q)
include he e0 hw hp hQ

omit he e0 hw in
lemma isPotential_of_bdd : IsPotential p :=
  ⟨hp.aemeasurable, Q, Eventually.of_forall hQ⟩

lemma JJ_continuousOn (n : ℕ) : ContinuousOn (JJ e w p n) (Icc 0 1) := by
  induction n with
  | zero => exact hw.continuousOn.congr fun x hx => JJ_zero _ _ _ hx.1
  | succ n ih =>
    exact (cv_continuousOn he e0 (bd_mul (isPotential_of_bdd hp hQ) ih)).congr
      fun x hx => JJ_succ he hw hp hQ n hx.2

/-- The remainder after `n` iterations. -/
lemma remainder_succ (hu : ContinuousOn u (Icc 0 1))
    (hsol : ∀ x ∈ Icc (0 : ℝ) 1, u x = w x + cv e (fun t => (p t : ℂ) * u t) x) (n : ℕ) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x - ∑ m ∈ Finset.range (n + 1), JJ e w p m x =
      cv e (fun t => (p t : ℂ) * (u t - ∑ m ∈ Finset.range n, JJ e w p m t)) x := by
  have hpot := isPotential_of_bdd hp hQ
  induction n with
  | zero =>
    intro x hx
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, sub_zero]
    rw [JJ_zero _ _ _ hx.1, hsol x hx]; ring
  | succ n ih =>
    intro x hx
    have hJ := JJ_continuousOn he e0 hw hp hQ
    have hS : ContinuousOn (fun t => u t - ∑ m ∈ Finset.range n, JJ e w p m t) (Icc 0 1) :=
      hu.sub (continuousOn_finsetSum _ fun m _ => hJ m)
    have h1 : cv e (fun t => (p t : ℂ) * (u t - ∑ m ∈ Finset.range (n + 1), JJ e w p m t)) x =
        cv e (fun t => (p t : ℂ) * (u t - ∑ m ∈ Finset.range n, JJ e w p m t)) x -
          cv e (fun t => (p t : ℂ) * JJ e w p n t) x := by
      rw [← cv_sub he (bd_mul hpot hS) (bd_mul hpot (hJ n)) hx.2]
      congr 1; funext t; rw [Finset.sum_range_succ]; ring
    rw [h1, ← ih x hx, ← JJ_succ he hw hp hQ n hx.2, Finset.sum_range_succ _ (n + 1)]
    ring

lemma remainder_bound {E U : ℝ} (hE : ∀ t ∈ Icc (0 : ℝ) 1, ‖e t‖ ≤ E)
    (hu : ContinuousOn u (Icc 0 1)) (hU : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ U)
    (hsol : ∀ x ∈ Icc (0 : ℝ) 1, u x = w x + cv e (fun t => (p t : ℂ) * u t) x) (n : ℕ) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖u x - ∑ m ∈ Finset.range n, JJ e w p m x‖ ≤
      (E * Q) ^ n * U * x ^ n / n.factorial := by
  induction n with
  | zero => intro x hx; simpa using hU x hx
  | succ n ih =>
    intro x hx
    rw [remainder_succ he e0 hw hp hQ hu hsol n x hx]
    refine (cv_step_bound hE hQ hx ih).trans (le_of_eq ?_)
    ring

end Iterate

variable {α : ℝ} (hα : 1 < α)
include hα

/-- `|f_n(λ)| ≤ E^{n+1} Q^n / n!`, uniformly for `|λ| ≤ Λ`. -/
theorem fN_bound {q : ℝ → ℝ} (hq : IsPotential q) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ Λ : ℝ, ∃ E : ℝ, 0 ≤ E ∧
    ∀ (n : ℕ) (lam : ℂ), ‖lam‖ ≤ Λ → ‖fN α q n lam‖ ≤ E ^ (n + 1) * Q ^ n / n.factorial := by
  obtain ⟨p, Q, hp, hQ0, hQ, hqp, -⟩ := exists_repr hq
  refine ⟨Q, hQ0, fun Λ => ?_⟩
  obtain ⟨E, hE0, hE⟩ := kernel_bounds hα Λ
  refine ⟨E, hE0, fun n lam hl => ?_⟩
  rw [fN_eq, JJ_congr _ _ hqp n le_rfl]
  have h := JJ_bound (eK_continuous hα lam) (wK_continuous hα lam) hp
    (fun t ht => (hE lam hl t ht).1) (fun t ht => (hE lam hl t ht).2) hQ n 1 (by simp)
  simpa using h

omit hα in
lemma majorant_summable (E Q : ℝ) :
    Summable fun n : ℕ => E ^ (n + 1) * Q ^ n / n.factorial := by
  refine ((Real.summable_pow_div_factorial (E * Q)).mul_left E).congr fun n => ?_
  rw [mul_pow]; ring

omit hα in
/-- `f_0(λ) = w(1)`. -/
theorem fN_zero (q : ℝ → ℝ) (lam : ℂ) : fN α q 0 lam = wK α lam 1 := by
  rw [fN_eq, JJ_zero _ _ _ zero_le_one]

/-- **Lemma 1.1, the series.**  `Δ_q(λ) = ∑_{n ≥ 0} f_n(λ)`. -/
theorem lemma_1_1_series {q : ℝ → ℝ} (hq : IsPotential q) (hα₂ : α < 2) {D : ℂ → ℂ}
    (hD : IsCharFun α q D) (lam : ℂ) : HasSum (fun n => fN α q n lam) (D lam) := by
  obtain ⟨p, Q, hp, hQ0, hQ, hqp, hpe⟩ := exists_repr hq
  have hpp : IsPotential p := ⟨hp.aemeasurable, Q, Eventually.of_forall hQ⟩
  obtain ⟨u, hu, hu1⟩ := hD lam
  have hu' := ((theorem_Q α hα hα₂ q p hq hpp hpe).1 lam u).1 hu
  obtain ⟨huc, hsol⟩ := (lemma_1_1_equiv hα lam hpp u).1 hu'
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  obtain ⟨E, hE0, hE⟩ := kernel_bounds hα ‖lam‖
  obtain ⟨Q', -, hb⟩ := fN_bound hα hq
  obtain ⟨E', -, hb⟩ := hb ‖lam‖
  have hsum : Summable fun n => fN α q n lam :=
    Summable.of_norm_bounded (majorant_summable E' Q') fun n => hb n lam le_rfl
  rw [hsum.hasSum_iff_tendsto_nat, ← hu1, tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun n : ℕ => U * ((E * Q) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (E * Q)).tendsto_atTop_zero.const_mul U
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
  have h := remainder_bound (eK_continuous hα lam) (eK_zero hα lam) (wK_continuous hα lam) hp hQ
    (fun t ht => (hE lam le_rfl t ht).1) huc hU hsol n 1 (by simp)
  rw [norm_sub_rev]
  have e : ∑ m ∈ Finset.range n, fN α q m lam =
      ∑ m ∈ Finset.range n, JJ (eK α lam) (wK α lam) p m 1 :=
    Finset.sum_congr rfl fun m _ => by rw [fN_eq, JJ_congr _ _ hqp m le_rfl]
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [one_pow]; ring

/-- `Δ_0(λ) = w(1) = f_0(λ)`. -/
theorem char_zero {D₀ : ℂ → ℂ} (hD : IsCharFun α (fun _ => 0) D₀) (lam : ℂ) :
    D₀ lam = wK α lam 1 := by
  obtain ⟨u, hu, hu1⟩ := hD lam
  have h := ((lemma_1_1_equiv hα lam (isPotential_const 0) u).1 hu).2 1 (by simp)
  rw [← hu1, h]
  simp [cv]

/-! ### Analyticity in `λ` -/

omit hα in
/-- The points `1/(n+1)` tend to `0` in `ℂ` without reaching it. -/
lemma tendsto_one_div_punctured :
    Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [Complex.ofReal_zero] at this
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact Complex.ofReal_ne_zero.2 this.ne'

omit hα in
/-- A parameter integral over a finite measure of locally bounded entire functions is entire. -/
lemma entire_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S) {F : ℂ → X → ℂ} (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ x ∈ S, Differentiable ℂ fun z => F z x)
    (hb : ∀ Λ : ℝ, ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ Λ → ∀ x ∈ S, ‖F z x‖ ≤ C) :
    Differentiable ℂ fun z => ∫ x, F z x ∂μ := by
  intro z₀
  obtain ⟨C, hC⟩ := hb (‖z₀‖ + 2)
  have hlim : AEStronglyMeasurable (fun x => deriv (fun z => F z x) z₀) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) x => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ •
        (F (z₀ + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) x - F z₀ x))
      (fun n => (((hm (z₀ + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))).sub (hm z₀)).const_smul
        (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹).congr (Eventually.of_forall fun _ => rfl)) ?_
    refine hS.mono fun x hx => ?_
    exact ((hd x hx z₀).hasDerivAt.tendsto_slope_zero).comp tendsto_one_div_punctured
  have hball : ∀ z ∈ Metric.ball z₀ 1, ∀ y ∈ Metric.closedBall z 1, ‖y‖ ≤ ‖z₀‖ + 2 := by
    intro z hz y hy
    have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    have h2 : ‖y - z‖ ≤ 1 := by simpa [dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - z) + (z - z₀) + z₀‖ := by congr 1; ring
      _ ≤ ‖y - z‖ + ‖z - z₀‖ + ‖z₀‖ := norm_add₃_le
      _ ≤ _ := by linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ 1)
    (F' := fun z x => deriv (fun z => F z x) z) (bound := fun _ => C)
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall hm) ?_ hlim ?_
    (integrable_const _) ?_).2.differentiableAt
  · exact Integrable.of_bound (hm z₀) C (hS.mono fun x hx => hC z₀ (by linarith) x hx)
  · refine hS.mono fun x hx z hz => ?_
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) one_pos
      (hd x hx).diffContOnCl
      fun y hy => hC y (hball z hz y (Metric.sphere_subset_closedBall hy)) x hx
    simpa using h
  · exact hS.mono fun x hx z _ => (hd x hx z).hasDerivAt

lemma PK_entire {b : ℝ} (hb : 1 ≤ b) (x : ℝ) : Differentiable ℂ fun lam => PK α lam b x := by
  unfold PK
  exact (differentiable_const _).mul
    ((ML_differentiable hα hb).comp (differentiable_id.neg.mul_const _))

/-- Each `f_n` is entire. -/
theorem fN_entire {q : ℝ → ℝ} (hq : IsPotential q) (n : ℕ) : Differentiable ℂ (fN α q n) := by
  obtain ⟨p, Q, hp, hQ0, hQ, hqp, -⟩ := exists_repr hq
  have e : fN α q n = fun lam => ∫ l in reg n 1, gI (eK α lam) (wK α lam) p 1 l := by
    funext lam; rw [fN_eq, JJ_congr _ _ hqp n le_rfl, JJ]
  have : IsFiniteMeasure (volume.restrict (reg n 1)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact reg_finite n 1⟩
  rw [e]
  refine entire_integral (S := reg n 1) (ae_restrict_mem (measurableSet_reg n 1))
    (fun lam => (gI_measurable (eK_continuous hα lam) (wK_continuous hα lam) hp 1).aestronglyMeasurable)
    (fun l _ => ?_) fun Λ => ?_
  · unfold gI
    refine Differentiable.mul (Differentiable.mul ?_ ?_) (differentiable_const _)
    · exact Differentiable.fun_finsetProd fun i _ => PK_entire hα hα.le (l i)
    · simp_rw [wK_eq]; exact PK_entire hα (by norm_num) _
  · obtain ⟨E, hE0, hE⟩ := kernel_bounds hα Λ
    exact ⟨E ^ n * E * Q ^ n, fun lam hl l hlr => gI_bound (fun t ht => (hE lam hl t ht).1)
      (fun t ht => (hE lam hl t ht).2) hQ le_rfl hlr⟩

/-- **Lemma 1.1, last statement.**  `Δ_q` is entire. -/
theorem char_entire {q : ℝ → ℝ} (hq : IsPotential q) (hα₂ : α < 2) {D : ℂ → ℂ}
    (hD : IsCharFun α q D) : Differentiable ℂ D := by
  have e : D = fun lam => ∑' n, fN α q n lam :=
    funext fun lam => (lemma_1_1_series hα hq hα₂ hD lam).tsum_eq.symm
  intro z
  obtain ⟨Q, -, hb⟩ := fN_bound hα hq
  obtain ⟨E, -, hb⟩ := hb (‖z‖ + 1)
  rw [e]
  refine (Complex.differentiableOn_tsum_of_summable_norm (majorant_summable E Q)
    (fun n => (fN_entire hα hq n).differentiableOn) Metric.isOpen_ball
    (fun n w hw => hb n w (mem_ball_zero_iff.1 hw).le)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1)))

end AIM397.Kernels
