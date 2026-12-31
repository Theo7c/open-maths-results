import ROBIN.BoundaryTrace
import ROBIN.Dense
open MeasureTheory Set Metric Filter
open scoped Real ENNReal ContDiff Topology

/-! Traces exist and are unique, and the eigenvalue over `H¹(Ω)` equals the one over `C¹` functions, for
every bounded open convex `Ω`. -/
namespace RobinDisc
variable {Ω : Set ℂ} {u : ℂ → ℝ}

lemma cont_memLp {F : Type*} [NormedAddCommGroup F] (hΩ : Dom Ω) {f : ℂ → F} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  obtain ⟨R, hR⟩ := hΩ.bounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩ.bounded.measure_lt_top⟩
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with z hz
  exact hC z (hR hz)

/-- Weak derivatives are unique. -/
lemma weak_unique (hΩ : IsOpen Ω) {g₁ g₂ : ℂ → ℂ →L[ℝ] ℝ}
    (m₁ : MemLp g₁ 2 (volume.restrict Ω)) (m₂ : MemLp g₂ 2 (volume.restrict Ω))
    (h₁ : IsWeakDeriv Ω u g₁) (h₂ : IsWeakDeriv Ω u g₂) : g₁ =ᵐ[volume.restrict Ω] g₂ := by
  have key : ∀ v : ℂ, ∀ᵐ z ∂(volume.restrict Ω), g₁ z v = g₂ z v := by
    intro v
    have mv : ∀ {g : ℂ → ℂ →L[ℝ] ℝ}, MemLp g 2 (volume.restrict Ω) →
        MemLp (fun z => g z v) 2 (volume.restrict Ω) := fun hg =>
      (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' hg
    have hd := (mv m₁).sub (mv m₂)
    have li : LocallyIntegrableOn (fun z => g₁ z v - g₂ z v) Ω volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hd.locallyIntegrable (by norm_num))
    have := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero li fun φ hφ hc hs => ?_
    · rw [ae_restrict_iff' hΩ.measurableSet]
      filter_upwards [this] with z hz hz'
      exact sub_eq_zero.1 (hz hz')
    · have φm : MemLp φ 2 (volume.restrict Ω) :=
        (hφ.continuous.memLp_of_hasCompactSupport hc).restrict _
      have i₁ : Integrable (fun z => g₁ z v * φ z) (volume.restrict Ω) := (mv m₁).integrable_mul φm
      have i₂ : Integrable (fun z => g₂ z v * φ z) (volume.restrict Ω) := (mv m₂).integrable_mul φm
      have e : ∫ z, φ z • (g₁ z v - g₂ z v) = ∫ z in Ω, φ z • (g₁ z v - g₂ z v) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), zero_smul]
      have e' : ∀ z, φ z • (g₁ z v - g₂ z v) = g₁ z v * φ z - g₂ z v * φ z := fun z => by
        rw [smul_eq_mul]; ring
      rw [e]; simp_rw [e']
      rw [integral_sub i₁ i₂]
      have a := h₁ φ hφ hc hs v
      have b := h₂ φ hφ hc hs v
      linarith
  filter_upwards [key 1, key Complex.I] with z h1 h2
  ext w
  have : w = w.re • (1:ℂ) + w.im • Complex.I := by
    simp [Complex.re_add_im]
  rw [this, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

lemma weakDeriv_spec (h : MemH1 Ω u) :
    MemLp (weakDeriv Ω u) 2 (volume.restrict Ω) ∧ IsWeakDeriv Ω u (weakDeriv Ω u) := by
  rw [weakDeriv, dif_pos h]; exact h.2.choose_spec

/-- `weakDeriv` is the weak derivative, whichever version is used. -/
theorem weakDeriv_ae_eq (hΩ : IsOpen Ω) {g : ℂ → ℂ →L[ℝ] ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (m : MemLp g 2 (volume.restrict Ω)) (h : IsWeakDeriv Ω u g) :
    weakDeriv Ω u =ᵐ[volume.restrict Ω] g :=
  have := weakDeriv_spec ⟨hu, g, m, h⟩
  weak_unique hΩ this.1 m this.2 h

/-- The classical derivative of a `C¹` function is its weak derivative. -/
lemma c1_weak (hu : ContDiff ℝ 1 u) : IsWeakDeriv Ω u (fderiv ℝ u) := by
  intro φ hφ hc hs v
  have cu := hu.continuous
  have cd := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have cφ := hφ.continuous
  have cφd := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hc' : HasCompactSupport fun z => fderiv ℝ φ z v := hc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := u) (g := φ) (v := v)
    ((cd.mul cφ).integrable_of_hasCompactSupport hc.mul_left)
    ((cu.mul cφd).integrable_of_hasCompactSupport hc'.mul_left)
    ((cu.mul cφ).integrable_of_hasCompactSupport hc.mul_left)
    (fun z _ => hu.differentiable one_ne_zero z) (fun z _ => hφ.differentiable (by simp) z)
  have z1 : ∀ z, z ∉ Ω → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hs h)
  have z2 : ∀ z, z ∉ Ω → fderiv ℝ φ z v = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs (tsupport_fderiv_subset ℝ h))]; rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [z2 z hz, mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [z1 z hz, mul_zero], h]

lemma c1_memH1 (hΩ : Dom Ω) (hu : ContDiff ℝ 1 u) : MemH1 Ω u :=
  ⟨cont_memLp hΩ hu.continuous, _, cont_memLp hΩ (hu.continuous_fderiv one_ne_zero), c1_weak hu⟩

lemma c1_weakDeriv (hΩ : Dom Ω) (hu : ContDiff ℝ 1 u) :
    weakDeriv Ω u =ᵐ[volume.restrict Ω] fderiv ℝ u :=
  weakDeriv_ae_eq hΩ.isOpen (cont_memLp hΩ hu.continuous)
    (cont_memLp hΩ (hu.continuous_fderiv one_ne_zero)) (c1_weak hu)

lemma tri_sub {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    (a b c : X → F) :
    eLpNorm (a - b) 2 μ ≤ eLpNorm (a - c) 2 μ + eLpNorm (b - c) 2 μ := by
  have : a - b = (a - c) - (b - c) := by abel
  rw [this]; exact eLpNorm_sub_le (by norm_num)

/-- Boundary values of `H¹`-close functions are close in `L²(∂Ω)`. -/
lemma bdry_close (hΩ : Dom Ω) (hu : MemH1 Ω u) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ ψ : ℂ → ℝ,
    ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ → eLpNorm (φ - ψ) 2 (μH[1].restrict (frontier Ω)) ≤
      C * ((eLpNorm (φ - u) 2 (volume.restrict Ω) +
          eLpNorm (fderiv ℝ φ - weakDeriv Ω u) 2 (volume.restrict Ω)) +
        (eLpNorm (ψ - u) 2 (volume.restrict Ω) +
          eLpNorm (fderiv ℝ ψ - weakDeriv Ω u) 2 (volume.restrict Ω))) := by
  obtain ⟨C, hC, H⟩ := trace_ineq hΩ
  refine ⟨C, hC, fun φ ψ hφ hψ => (H (φ - ψ) (hφ.sub hψ)).trans ?_⟩
  have e : fderiv ℝ (φ - ψ) = fderiv ℝ φ - fderiv ℝ ψ := by
    ext1 z
    exact fderiv_sub (hφ.differentiable one_ne_zero z) (hψ.differentiable one_ne_zero z)
  rw [e]
  have a := tri_sub (μ := volume.restrict Ω) φ ψ u
  have b := tri_sub (μ := volume.restrict Ω) (fderiv ℝ φ) (fderiv ℝ ψ) (weakDeriv Ω u)
  refine mul_le_mul' le_rfl ?_
  refine (add_le_add a b).trans (le_of_eq ?_)
  abel

/-- Independence of the sequence: two `C¹` sequences with the same `H¹` limit have boundary values that
merge in `L²(∂Ω)`. -/
lemma bdry_merge (hΩ : Dom Ω) (hu : MemH1 Ω u) {φ ψ : ℕ → ℂ → ℝ} (sφ : ∀ n, ContDiff ℝ 1 (φ n))
    (sψ : ∀ n, ContDiff ℝ 1 (ψ n)) (hφ : TendstoH1 Ω φ u) (hψ : TendstoH1 Ω ψ u) :
    Tendsto (fun n => eLpNorm (φ n - ψ n) 2 (μH[1].restrict (frontier Ω))) atTop (𝓝 0) := by
  obtain ⟨C, hC, H⟩ := bdry_close hΩ hu
  refine squeeze_enn ?_ fun n => H _ _ (sφ n) (sψ n)
  have := ENNReal.Tendsto.const_mul (a := C) ((hφ.1.add hφ.2).add (hψ.1.add hψ.2)) (Or.inr hC)
  simpa using this

lemma exists_smooth (hΩ : Dom Ω) (hu : MemH1 Ω u) :
    ∃ φ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧ TendstoH1 Ω φ u :=
  smooth_dense hΩ hu.1 (weakDeriv_spec hu).1 (weakDeriv_spec hu).2

lemma c1_memLp_bdry (hΩ : Dom Ω) (hu : ContDiff ℝ 1 u) :
    MemLp u 2 (μH[1].restrict (frontier Ω)) := by
  obtain ⟨C, hC, H⟩ := trace_ineq hΩ
  exact (H u hu).trans_lt (ENNReal.mul_lt_top hC.lt_top
    (ENNReal.add_lt_top.2 ⟨cont_memLp hΩ hu.continuous,
      cont_memLp hΩ (hu.continuous_fderiv one_ne_zero)⟩))

lemma one_le_inf : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top

/-- **Every `H¹` function on a bounded open convex set has a trace.** -/
theorem exists_trace (hΩ : Dom Ω) (hu : MemH1 Ω u) : ∃ τ, IsTrace Ω u τ := by
  obtain ⟨φ, sφ, hφ⟩ := exists_smooth hΩ hu
  have sφ1 : ∀ n, ContDiff ℝ 1 (φ n) := fun n => (sφ n).of_le one_le_inf
  obtain ⟨C, hC, H⟩ := bdry_close hΩ hu
  set a : ℕ → ℝ≥0∞ := fun n => eLpNorm (φ n - u) 2 (volume.restrict Ω) +
    eLpNorm (fderiv ℝ (φ n) - weakDeriv Ω u) 2 (volume.restrict Ω) with ha
  have a0 : Tendsto (fun n => C * a n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := C) (hφ.1.add hφ.2) (Or.inr hC)
  have mφ := fun n => c1_memLp_bdry hΩ (sφ1 n)
  set f : ℕ → Lp ℝ 2 (μH[1].restrict (frontier Ω)) := fun n => (mφ n).toLp (φ n) with hf
  have cs : CauchySeq f := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    have h2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (a0.eventually (gt_mem_nhds h2))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hf, Lp.edist_toLp_toLp]
    refine (H _ _ (sφ1 m) (sφ1 n)).trans_lt ?_
    rw [mul_add]
    exact (ENNReal.add_lt_add (hN m hm) (hN n hn)).trans_eq (ENNReal.add_halves ε)
  obtain ⟨τ, hτ⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨τ, Lp.memLp τ, φ, sφ, hφ, ?_⟩
  refine (tendsto_iff_edist_tendsto_0.1 hτ).congr fun n => ?_
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((mφ n).coeFn_toLp.sub .rfl)

/-- The trace is the limit of boundary values along **every** `C¹` sequence converging in `H¹`. -/
theorem IsTrace.tendsto (hΩ : Dom Ω) (hu : MemH1 Ω u) {τ : ℂ → ℝ} (h : IsTrace Ω u τ)
    {ψ : ℕ → ℂ → ℝ} (sψ : ∀ n, ContDiff ℝ 1 (ψ n)) (hψ : TendstoH1 Ω ψ u) :
    Tendsto (fun n => eLpNorm (ψ n - τ) 2 (μH[1].restrict (frontier Ω))) atTop (𝓝 0) := by
  obtain ⟨mτ, φ, sφ, hφ, hφτ⟩ := h
  have sφ1 : ∀ n, ContDiff ℝ 1 (φ n) := fun n => (sφ n).of_le one_le_inf
  have m := bdry_merge hΩ hu sψ sφ1 hψ hφ
  have t := m.add hφτ
  rw [add_zero] at t
  refine squeeze_enn t fun n => ?_
  have e : ψ n - τ = (ψ n - φ n) + (φ n - τ) := by abel
  simp only [e]
  exact eLpNorm_add_le (by norm_num)

/-- **The trace is unique.** -/
theorem IsTrace.ae_eq (hΩ : Dom Ω) (hu : MemH1 Ω u) {τ σ : ℂ → ℝ} (h : IsTrace Ω u τ)
    (h' : IsTrace Ω u σ) : τ =ᵐ[μH[1].restrict (frontier Ω)] σ := by
  obtain ⟨mσ, φ, sφ, hφ, hφσ⟩ := h'
  have t := h.tendsto hΩ hu (fun n => (sφ n).of_le one_le_inf) hφ
  have z : eLpNorm (τ - σ) 2 (μH[1].restrict (frontier Ω)) ≤ 0 := by
    have t' := t.add hφσ
    rw [add_zero] at t'
    refine ge_of_tendsto t' (.of_forall fun n => ?_)
    have e : τ - σ = (φ n - σ) - (φ n - τ) := by abel
    rw [e, add_comm]
    exact eLpNorm_sub_le (by norm_num)
  have := (eLpNorm_eq_zero_iff (by norm_num)).1 (le_antisymm z bot_le)
  filter_upwards [this] with x hx
  exact sub_eq_zero.1 hx

lemma trace_spec (hΩ : Dom Ω) (hu : MemH1 Ω u) : IsTrace Ω u (trace Ω u) := by
  have h := exists_trace hΩ hu
  rw [trace, dif_pos h]; exact h.choose_spec

lemma eLp_sub_zero {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {f g : X → F} (h : f =ᵐ[μ] g) : eLpNorm (f - g) 2 μ = 0 := by
  have e : f - g =ᵐ[μ] (0 : X → F) := by
    filter_upwards [h] with z hz
    rw [Pi.sub_apply, hz, sub_self, Pi.zero_apply]
  rw [eLpNorm_congr_ae e]; exact eLpNorm_zero

lemma tendsto_const_H1 (hΩ : Dom Ω) (hu : ContDiff ℝ 1 u) : TendstoH1 Ω (fun _ => u) u := by
  have z1 : eLpNorm (u - u) 2 (volume.restrict Ω) = 0 := eLp_sub_zero .rfl
  have z2 : eLpNorm (fderiv ℝ u - weakDeriv Ω u) 2 (volume.restrict Ω) = 0 :=
    eLp_sub_zero (c1_weakDeriv hΩ hu).symm
  constructor
  · simp only [z1]; exact tendsto_const_nhds
  · simp only [z2]; exact tendsto_const_nhds

/-- The trace of a `C¹` function is its restriction to the boundary. -/
lemma c1_trace (hΩ : Dom Ω) (hu : ContDiff ℝ 1 u) :
    trace Ω u =ᵐ[μH[1].restrict (frontier Ω)] u := by
  have m := c1_memH1 hΩ hu
  obtain ⟨φ, sφ, hφ⟩ := exists_smooth hΩ m
  have sφ1 : ∀ n, ContDiff ℝ 1 (φ n) := fun n => (sφ n).of_le one_le_inf
  have hc := tendsto_const_H1 hΩ hu
  have ht : IsTrace Ω u u :=
    ⟨c1_memLp_bdry hΩ hu, φ, sφ, hφ, bdry_merge hΩ m sφ1 (fun _ => hu) hφ hc⟩
  exact (trace_spec hΩ m).ae_eq hΩ m ht

lemma energyH_c1 (hΩ : Dom Ω) (hu : ContDiff ℝ 1 u) (β : ℝ) : energyH Ω β u = energy Ω β u := by
  rw [energyH, energy]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [c1_weakDeriv hΩ hu] with z hz
    rw [hz]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [c1_trace hΩ hu] with z hz
    rw [hz]

/-- `L²` convergence gives convergence of the integrals of squares. -/
lemma sq_tendsto {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {f : ℕ → X → F} {g : X → F} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
  have e : ∀ {k : X → F}, MemLp k 2 μ → ∫ x, ‖k x‖ ^ 2 ∂μ = (eLpNorm k 2 μ).toReal ^ 2 := by
    intro k hk
    rw [← ENNReal.toReal_pow, eL2_sq hk.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun _ => sq_nonneg _) (hk.aestronglyMeasurable.norm.pow 2)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [e (hf _), e hg]
  refine Tendsto.pow ?_ 2
  rw [tendsto_iff_dist_tendsto_zero]
  have hr : Tendsto (fun n => (eLpNorm (f n - g) 2 μ).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [Function.comp_def] using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr
  have fd := ((hf n).sub hg).ne
  have h1 : eLpNorm (f n) 2 μ ≤ eLpNorm (f n - g) 2 μ + eLpNorm g 2 μ := by
    simpa using eLpNorm_add_le (f := f n - g) (g := g) (μ := μ) (p := 2) (by norm_num)
  have h2 : eLpNorm g 2 μ ≤ eLpNorm (f n) 2 μ + eLpNorm (f n - g) 2 μ := by
    simpa using eLpNorm_sub_le (f := f n) (g := f n - g) (μ := μ) (p := 2) (by norm_num)
  have k1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fd, hg.ne⟩) h1
  have k2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hf n).ne, fd⟩) h2
  rw [ENNReal.toReal_add fd hg.ne] at k1
  rw [ENNReal.toReal_add (hf n).ne fd] at k2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

lemma sq_tendsto' {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  simpa [Real.norm_eq_abs, sq_abs] using sq_tendsto hf hg h

/-- **The `H¹` eigenvalue equals the `C¹` one**, for every bounded open convex set and every `β`. -/
theorem lambda1_eq (hΩ : Dom Ω) (β : ℝ) :
    lambda1 Ω β = ⨅ u : {u : ℂ → ℝ // Adm Ω u},
      ((energy Ω β u / ∫ z in Ω, u.1 z ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (le_iInf fun u => ?_) (le_iInf fun u => ?_)
  · refine (iInf_le _ ⟨u.1, c1_memH1 hΩ u.2.1, u.2.2⟩).trans (le_of_eq ?_)
    simp only [energyH_c1 hΩ u.2.1]
  · obtain ⟨u, hu, hpos⟩ := u
    obtain ⟨φ, sφ, hφ⟩ := exists_smooth hΩ hu
    have sφ1 : ∀ n, ContDiff ℝ 1 (φ n) := fun n => (sφ n).of_le one_le_inf
    have t1 := sq_tendsto' (fun n => cont_memLp hΩ (sφ n).continuous) hu.1 hφ.1
    have t2 := sq_tendsto (fun n => cont_memLp hΩ ((sφ1 n).continuous_fderiv one_ne_zero))
      (weakDeriv_spec hu).1 hφ.2
    have ts := trace_spec hΩ hu
    have t3 := sq_tendsto' (fun n => c1_memLp_bdry hΩ (sφ1 n)) ts.1 (ts.tendsto hΩ hu sφ1 hφ)
    have t4 : Tendsto (fun n => energy Ω β (φ n) / ∫ z in Ω, φ n z ^ 2) atTop
        (𝓝 (energyH Ω β u / ∫ z in Ω, u z ^ 2)) :=
      (t2.add (t3.const_mul β)).div t1 hpos.ne'
    refine ge_of_tendsto (EReal.tendsto_coe.2 t4) ?_
    filter_upwards [t1.eventually (lt_mem_nhds hpos)] with n hn
    exact iInf_le (fun u : {u : ℂ → ℝ // Adm Ω u} =>
      ((energy Ω β u / ∫ z in Ω, u.1 z ^ 2 : ℝ) : EReal)) ⟨φ n, sφ1 n, hn⟩

lemma area_pos (hΩ : Dom Ω) : 0 < area Ω :=
  ENNReal.toReal_pos (hΩ.isOpen.measure_pos _ hΩ.nonempty).ne' hΩ.bounded.measure_lt_top.ne

lemma EReal_mul_iInf {ι : Sort*} {a : ℝ} (ha : 0 < a) (x : ι → ℝ) :
    (a : EReal) * ⨅ i, (x i : EReal) = ⨅ i, ((a * x i : ℝ) : EReal) := by
  have a0 : (0 : EReal) ≤ a := EReal.coe_nonneg.2 ha.le
  have b0 : (0 : EReal) ≤ (a⁻¹ : ℝ) := EReal.coe_nonneg.2 (inv_nonneg.2 ha.le)
  refine le_antisymm (le_iInf fun i => ?_) ?_
  · rw [EReal.coe_mul]; exact mul_le_mul_of_nonneg_left (iInf_le _ i) a0
  · set J := ⨅ i, ((a * x i : ℝ) : EReal)
    have h : ((a⁻¹ : ℝ) : EReal) * J ≤ ⨅ i, (x i : EReal) := le_iInf fun i => by
      refine (mul_le_mul_of_nonneg_left (iInf_le _ i) b0).trans (le_of_eq ?_)
      rw [← EReal.coe_mul, inv_mul_cancel_left₀ ha.ne']
    calc J = (a : EReal) * (((a⁻¹ : ℝ) : EReal) * J) := by
          rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h a0

/-- `A · λ₁(Ω; α/L)` over `H¹(Ω)` equals the quantity `FE` over `C¹` functions. -/
theorem FH_eq_FE (hΩ : Dom Ω) (α : ℝ) : FH Ω α = FE Ω α := by
  rw [FH, lambda1_eq hΩ, EReal_mul_iInf (area_pos hΩ)]; rfl

end RobinDisc
