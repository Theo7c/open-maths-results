import Mathlib

/-!
# A half-line convolution estimate

NOT CERTIFIED.  General facts, nothing specific to AIM 397.  `H` lives on `(0,∞)` and solves
`ℓ0 H(x) + ∫_0^∞ m(y) H(x+y) dy = 0` for `x > 0`.  If the symbol `ℓ0 + ∫ m(y) e^{2πi y ξ} dy` has no
real zero, then `‖H‖₂` is controlled by the `L²` norm of `z ↦ ∫_0^∞ m(t+z) H(t) dt` (`half_line`).
The kernel `m(t+z)` is Hilbert-Schmidt, so orthonormal families of solutions have bounded size
(`card_le`).
-/

open MeasureTheory Set Filter Topology ENNReal FourierTransform

namespace AIM397.BridgeS4

/-! ## Plancherel for `L¹ ∩ L²` -/

/-- The `L²` Fourier transform is given by the integral on `L¹ ∩ L²`. -/
lemma fourier_toLp_ae {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕 (h2.toLp f) : Lp (α := ℝ) ℂ 2) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgs => ?_
  set φ : SchwartzMap ℝ ℂ := (hgs.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg) with hφ
  have hφe : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have e := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e
  have e2 : ∫ x, (𝓕 φ) x • (h2.toLp f : ℝ → ℂ) x = ∫ x, (𝓕 (φ : ℝ → ℂ)) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]; rfl
  have e3 : ∫ x, (𝓕 (φ : ℝ → ℂ)) x • f x = ∫ x, φ x • (𝓕 f) x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)) Real.continuous_fourierChar
      (by exact continuous_inner) φ.integrable h1
    rw [flip_innerₗ] at this
    exact this
  have e4 := e.symm.trans (e2.trans e3)
  simpa only [hφe, Complex.real_smul, smul_eq_mul] using e4

lemma norm_toLp_sq {f : ℝ → ℂ} (h2 : MemLp f 2) : ‖h2.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) (h2.toLp f) (h2.toLp f)
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : ∫ x, inner ℂ ((h2.toLp f : ℝ → ℂ) x) ((h2.toLp f : ℝ → ℂ) x) =
      ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h' : ((‖h2.toLp f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← e, ← h]; push_cast; rfl
  exact Complex.ofReal_injective h'

/-- Comparison of `L²` norms through the Fourier transform. -/
lemma plancherel_le {f g : ℝ → ℂ} (f1 : Integrable f) (f2 : MemLp f 2) (g1 : Integrable g)
    (g2 : MemLp g 2) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ ξ, κ * ‖𝓕 f ξ‖ ≤ ‖𝓕 g ξ‖) :
    κ ^ 2 * ∫ x, ‖f x‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 := by
  have key : ‖(κ : ℂ) • 𝓕 (f2.toLp f)‖ ≤ ‖𝓕 (g2.toLp g)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [fourier_toLp_ae f1 f2, fourier_toLp_ae g1 g2,
      Lp.coeFn_smul (κ : ℂ) (𝓕 (f2.toLp f))] with x h1 h2 h3
    rw [h3, Pi.smul_apply, h1, h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg hκ]
    exact h x
  rw [norm_smul, Lp.norm_fourier_eq, Lp.norm_fourier_eq, Complex.norm_real,
    Real.norm_of_nonneg hκ] at key
  rw [← norm_toLp_sq f2, ← norm_toLp_sq g2, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) key 2

/-! ## Exponentially bounded functions on `(0,∞)` -/

/-- Measurable, zero on `(-∞,0]`, and `O(e^{-εt})`. -/
structure ExpBd (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  supp : ∀ t ≤ 0, f t = 0
  bound : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ t, 0 < t → |f t| ≤ C * Real.exp (-(ε * t))

lemma ExpBd.bound' {f : ℝ → ℝ} (h : ExpBd f) : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧
    ∀ t, |f t| ≤ (Ioi (0 : ℝ)).indicator (fun t => C * Real.exp (-(ε * t))) t := by
  obtain ⟨C, ε, hC, hε, hb⟩ := h.bound
  refine ⟨C, ε, hC, hε, fun t => ?_⟩
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.2 ht)]; exact hb t ht
  · rw [indicator_of_notMem (by simpa using ht), h.supp t (not_lt.1 ht), abs_zero]

lemma exp_integrable {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C * Real.exp (-(ε * t))) (Ioi 0) := by
  have := (integrableOn_exp_mul_Ioi (a := -ε) (by linarith) 0).const_mul C
  simp only [neg_mul] at this
  exact this

lemma ExpBd.integrable {f : ℝ → ℝ} (h : ExpBd f) : Integrable f := by
  obtain ⟨C, ε, hC, hε, hb⟩ := h.bound'
  exact Integrable.mono' ((integrable_indicator_iff measurableSet_Ioi).2 (exp_integrable hε C))
    h.meas.aestronglyMeasurable (.of_forall hb)

lemma ExpBd.bdd {f : ℝ → ℝ} (h : ExpBd f) : ∃ C, 0 ≤ C ∧ ∀ t, |f t| ≤ C := by
  obtain ⟨C, ε, hC, hε, hb⟩ := h.bound'
  refine ⟨C, hC, fun t => (hb t).trans ?_⟩
  refine indicator_le' (fun t (ht : 0 < t) => ?_) (fun _ _ => hC) t
  exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by nlinarith [mul_pos hε ht]))

lemma memLp_two_of_bdd {f : ℝ → ℂ} (h1 : Integrable f) {C : ℝ} (hb : ∀ t, ‖f t‖ ≤ C) :
    MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm h1.1]
  refine Integrable.mono' (h1.norm.const_mul C) (h1.1.norm.pow 2) (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

/-! ## The symbol -/

section HalfLine

variable {m : ℝ → ℝ} (hm : ExpBd m) {l0 : ℝ}

/-- `ℓ0 + ∫_0^∞ m(y) e^{2πi y ξ} dy`. -/
noncomputable def symb (l0 : ℝ) (m : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  (l0 : ℂ) + ∫ y in Ioi (0 : ℝ), (m y : ℂ) * Complex.exp (((2 * Real.pi * y * ξ : ℝ) : ℂ) * Complex.I)

/-- `m(-y)`, complex valued. -/
noncomputable def refl (m : ℝ → ℝ) (y : ℝ) : ℂ := (m (-y) : ℂ)

include hm

lemma refl_integrable : Integrable (refl m) := (hm.integrable.comp_neg).ofReal

lemma symb_eq (ξ : ℝ) : symb l0 m ξ = l0 + 𝓕 (refl m) ξ := by
  rw [symb, Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self (fun v : ℝ => Complex.exp _ • refl m v)]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [refl, neg_neg, smul_eq_mul]
  by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.2 hy), mul_comm]
    congr 3; push_cast; ring
  · rw [indicator_of_notMem (by simpa using hy), hm.supp y (not_lt.1 hy)]; simp

lemma symb_lower (hl : l0 ≠ 0) (hS : ∀ ξ, symb l0 m ξ ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ξ, κ ≤ ‖symb l0 m ξ‖ := by
  have hcont : Continuous (symb l0 m) := by
    have : Continuous (𝓕 (refl m)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) (refl_integrable hm)
    rw [show symb l0 m = fun ξ => (l0 : ℂ) + 𝓕 (refl m) ξ from funext (symb_eq hm)]
    fun_prop
  have hlim : Tendsto (fun ξ => ‖symb l0 m ξ‖) (cocompact ℝ) (𝓝 |l0|) := by
    have h := ((Real.zero_at_infty_fourier (refl m)).const_add (l0 : ℂ)).norm
    simp only [add_zero, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.congr fun ξ => by rw [symb_eq hm]
  have h0 : |l0| / 2 < |l0| := by linarith [abs_pos.2 hl]
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (hlim.eventually (lt_mem_nhds h0))
  have hout : ∀ ξ ∉ K, |l0| / 2 < ‖symb l0 m ξ‖ := fun ξ hξ => hKs hξ
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨|l0| / 2, by positivity, fun ξ => (hout ξ (notMem_empty _)).le⟩
  · obtain ⟨ξ0, -, hmin⟩ := hK.exists_isMinOn hne hcont.norm.continuousOn
    refine ⟨min (|l0| / 2) ‖symb l0 m ξ0‖, lt_min (by positivity) (norm_pos_iff.2 (hS ξ0)),
      fun ξ => ?_⟩
    by_cases hξ : ξ ∈ K
    · exact (min_le_right _ _).trans (hmin hξ)
    · exact (min_le_left _ _).trans (hout ξ hξ).le

/-! ## The estimate -/

omit hm in
/-- `x ↦ ∫_0^∞ m(y) H(x+y) dy`. -/
noncomputable def fwd (m H : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), m y * H (x + y)

omit hm in
/-- `z ↦ ∫_0^∞ m(t+z) H(t) dt`. -/
noncomputable def hankel (m H : ℝ → ℝ) (z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), m (t + z) * H t

lemma fwd_eq_conv {H : ℝ → ℝ} (x : ℝ) :
    convolution (refl m) (fun t => (H t : ℂ)) (ContinuousLinearMap.mul ℂ ℂ) volume x =
      (fwd m H x : ℂ) := by
  rw [convolution, fwd, ← integral_complex_ofReal, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [refl, neg_neg, sub_neg_eq_add, ContinuousLinearMap.mul_apply']
  by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.2 hy)]; push_cast; rfl
  · rw [indicator_of_notMem (by simpa using hy), hm.supp y (not_lt.1 hy)]; simp

lemma fwd_neg {H : ℝ → ℝ} (hH : ExpBd H) (z : ℝ) : fwd m H (-z) = hankel m H z := by
  have e1 : fwd m H (-z) = ∫ y, m y * H (-z + y) := by
    rw [fwd, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : 0 < y
    · rw [indicator_of_mem (mem_Ioi.2 hy)]
    · rw [indicator_of_notMem (by simpa using hy)]; simp only [hm.supp y (not_lt.1 hy), zero_mul]
  have e2 : hankel m H z = ∫ t, m (t + z) * H t := by
    rw [hankel, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : 0 < y
    · rw [indicator_of_mem (mem_Ioi.2 hy)]
    · rw [indicator_of_notMem (by simpa using hy)]; simp only [hH.supp y (not_lt.1 hy), mul_zero]
  rw [e1, e2, ← integral_add_right_eq_self (fun y => m y * H (-z + y)) z]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp

/-- The main estimate. -/
theorem half_line (hl : l0 ≠ 0) (hS : ∀ ξ, symb l0 m ξ ≠ 0) : ∃ κ : ℝ, 0 < κ ∧
    ∀ H : ℝ → ℝ, ExpBd H → (∀ x, 0 < x → l0 * H x + fwd m H x = 0) →
      IntegrableOn (fun z => hankel m H z ^ 2) (Ioi 0) ∧
        κ * ∫ t in Ioi (0 : ℝ), H t ^ 2 ≤ ∫ z in Ioi (0 : ℝ), hankel m H z ^ 2 := by
  obtain ⟨κ, hκ, hlow⟩ := symb_lower hm hl hS
  refine ⟨κ ^ 2, by positivity, fun H hH heq => ?_⟩
  set F : ℝ → ℂ := fun t => (H t : ℂ) with hF
  have F1 : Integrable F := hH.integrable.ofReal
  obtain ⟨B, hB0, hB⟩ := hH.bdd
  have F2 : MemLp F 2 := memLp_two_of_bdd F1 (C := B) fun t => by
    rw [hF, Complex.norm_real]; exact hB t
  set V : ℝ → ℂ := convolution (refl m) F (ContinuousLinearMap.mul ℂ ℂ) volume with hV
  have V1 : Integrable V := (refl_integrable hm).integrable_convolution _ F1
  set G : ℝ → ℂ := fun x => (l0 : ℂ) * F x + V x with hG
  have G1 : Integrable G := (F1.const_mul _).add V1
  have hGr : ∀ x, G x = ((l0 * H x + fwd m H x : ℝ) : ℂ) := fun x => by
    simp only [hG, hV, hF]; rw [fwd_eq_conv hm]; push_cast; rfl
  have hfb : ∀ x, |fwd m H x| ≤ (∫ y in Ioi (0 : ℝ), |m y|) * B := fun x => by
    rw [← integral_mul_const, ← Real.norm_eq_abs, fwd]
    refine norm_integral_le_of_norm_le (hm.integrable.abs.integrableOn.mul_const _)
      (.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have G2 : MemLp G 2 := memLp_two_of_bdd G1 (C := |l0| * B + (∫ y in Ioi (0 : ℝ), |m y|) * B)
    fun x => by
      rw [hGr, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hfb x))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  have hft : ∀ ξ, 𝓕 G ξ = symb l0 m ξ * 𝓕 F ξ := fun ξ => by
    have h1 : 𝓕 V ξ = 𝓕 (refl m) ξ * 𝓕 F ξ :=
      Real.fourier_mul_convolution_eq (refl_integrable hm) F1 ξ
    rw [symb_eq hm, add_mul, ← h1]
    simp only [Real.fourier_real_eq_integral_exp_smul, hG]
    have i1 : ∀ {f : ℝ → ℂ}, Integrable f → Integrable fun v : ℝ =>
        Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • f v := fun {f} hf => by
      refine hf.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun v => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    simp only [smul_add]
    rw [integral_add (i1 (F1.const_mul _)) (i1 V1), ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [smul_eq_mul]; ring
  have key := plancherel_le F1 F2 G1 G2 hκ.le fun ξ => by
    rw [hft, norm_mul]; exact mul_le_mul_of_nonneg_right (hlow ξ) (norm_nonneg _)
  have eF : ∫ x, ‖F x‖ ^ 2 = ∫ t in Ioi (0 : ℝ), H t ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : 0 < y
    · rw [indicator_of_mem (mem_Ioi.2 hy)]; simp [hF]
    · rw [indicator_of_notMem (by simpa using hy)]; simp [hF, hH.supp y (not_lt.1 hy)]
  have hsq : Integrable fun x => ‖G x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm G1.1).1 G2
  have hpt : ∀ᵐ z : ℝ, ‖G (-z)‖ ^ 2 = (Ioi (0 : ℝ)).indicator (fun z => hankel m H z ^ 2) z := by
    have hne : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · rw [indicator_of_notMem (by simpa using h.le), hGr, heq (-z) (by linarith)]; simp
    · rw [indicator_of_mem (mem_Ioi.2 h), hGr, hH.supp (-z) (by linarith), fwd_neg hm hH z]
      simp
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi]
    exact hsq.comp_neg.congr hpt
  · rw [← integral_indicator (f := fun z => hankel m H z ^ 2) measurableSet_Ioi,
      ← integral_congr_ae hpt, integral_neg_eq_self (fun z => ‖G z‖ ^ 2), ← eF]
    exact key

/-! ## Orthonormal families of solutions -/

/-- An orthonormal family of solutions has bounded size. -/
theorem card_le (hl : l0 ≠ 0) (hS : ∀ ξ, symb l0 m ξ ≠ 0) : ∃ N : ℕ, ∀ (n : ℕ)
    (H : Fin n → ℝ → ℝ) (e : Fin n → Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))),
      (∀ i, ExpBd (H i)) → (∀ i x, 0 < x → l0 * H i x + fwd m (H i) x = 0) →
      (∀ i, e i =ᵐ[volume.restrict (Ioi (0 : ℝ))] H i) → Orthonormal ℝ e → n ≤ N := by
  obtain ⟨κ, hκ, hest⟩ := half_line hm hl hS
  obtain ⟨C, ε, hC, hε, hb⟩ := hm.bound
  set K : ℝ := ∫ z in Ioi (0 : ℝ), C ^ 2 / (2 * ε) * Real.exp (-(2 * ε * z)) with hK
  have hexp : ∀ z : ℝ, ∫ t in Ioi (0 : ℝ), (C * Real.exp (-(ε * z))) ^ 2 *
      Real.exp (-(2 * ε * t)) = C ^ 2 / (2 * ε) * Real.exp (-(2 * ε * z)) := fun z => by
    have h := integral_exp_mul_Ioi (a := -(2 * ε)) (by linarith) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at h
    rw [integral_const_mul, h, mul_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * -(ε * z) = -(2 * ε * z) := by push_cast; ring
    rw [this]; field_simp
  -- the vectors `M_z(t) = m(t+z)`
  have hMb : ∀ z, 0 < z → ∀ t, 0 < t → m (t + z) ^ 2 ≤
      (C * Real.exp (-(ε * z))) ^ 2 * Real.exp (-(2 * ε * t)) := fun z hz t ht => by
    have h1 := hb (t + z) (by linarith)
    have h2 : (C * Real.exp (-(ε * z))) ^ 2 * Real.exp (-(2 * ε * t)) =
        (C * Real.exp (-(ε * (t + z)))) ^ 2 := by
      have : Real.exp (-(2 * ε * t)) = Real.exp (-(ε * t)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [this, ← mul_pow, mul_assoc, ← Real.exp_add]; congr 3; ring
    rw [h2, ← sq_abs (m _)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hMm : ∀ z, Measurable fun t => m (t + z) := fun z =>
    hm.meas.comp (measurable_id.add_const z)
  have hMi : ∀ z, 0 < z → IntegrableOn (fun t => m (t + z) ^ 2) (Ioi 0) := fun z hz => by
    refine Integrable.mono' (exp_integrable (by linarith : 0 < 2 * ε)
      ((C * Real.exp (-(ε * z))) ^ 2)) ((hMm z).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hMb z hz t ht
  have hML : ∀ z, 0 < z → MemLp (fun t => m (t + z)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    fun z hz => (memLp_two_iff_integrable_sq (hMm z).aestronglyMeasurable).2 (hMi z hz)
  have hMn : ∀ z (hz : 0 < z), ‖(hML z hz).toLp _‖ ^ 2 ≤
      C ^ 2 / (2 * ε) * Real.exp (-(2 * ε * z)) := fun z hz => by
    have e1 : ‖(hML z hz).toLp _‖ ^ 2 = ∫ t in Ioi (0 : ℝ), m (t + z) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hML z hz).coeFn_toLp] with t ht
      rw [ht]; simp [sq]
    rw [e1, ← hexp z]
    exact setIntegral_mono_on (hMi z hz) (exp_integrable (by linarith : 0 < 2 * ε) _)
      measurableSet_Ioi fun t ht => hMb z hz t ht
  refine ⟨⌈K / κ⌉₊, fun n H e hH heq hae hon => ?_⟩
  have hinner : ∀ z (hz : 0 < z) i, inner ℝ (e i) ((hML z hz).toLp _) = hankel m (H i) z := by
    intro z hz i
    rw [MeasureTheory.L2.inner_def, hankel]
    refine integral_congr_ae ?_
    filter_upwards [(hML z hz).coeFn_toLp, hae i] with t h1 h2
    rw [h1, h2]; simp
  have hnorm : ∀ i, ∫ t in Ioi (0 : ℝ), H i t ^ 2 = 1 := by
    intro i
    have h := hon.1 i
    have h2 : ‖e i‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [← h2, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae i] with t h2
    rw [h2]; simp [sq]
  have hsum : κ * n ≤ K := by
    calc κ * n = ∑ i : Fin n, κ * ∫ t in Ioi (0 : ℝ), H i t ^ 2 := by
          simp only [hnorm]; simp [mul_comm]
      _ ≤ ∑ i : Fin n, ∫ z in Ioi (0 : ℝ), hankel m (H i) z ^ 2 :=
          Finset.sum_le_sum fun i _ => (hest (H i) (hH i) (heq i)).2
      _ = ∫ z in Ioi (0 : ℝ), ∑ i : Fin n, hankel m (H i) z ^ 2 :=
          (integral_finsetSum _ fun i _ => (hest (H i) (hH i) (heq i)).1).symm
      _ ≤ K := by
          refine setIntegral_mono_on (integrable_finsetSum _ fun i _ =>
            (hest (H i) (hH i) (heq i)).1) (exp_integrable (by linarith : 0 < 2 * ε) _)
            measurableSet_Ioi fun z hz => ?_
          refine le_trans (le_of_eq ?_) ((hon.sum_inner_products_le
            ((hML z hz).toLp _) (s := Finset.univ)).trans (hMn z hz))
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hinner z hz i, Real.norm_eq_abs, sq_abs]
  have : (n : ℝ) ≤ K / κ := by rw [le_div_iff₀ hκ]; linarith
  exact_mod_cast this.trans (Nat.le_ceil _)

end HalfLine

end AIM397.BridgeS4
