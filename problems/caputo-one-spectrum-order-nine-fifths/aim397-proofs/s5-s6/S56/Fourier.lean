import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic

/-!
# Convolution with a finite measure on `L²(ℝ)`

For a finite measure `μ` on `ℝ` and `u ∈ L²`, the function `x ↦ ∫ u(x+y) dμ(y)` has Fourier
transform `sym μ · 𝓕 u`, with `sym μ ξ = ∫ e^{2πi y ξ} dμ(y)`.  So an equation between two such
operators can be solved when the quotient of the symbols is bounded.
-/

open MeasureTheory Set FourierTransform ComplexInnerProductSpace

namespace AIM397.S56

/-- `L²(ℝ; ℂ)`. -/
abbrev H : Type := Lp ℂ 2 (volume : Measure ℝ)

/-! ## Operators defined by a formula -/

/-- A bounded linear operator from a pointwise formula. -/
lemma exists_clm {𝕜 α β E F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace α]
    [MeasurableSpace β] {m : Measure α} {n : Measure β} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (Φ : (α → E) → β → F) (C : NNReal)
    (hcongr : ∀ f g, f =ᵐ[m] g → Φ f =ᵐ[n] Φ g)
    (hadd : ∀ f g, Φ (f + g) =ᵐ[n] Φ f + Φ g) (hsmul : ∀ (a : 𝕜) f, Φ (a • f) =ᵐ[n] a • Φ f)
    (hmem : ∀ f : Lp E 2 m, MemLp (Φ f) 2 n)
    (hbd : ∀ f : Lp E 2 m, eLpNorm (Φ f) 2 n ≤ C * eLpNorm f 2 m) :
    ∃ A : Lp E 2 m →L[𝕜] Lp F 2 n, ∀ f, A f =ᵐ[n] Φ f := by
  let A0 : Lp E 2 m →ₗ[𝕜] Lp F 2 n :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := by
        intro f g
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _), hcongr _ _ (Lp.coeFn_add f g),
          hadd f g] with x h1 h2 h3 h4 h5 h6
        rw [h1, h4, h5, h6, Pi.add_apply, Pi.add_apply, h2, h3]
      map_smul' := by
        intro a f
        refine Lp.ext ?_
        filter_upwards [(hmem (a • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul a ((hmem f).toLp _), hcongr _ _ (Lp.coeFn_smul a f),
          hsmul a f] with x h1 h2 h4 h5 h6
        rw [h1, RingHom.id_apply, h4, h5, h6, Pi.smul_apply, Pi.smul_apply, h2] }
  refine ⟨A0.mkContinuous C fun f => ?_, fun f => (hmem f).coeFn_toLp⟩
  change ‖(hmem f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.coe_toReal C, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp f).2).ne (hbd f)

lemma exists_mul {q : ℝ → ℂ} (hq : Measurable q) (C : NNReal) (hC : ∀ x, ‖q x‖ ≤ C) :
    ∃ A : H →L[ℂ] H, ∀ f : H, A f =ᵐ[volume] fun x => q x * f x := by
  have hb : ∀ f : H, ∀ᵐ x, ‖q x * f x‖ ≤ C * ‖f x‖ := fun f => .of_forall fun x => by
    rw [norm_mul]; gcongr; exact hC x
  refine exists_clm (fun f x => q x * f x) C (fun f g h => h.mono fun x hx => ?_)
    (fun f g => .of_forall fun x => ?_) (fun a f => .of_forall fun x => ?_) (fun f => ?_)
    fun f => ?_
  · dsimp only; rw [hx]
  · simp [mul_add]
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · exact (Lp.memLp f).of_le_mul (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (hb f)
  · exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := C) (hb f) 2

/-! ## Translations -/

/-- `e^{2πi y ξ}`. -/
noncomputable def ch (y ξ : ℝ) : ℂ := Complex.exp ((2 * Real.pi * y * ξ : ℝ) * Complex.I)

lemma norm_ch (y ξ : ℝ) : ‖ch y ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma measurable_ch : Measurable fun q : ℝ × ℝ => ch q.1 q.2 := by unfold ch; fun_prop

/-- Translation `u ↦ u(· + y)`. -/
noncomputable def tr (y : ℝ) : H →L[ℂ] H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x + y)
    (measurePreserving_add_right volume y)).toContinuousLinearMap

lemma tr_ae (y : ℝ) (u : H) : tr y u =ᵐ[volume] fun x => u (x + y) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume y)

lemma fourier_tr (y : ℝ) (u : H) :
    (𝓕 (tr y u) : H) =ᵐ[volume] fun ξ => ch y ξ * (𝓕 u : H) ξ := by
  obtain ⟨E, hE⟩ := exists_mul (q := ch y) (measurable_ch.comp measurable_prodMk_left) 1
    (fun x => by rw [norm_ch]; simp)
  have key : ∀ u : H, 𝓕 (tr y u) = E (𝓕 u) := by
    intro u
    refine DenseRange.induction_on (p := fun u : H => 𝓕 (tr y u) = E (𝓕 u))
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
        ENNReal.ofNat_ne_top) u ?_ ?_
    · exact isClosed_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (tr y).continuous)
        (E.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
    · intro f
      rw [SchwartzMap.toLpCLM_apply]
      have e1 : tr y (f.toLp 2) = (f.compSubConstCLM ℂ (-y)).toLp 2 := by
        refine Lp.ext ?_
        have h2 : ∀ᵐ x : ℝ, (f.toLp 2 : H) (x + y) = f (x + y) :=
          (measurePreserving_add_right volume y).quasiMeasurePreserving.ae
            (f.coeFn_toLp 2 volume)
        filter_upwards [tr_ae y (f.toLp 2), h2,
          (f.compSubConstCLM ℂ (-y)).coeFn_toLp 2] with x h3 h4 h5
        rw [h3, h4, h5, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
      rw [e1, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
      refine Lp.ext ?_
      filter_upwards [(𝓕 (f.compSubConstCLM ℂ (-y))).coeFn_toLp 2, hE ((𝓕 f).toLp 2),
        (𝓕 f).coeFn_toLp 2] with ξ h3 h4 h5
      rw [h3, h4, h5, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
        Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        ← integral_const_mul]
      rw [← integral_add_right_eq_self (μ := volume)
        (fun v => ch y ξ * (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v)) y]
      refine integral_congr_ae (.of_forall fun v => ?_)
      dsimp only
      rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ch, ← Complex.exp_add]
      congr 2
      push_cast; ring
  rw [key u]
  exact hE _

/-! ## The operator of a finite measure -/

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- The symbol `∫ e^{2πi y ξ} dμ(y)`. -/
noncomputable def sym (μ : Measure ℝ) (ξ : ℝ) : ℂ := ∫ y, ch y ξ ∂μ

lemma measurable_sym : Measurable (sym μ) := by
  have : StronglyMeasurable fun q : ℝ × ℝ => ch q.2 q.1 :=
    (measurable_ch.comp measurable_swap).stronglyMeasurable
  exact this.integral_prod_right'.measurable

lemma norm_sym_le (ξ : ℝ) : ‖sym μ ξ‖ ≤ μ.real univ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [norm_ch]

/-- Joint integrability of `(x,y) ↦ u(x+y)` on sets of finite measure. -/
lemma integrable_shift (u : H) {s : Set ℝ} (hs : volume s < ⊤) :
    Integrable (fun q : ℝ × ℝ => u (q.1 + q.2)) ((volume.restrict s).prod μ) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => u (q.1 + q.2)) ((volume.restrict s).prod μ) :=
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_fst.add measurable_snd)).aestronglyMeasurable
  have h1 : ∀ y : ℝ, MemLp (fun x => u (x + y)) 2 (volume.restrict s) := fun y =>
    ((Lp.memLp u).comp_measurePreserving (measurePreserving_add_right volume y)).restrict s
  rw [integrable_prod_iff' hm]
  refine ⟨.of_forall fun y => (h1 y).integrable (by norm_num), ?_⟩
  have h2 : Integrable (fun x => ‖u x‖ ^ 2) := (Lp.memLp u).norm.integrable_sq
  refine (integrable_const ((volume.restrict s).real univ + ∫ x, ‖u x‖ ^ 2)).mono'
    (hm.norm.prod_swap.integral_prod_right') (.of_forall fun y => ?_)
  have h3 : Integrable (fun x => ‖u (x + y)‖ ^ 2) := h2.comp_add_right y
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  calc _ ≤ ∫ x in s, (1 + ‖u (x + y)‖ ^ 2) := by
        refine integral_mono ((h1 y).integrable (by norm_num)).norm
          ((integrable_const _).add h3.integrableOn) fun x => ?_
        dsimp only
        nlinarith [sq_nonneg (‖u (x + y)‖ - 1), norm_nonneg (u (x + y))]
    _ = (volume.restrict s).real univ + ∫ x in s, ‖u (x + y)‖ ^ 2 := by
        rw [integral_add (integrable_const _) h3.integrableOn]; simp
    _ ≤ (volume.restrict s).real univ + ∫ x, ‖u (x + y)‖ ^ 2 := by
        refine add_le_add le_rfl ?_
        exact setIntegral_le_integral h3 (.of_forall fun x => sq_nonneg ‖u (x + y)‖)
    _ = _ := by rw [integral_add_right_eq_self (fun x => ‖u x‖ ^ 2) y]

/-- For a.e. `x`, `y ↦ u(x+y)` is `μ`-integrable. -/
lemma ae_integrable_shift (u : H) : ∀ᵐ x : ℝ, Integrable (fun y => u (x + y)) μ := by
  have h : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioo (-(n : ℝ)) n), Integrable (fun y => u (x + y)) μ :=
    fun n => (integrable_shift μ u (by simp)).prod_right_ae
  have h2 : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ Ioo (-(n : ℝ)) n → Integrable (fun y => u (x + y)) μ :=
    ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_Ioo).1 (h n)
  filter_upwards [h2] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact hx n (abs_lt.1 hn)

/-- The operator with symbol `sym μ` is `u ↦ ∫ u(· + y) dμ(y)`. -/
lemma conv_ae {A : H →L[ℂ] H} (hA : ∀ f : H, A f =ᵐ[volume] fun ξ => sym μ ξ * f ξ) (u : H) :
    (𝓕⁻ (A (𝓕 u)) : H) =ᵐ[volume] fun x => ∫ y, u (x + y) ∂μ := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs h => ?_) (fun s hs h => ?_)
    fun s hs h => ?_
  · have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using h⟩
    exact ((Lp.memLp _).restrict s).integrable (by norm_num)
  · exact (integrable_shift μ u h).integral_prod_left
  · set φ : H := indicatorConstLp 2 hs h.ne (1 : ℂ) with hφ
    set g : H := 𝓕 φ
    set U : H := 𝓕 u
    have hgU : Integrable fun ξ => ⟪g ξ, U ξ⟫ := L2.integrable_inner g U
    have hswap : Integrable (fun q : ℝ × ℝ => ch q.2 q.1 * ⟪g q.1, U q.1⟫) (volume.prod μ) := by
      have h2 : Integrable (fun q : ℝ × ℝ => ⟪g q.1, U q.1⟫) (volume.prod μ) := hgU.comp_fst μ
      exact h2.bdd_mul (c := 1) (measurable_ch.comp measurable_swap).aestronglyMeasurable
        (.of_forall fun q => (norm_ch _ _).le)
    calc ∫ x in s, (𝓕⁻ (A U) : H) x = ⟪φ, (𝓕⁻ (A U) : H)⟫ :=
          (L2.inner_indicatorConstLp_one hs h.ne _).symm
      _ = ⟪g, A U⟫ := by
          rw [← Lp.inner_fourier_eq, fourier_fourierInv_eq]
      _ = ∫ ξ, ∫ y, ch y ξ * ⟪g ξ, U ξ⟫ ∂μ := by
          rw [L2.inner_def]
          refine integral_congr_ae ((hA U).mono fun ξ hξ => ?_)
          dsimp only
          rw [hξ, integral_mul_const, ← sym]
          exact inner_smul_right _ _ _
      _ = ∫ y, ∫ ξ, ch y ξ * ⟪g ξ, U ξ⟫ ∂volume ∂μ :=
          integral_integral_swap (f := fun ξ y => ch y ξ * ⟪g ξ, U ξ⟫) hswap
      _ = ∫ y, ∫ x in s, u (x + y) ∂volume ∂μ := by
          refine integral_congr_ae (.of_forall fun y => ?_)
          dsimp only
          have e1 : ∫ ξ, ch y ξ * ⟪g ξ, U ξ⟫ = ⟪g, (𝓕 (tr y u) : H)⟫ := by
            rw [L2.inner_def]
            refine integral_congr_ae ((fourier_tr y u).mono fun ξ hξ => ?_)
            dsimp only
            rw [hξ]
            exact (inner_smul_right _ _ _).symm
          rw [e1, Lp.inner_fourier_eq, L2.inner_indicatorConstLp_one hs h.ne]
          exact integral_congr_ae (ae_restrict_of_ae (tr_ae y u))
      _ = _ := (integral_integral_swap (f := fun x y => u (x + y)) (integrable_shift μ u h)).symm

/-- **Solving a convolution equation**: if `|sym ν| ≤ C |sym μ|` and `sym μ ≠ 0`, there is a
bounded `R` on `L²(ℝ)` with `∫ (R f)(· + y) dμ(y) = ∫ f(· + y) dν(y)`. -/
theorem exists_solve (ν : Measure ℝ) [IsFiniteMeasure ν] (C : NNReal)
    (hC : ∀ ξ, ‖sym ν ξ‖ ≤ C * ‖sym μ ξ‖) (h0 : ∀ ξ, sym μ ξ ≠ 0) :
    ∃ R : H →L[ℂ] H, ∀ f : H, ∀ᵐ x, ∫ y, (R f) (x + y) ∂μ = ∫ y, f (x + y) ∂ν := by
  obtain ⟨A, hA⟩ := exists_mul (measurable_sym μ) ⟨_, measureReal_nonneg⟩ (norm_sym_le μ)
  obtain ⟨B, hB⟩ := exists_mul (measurable_sym ν) ⟨_, measureReal_nonneg⟩ (norm_sym_le ν)
  obtain ⟨Q, hQ⟩ := exists_mul (q := fun ξ => sym ν ξ / sym μ ξ)
    ((measurable_sym ν).div (measurable_sym μ)) C (fun ξ => by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 ξ))]; exact hC ξ)
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ)
  let R : H →L[ℂ] H := (F.symm.toContinuousLinearEquiv : H →L[ℂ] H).comp
    (Q.comp (F.toContinuousLinearEquiv : H →L[ℂ] H))
  refine ⟨R, fun f => ?_⟩
  have e1 : (𝓕 (R f) : H) = Q (𝓕 f) := F.apply_symm_apply _
  have e2 : A (𝓕 (R f)) = B (𝓕 f) := by
    rw [e1]
    refine Lp.ext ?_
    filter_upwards [hA (Q (𝓕 f)), hB (𝓕 f), hQ (𝓕 f)] with ξ h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, mul_div_cancel₀ _ (h0 ξ)]
  filter_upwards [conv_ae μ hA (R f), conv_ae ν hB f] with x h1 h2
  rw [← h1, ← h2, e2]

end AIM397.S56
