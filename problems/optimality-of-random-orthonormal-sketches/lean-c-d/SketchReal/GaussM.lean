import SketchReal.Mat
import SketchReal.Expect

/-! Copied from `SKETCH/Gauss2` and `SKETCH/Gauss3` (Theo7c/open-maths-results, Apache 2.0).
`E tr(Q (M* M)⁻¹ Q*) ≥ q p / (m - p - α)` for independent Gaussian matrices. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal RealInnerProductSpace ComplexOrder

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Law of `p` independent Gaussian columns. -/
noncomputable def gam (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (p : ℕ) :
    Measure (Fin p → EuclideanSpace 𝕜 ι) := Measure.pi fun _ => stdGaussian (EuclideanSpace 𝕜 ι)

instance (p : ℕ) : IsProbabilityMeasure (gam 𝕜 ι p) := by unfold gam; infer_instance

/-- The matrix with the given columns. -/
def col {p : ℕ} (h : Fin p → EuclideanSpace 𝕜 ι) : Matrix ι (Fin p) 𝕜 := Matrix.of fun i j => h j i

@[fun_prop]
theorem col_meas {p : ℕ} : Measurable (col : (Fin p → EuclideanSpace 𝕜 ι) → Matrix ι (Fin p) 𝕜) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [col, of_apply]
  fun_prop

theorem gam_unitary {p : ℕ} (A : Matrix ι ι 𝕜) (h : A * Aᴴ = 1) :
    MeasurePreserving (fun h : Fin p → EuclideanSpace 𝕜 ι => fun j => app A (h j))
      (gam 𝕜 ι p) (gam 𝕜 ι p) :=
  measurePreserving_pi _ _ fun _ => ⟨(app A).continuous.measurable, std_matrix A h⟩

theorem col_app {p : ℕ} (A : Matrix κ ι 𝕜) (h : Fin p → EuclideanSpace 𝕜 ι) :
    col (fun j => app A (h j)) = A * col h := by
  ext i j; simp [col, app_apply, mul_apply, mulVec, dotProduct]

/-- `|∑ x_j w_j|²` has mean `d ‖w‖²`. -/
theorem std_functional (w : κ → 𝕜) :
    ∫⁻ x, ENNReal.ofReal (‖∑ j, x j * w j‖ ^ 2) ∂(stdGaussian (EuclideanSpace 𝕜 κ)) =
      finrank ℝ 𝕜 * ENNReal.ofReal (∑ j, ‖w j‖ ^ 2) := by
  set s := ∑ j, ‖w j‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  rcases hs0.eq_or_lt with h0 | hpos
  · have : ∀ j, w j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖w j‖)).1 (hs ▸ h0.symm) j
        (Finset.mem_univ j)
      simpa using this
    simp [this, ← h0]
  · let A : Matrix (Fin 1) κ 𝕜 := Matrix.of fun _ j => ((√s)⁻¹ : ℝ) * w j
    have hA : A * Aᴴ = 1 := by
      ext a b
      have : ∑ j, (((√s)⁻¹ : ℝ) * w j : 𝕜) * star (((√s)⁻¹ : ℝ) * w j : 𝕜) = 1 := by
        have : ∀ j, (((√s)⁻¹ : ℝ) * w j : 𝕜) * star (((√s)⁻¹ : ℝ) * w j : 𝕜) =
            ((s⁻¹ * ‖w j‖ ^ 2 : ℝ) : 𝕜) := fun j => by
          rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs,
            inv_pow, Real.sq_sqrt hs0]
        simp_rw [this]
        rw [← RCLike.ofReal_sum, ← Finset.mul_sum, ← hs, inv_mul_cancel₀ hpos.ne', RCLike.ofReal_one]
      rw [Subsingleton.elim a b, one_apply_eq, mul_apply]
      exact this
    have h1 := std_sq (E := EuclideanSpace 𝕜 (Fin 1))
    rw [← std_matrix A hA, lintegral_map (by fun_prop) (app A).continuous.measurable,
      finrank_eu] at h1
    have h2 : ∀ x : EuclideanSpace 𝕜 κ, ENNReal.ofReal (‖∑ j, x j * w j‖ ^ 2) =
        ENNReal.ofReal s * ENNReal.ofReal (‖app A x‖ ^ 2) := by
      intro x
      rw [← ENNReal.ofReal_mul hs0]
      congr 1
      have : ∑ j, A 0 j * x j = ((√s)⁻¹ : ℝ) * ∑ j, x j * w j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp only [A, of_apply]; ring
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, app_apply]
      change _ = s * ‖∑ j, A 0 j * x j‖ ^ 2
      rw [this, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, inv_pow, Real.sq_sqrt hs0]
      field_simp
    simp_rw [h2]
    rw [lintegral_const_mul _ (by fun_prop), h1]
    simp [mul_comm]

/-- `E ‖T W‖² = |ι| d ‖W‖²` for a Gaussian matrix `T`. -/
theorem gam_mul {p : ℕ} (W : Matrix (Fin p) κ 𝕜) :
    ∫⁻ t, ENNReal.ofReal (frobSq (col t * W)) ∂(gam 𝕜 ι p) =
      ENNReal.ofReal (Fintype.card ι * finrank ℝ 𝕜 * frobSq W) := by
  have hrow : ∀ i : ι, MeasurePreserving
      (fun t : Fin p → EuclideanSpace 𝕜 ι => (toLp 2 (fun j => t j i) : EuclideanSpace 𝕜 (Fin p)))
      (gam 𝕜 ι p) (stdGaussian (EuclideanSpace 𝕜 (Fin p))) := by
    intro i
    have h1 : MeasurePreserving (fun x : EuclideanSpace 𝕜 ι => x i)
        (stdGaussian (EuclideanSpace 𝕜 ι)) (stdGaussian 𝕜) := by
      refine ⟨by fun_prop, ?_⟩
      refine std_map_coiso ((EuclideanSpace.proj (𝕜 := 𝕜) i).restrictScalars ℝ)
        (fun c => EuclideanSpace.single i c) (fun x t => ?_) (fun t => by simp)
      rw [real_inner_eq]
      simp [real_inner_eq_re_inner 𝕜, RCLike.inner_apply]
    have h2 := measurePreserving_pi (fun _ : Fin p => stdGaussian (EuclideanSpace 𝕜 ι))
      (fun _ => stdGaussian 𝕜) (fun _ => h1)
    exact (MeasurePreserving.mk (by fun_prop) (std_pi (E := fun _ : Fin p => 𝕜))).comp h2
  simp only [frobSq]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  have hm : ∀ i k, Measurable fun t : Fin p → EuclideanSpace 𝕜 ι =>
      ENNReal.ofReal (‖(col t * W) i k‖ ^ 2) := fun i k => by
    simp only [mul_apply, col, of_apply]; fun_prop
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun k _ => hm i k]
  simp_rw [lintegral_finsetSum _ fun k _ => hm _ k]
  have : ∀ i k, ∫⁻ t, ENNReal.ofReal (‖(col t * W) i k‖ ^ 2) ∂(gam 𝕜 ι p) =
      finrank ℝ 𝕜 * ENNReal.ofReal (∑ j, ‖W j k‖ ^ 2) := by
    intro i k
    rw [← std_functional]
    exact (hrow i).lintegral_comp (f := fun x : EuclideanSpace 𝕜 (Fin p) =>
      ENNReal.ofReal (‖∑ j, x j * W j k‖ ^ 2)) (by fun_prop)
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
    fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _, Finset.sum_comm, nsmul_eq_mul, mul_assoc,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp

theorem gram_unit_iff (H : Matrix ι κ 𝕜) :
    IsUnit (Hᴴ * H).det ↔ ∀ v, H *ᵥ v = 0 → v = 0 := by
  have h1 := ker_mulVecLin_conjTranspose_mul_self H
  rw [isUnit_iff_ne_zero]
  constructor
  · intro h v hv
    by_contra hv0
    refine h (exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩)
    have : v ∈ LinearMap.ker (Hᴴ * H).mulVecLin := h1 ▸ (show v ∈ LinearMap.ker H.mulVecLin from hv)
    exact this
  · intro h h0
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have : v ∈ LinearMap.ker H.mulVecLin := h1 ▸ (show v ∈ LinearMap.ker (Hᴴ * H).mulVecLin from hv)
    exact hv0 (h v this)

theorem col_insert {p : ℕ} (j : Fin (p + 1)) (x : EuclideanSpace 𝕜 ι)
    (h : Fin p → EuclideanSpace 𝕜 ι) (v : Fin (p + 1) → 𝕜) :
    col (j.insertNth x h : Fin (p + 1) → EuclideanSpace 𝕜 ι) *ᵥ v =
      v j • ofLp x + col h *ᵥ (fun i => v (j.succAbove i)) := by
  ext i
  simp [mulVec, dotProduct, col, Fin.sum_univ_succAbove _ j, mul_comm]

/-- Conditioning on all columns but one. -/
theorem split_col {p : ℕ} (j : Fin (p + 1)) (φ : (Fin (p + 1) → EuclideanSpace 𝕜 ι) → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ h, φ h ∂(gam 𝕜 ι (p + 1)) =
      ∫⁻ h, ∫⁻ x, φ (j.insertNth x h) ∂(stdGaussian (EuclideanSpace 𝕜 ι)) ∂(gam 𝕜 ι p) := by
  have h1 := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (p + 1) => stdGaussian (EuclideanSpace 𝕜 ι)) j).symm
  unfold gam
  rw [← h1.lintegral_comp hφ, lintegral_prod_symm (fun z => φ _) (hφ.comp h1.measurable).aemeasurable]
  rfl

theorem insert_indep {p : ℕ} (hp : p < Fintype.card ι) (j : Fin (p + 1))
    (h : Fin p → EuclideanSpace 𝕜 ι) (hh : IsUnit ((col h)ᴴ * col h).det) :
    ∀ᵐ x ∂(stdGaussian (EuclideanSpace 𝕜 ι)),
      IsUnit ((col (j.insertNth x h : Fin (p + 1) → EuclideanSpace 𝕜 ι))ᴴ *
        col (j.insertNth x h : Fin (p + 1) → EuclideanSpace 𝕜 ι)).det := by
  obtain ⟨C, hC, hCH⟩ := exists_compl (p := 1) (col h) (by omega)
  let u : EuclideanSpace 𝕜 ι := toLp 2 (fun i => C i 0)
  have hu : ‖u‖ = 1 := ((orth_cols C).1 hC).1 0
  filter_upwards [std_inner_ne hu] with x hx
  rw [gram_unit_iff] at hh ⊢
  intro v hv
  rw [col_insert] at hv
  have h1 : (Cᴴ *ᵥ (v j • ofLp x + col h *ᵥ fun i => v (j.succAbove i))) 0 = 0 := by rw [hv]; simp
  rw [mulVec_add, mulVec_mulVec, hCH, zero_mulVec, add_zero, mulVec_smul, Pi.smul_apply,
    smul_eq_mul, mul_eq_zero] at h1
  have h2 : (Cᴴ *ᵥ ofLp x) 0 ≠ 0 := by
    intro h0
    apply hx
    rw [real_inner_comm, real_inner_eq]
    have : ofLp x ⬝ᵥ star (ofLp u) = (Cᴴ *ᵥ ofLp x) 0 := by
      simp [u, dotProduct, mulVec, mul_comm]
    rw [this, h0, map_zero]
  have h3 := h1.resolve_right h2
  rw [h3, zero_smul, zero_add] at hv
  have h4 := hh _ hv
  funext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · exact h3
  · exact congrFun h4 k

theorem ae_indep : ∀ {p : ℕ}, p ≤ Fintype.card ι →
    ∀ᵐ h ∂(gam 𝕜 ι p), IsUnit ((col h)ᴴ * col h).det
  | 0, _ => ae_of_all _ fun h => by simp
  | p + 1, hp => by
    classical
    have ih : ∀ᵐ h ∂(gam 𝕜 ι p), IsUnit ((col h)ᴴ * col h).det := ae_indep (by omega)
    let S : Set (Fin (p + 1) → EuclideanSpace 𝕜 ι) := {h | ((col h)ᴴ * col h).det = 0}
    have hS : MeasurableSet S :=
      meas_det (meas_mul (meas_star col_meas) col_meas) (measurableSet_singleton (0 : 𝕜))
    have h0 : ∫⁻ h, S.indicator 1 h ∂(gam 𝕜 ι (p + 1)) = 0 := by
      rw [split_col 0 _ (measurable_one.indicator hS)]
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      filter_upwards [ih] with h hh
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      filter_upwards [insert_indep (by omega) 0 h hh] with x hx
      have hx2 : Fin.insertNth 0 x h ∉ S := fun hm => (isUnit_iff_ne_zero.1 hx) hm
      simp only [Set.indicator_of_notMem hx2]
    rw [lintegral_indicator_one hS] at h0
    rw [ae_iff]
    refine measure_mono_null (fun h hh => ?_) h0
    change _ = 0
    simpa [isUnit_iff_ne_zero] using hh

theorem inv_diag (H : Matrix ι κ 𝕜) (hH : IsUnit (Hᴴ * H).det) (j : κ) (v : κ → 𝕜) (hv : v j = 1) :
    1 / ‖(toLp 2 (H *ᵥ v) : EuclideanSpace 𝕜 ι)‖ ^ 2 ≤ RCLike.re ((Hᴴ * H)⁻¹ j j) := by
  let e : EuclideanSpace 𝕜 κ := EuclideanSpace.single j 1
  let k : EuclideanSpace 𝕜 κ := app (Hᴴ * H)⁻¹ e
  let w : EuclideanSpace 𝕜 κ := toLp 2 v
  have hk : app (Hᴴ * H) k = e := by rw [app_app, mul_nonsing_inv _ hH, app_one]
  have key : ∀ y : EuclideanSpace 𝕜 κ, ⟪app H k, app H y⟫ = RCLike.re (y j) := by
    intro y
    rw [real_inner_comm, inner_app, app_app, hk, real_inner_eq]
    simp [e, dotProduct]
  have h1 : ⟪app H k, app H w⟫ = 1 := by rw [key]; simp [w, hv]
  have h2 : ‖app H k‖ ^ 2 = RCLike.re ((Hᴴ * H)⁻¹ j j) := by
    rw [← real_inner_self_eq_norm_sq, key]
    simp [k, e, app_apply]
  change 1 / ‖app H w‖ ^ 2 ≤ _
  rw [← h2]
  have h3 := real_inner_mul_inner_self_le (app H k) (app H w)
  rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h3
  have h4 : 0 < ‖app H w‖ ^ 2 := by
    rcases (sq_nonneg ‖app H w‖).eq_or_lt with h | h
    · rw [← h] at h3; norm_num at h3
    · exact h
  rw [div_le_iff₀ h4]; linarith

theorem inv_psd (H : Matrix ι κ 𝕜) : ((Hᴴ * H)⁻¹).PosSemidef := (gram_psd H).inv

theorem inv_diag_nonneg (H : Matrix ι κ 𝕜) (j : κ) : 0 ≤ RCLike.re ((Hᴴ * H)⁻¹ j j) :=
  (RCLike.nonneg_iff.1 ((inv_psd H).diag_nonneg (i := j))).1

theorem inv_trace {p : ℕ} (hp : p ≤ Fintype.card ι)
    (hd : 3 ≤ (Fintype.card ι + 1 - p) * finrank ℝ 𝕜) :
    ENNReal.ofReal (p / (((Fintype.card ι + 1 - p : ℕ) * finrank ℝ 𝕜 : ℝ) - 2)) ≤
      ∫⁻ h, ENNReal.ofReal (RCLike.re (((col h)ᴴ * col h)⁻¹).trace) ∂(gam 𝕜 ι p) := by
  rcases p with _ | p
  · simp
  have hm : ∀ j : Fin (p + 1), Measurable fun h : Fin (p + 1) → EuclideanSpace 𝕜 ι =>
      ENNReal.ofReal (RCLike.re (((col h)ᴴ * col h)⁻¹ j j)) := fun j =>
    ENNReal.measurable_ofReal.comp (RCLike.measurable_re.comp
      (meas_inv (meas_mul (meas_star col_meas) col_meas)).eval_matrix)
  simp_rw [trace, map_sum, diag]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun j _ => inv_diag_nonneg _ j]
  rw [lintegral_finsetSum _ fun j _ => hm j]
  have hj : ∀ j : Fin (p + 1),
      ENNReal.ofReal (1 / (((Fintype.card ι + 1 - (p + 1) : ℕ) * finrank ℝ 𝕜 : ℝ) - 2)) ≤
      ∫⁻ h, ENNReal.ofReal (RCLike.re (((col h)ᴴ * col h)⁻¹ j j)) ∂(gam 𝕜 ι (p + 1)) := by
    intro j
    rw [split_col j _ (hm j)]
    calc _ = ∫⁻ _h : Fin p → EuclideanSpace 𝕜 ι,
          ENNReal.ofReal (1 / (((Fintype.card ι + 1 - (p + 1) : ℕ) * finrank ℝ 𝕜 : ℝ) - 2))
            ∂(gam 𝕜 ι p) := by simp
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_indep (𝕜 := 𝕜) (ι := ι) (p := p) (by omega)] with h hh
        obtain ⟨ρ, _, _, C, hcard, hC, hproj⟩ := exists_proj (col h) hh
        rw [Fintype.card_fin] at hcard
        have hc : Fintype.card ι + 1 - (p + 1) = Fintype.card ρ := by omega
        have hf : finrank ℝ (EuclideanSpace 𝕜 ρ) = Fintype.card ρ * finrank ℝ 𝕜 := finrank_eu
        have h3 := std_inv (E := EuclideanSpace 𝕜 ρ) (by rw [hf, ← hc]; exact hd)
        rw [hc, ← Nat.cast_mul, ← hf, ← h3, ← std_matrix Cᴴ (by rw [conjTranspose_conjTranspose, hC]),
          lintegral_map (by fun_prop) (app Cᴴ).continuous.measurable]
        refine lintegral_mono_ae ?_
        filter_upwards [insert_indep (by omega) j h hh] with x hx
        obtain ⟨c, hcx⟩ := hproj (ofLp x)
        have h4 := inv_diag _ hx j (j.insertNth 1 (-c) : Fin (p + 1) → 𝕜) (by simp)
        rw [col_insert] at h4
        have h5 : (j.insertNth (1 : 𝕜) (-c) : Fin (p + 1) → 𝕜) j • ofLp x +
            col h *ᵥ (fun i => (j.insertNth (1 : 𝕜) (-c) : Fin (p + 1) → 𝕜) (j.succAbove i)) =
            C *ᵥ (Cᴴ *ᵥ ofLp x) := by
          have : (fun i => (j.insertNth (1 : 𝕜) (-c) : Fin (p + 1) → 𝕜) (j.succAbove i)) = -c := by
            funext i; simp
          rw [this, mulVec_neg, ← hcx]; simp
        rw [h5] at h4
        have h6 : ‖(toLp 2 (C *ᵥ (Cᴴ *ᵥ ofLp x)) : EuclideanSpace 𝕜 ι)‖ ^ 2 = ‖app Cᴴ x‖ ^ 2 := by
          change ‖app C (app Cᴴ x)‖ ^ 2 = _
          rw [← real_inner_self_eq_norm_sq, inner_app, app_app, hC, app_one,
            real_inner_self_eq_norm_sq]
        rw [h6] at h4
        exact ENNReal.ofReal_le_ofReal h4
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => hj j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

/-- Splitting the rows into two independent blocks. -/
theorem gam_rows {p : ℕ} : MeasurePreserving
    (fun h : Fin p → EuclideanSpace 𝕜 (ι ⊕ κ) =>
      ((fun j => (toLp 2 (fun i => h j (Sum.inl i)) : EuclideanSpace 𝕜 ι)),
       (fun j => (toLp 2 (fun i => h j (Sum.inr i)) : EuclideanSpace 𝕜 κ))))
    (gam 𝕜 (ι ⊕ κ) p) ((gam 𝕜 ι p).prod (gam 𝕜 κ p)) := by
  have hpi : ∀ (τ : Type) [Fintype τ], MeasurePreserving (toLp 2 : (τ → 𝕜) → EuclideanSpace 𝕜 τ)
      (Measure.pi fun _ => stdGaussian 𝕜) (stdGaussian (EuclideanSpace 𝕜 τ)) := fun τ _ =>
    ⟨by fun_prop, std_pi (E := fun _ : τ => 𝕜)⟩
  have h1 : MeasurePreserving (fun x : EuclideanSpace 𝕜 (ι ⊕ κ) =>
      ((toLp 2 (fun i => x (Sum.inl i)) : EuclideanSpace 𝕜 ι),
       (toLp 2 (fun i => x (Sum.inr i)) : EuclideanSpace 𝕜 κ)))
      (stdGaussian (EuclideanSpace 𝕜 (ι ⊕ κ)))
      ((stdGaussian (EuclideanSpace 𝕜 ι)).prod (stdGaussian (EuclideanSpace 𝕜 κ))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← (hpi (ι ⊕ κ)).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (((hpi ι).prod (hpi κ)).comp
      (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => stdGaussian 𝕜))).map_eq
  exact (measurePreserving_arrowProdEquivProdArrow (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 κ)
    (Fin p) (fun _ => stdGaussian (EuclideanSpace 𝕜 ι))
    (fun _ => stdGaussian (EuclideanSpace 𝕜 κ))).comp
      (measurePreserving_pi _ _ fun _ : Fin p => h1)

/-- Top and bottom blocks of rows. -/
def top {p : ℕ} (B : Matrix (ι ⊕ κ) (Fin p) 𝕜) : Matrix ι (Fin p) 𝕜 := B.submatrix Sum.inl id
def bot {p : ℕ} (B : Matrix (ι ⊕ κ) (Fin p) 𝕜) : Matrix κ (Fin p) 𝕜 := B.submatrix Sum.inr id

theorem meas_top {p : ℕ} : Measurable (top : Matrix (ι ⊕ κ) (Fin p) 𝕜 → _) :=
  Measurable.of_eval_matrix _ fun _ _ => measurable_id.eval_matrix
theorem meas_bot {p : ℕ} : Measurable (bot : Matrix (ι ⊕ κ) (Fin p) 𝕜 → _) :=
  Measurable.of_eval_matrix _ fun _ _ => measurable_id.eval_matrix

/-- `tr(B₁ (B₂* B₂)⁻¹ B₁*)`. -/
noncomputable def chi {p : ℕ} (B : Matrix (ι ⊕ κ) (Fin p) 𝕜) : ℝ :=
  RCLike.re (top B * ((bot B)ᴴ * bot B)⁻¹ * (top B)ᴴ).trace

theorem meas_chi {p : ℕ} : Measurable (chi : Matrix (ι ⊕ κ) (Fin p) 𝕜 → ℝ) :=
  RCLike.measurable_re.comp (meas_trace (meas_mul (meas_mul meas_top
    (meas_inv (meas_mul (meas_star meas_bot) meas_bot))) (meas_star meas_top)))

theorem trace_gauss {p : ℕ} (hp : p + alpha 𝕜 < Fintype.card κ) :
    ENNReal.ofReal (Fintype.card ι * p / (Fintype.card κ - p - alpha 𝕜)) ≤
      ∫⁻ h, ENNReal.ofReal (chi (col h)) ∂(gam 𝕜 (ι ⊕ κ) p) := by
  let F : (Fin p → EuclideanSpace 𝕜 ι) × (Fin p → EuclideanSpace 𝕜 κ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (RCLike.re (col x.1 * ((col x.2)ᴴ * col x.2)⁻¹ * (col x.1)ᴴ).trace)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (RCLike.measurable_re.comp
    (meas_trace (meas_mul (meas_mul (col_meas.comp measurable_fst)
      (meas_inv (meas_mul (meas_star (col_meas.comp measurable_snd))
        (col_meas.comp measurable_snd)))) (meas_star (col_meas.comp measurable_fst)))))
  have h1 : ∫⁻ h, ENNReal.ofReal (chi (col h)) ∂(gam 𝕜 (ι ⊕ κ) p) =
      ∫⁻ x, F x ∂((gam 𝕜 ι p).prod (gam 𝕜 κ p)) := gam_rows.lintegral_comp hF
  rw [h1, lintegral_prod_symm _ hF.aemeasurable]
  have h2 : ∀ b : Fin p → EuclideanSpace 𝕜 κ, ∫⁻ t, F (t, b) ∂(gam 𝕜 ι p) =
      ENNReal.ofReal (Fintype.card ι * finrank ℝ 𝕜) *
        ENNReal.ofReal (RCLike.re (((col b)ᴴ * col b)⁻¹).trace) := by
    intro b
    obtain ⟨Z, hZ⟩ := exists_sqrt (inv_psd (col b))
    have h3 : ∀ t : Fin p → EuclideanSpace 𝕜 ι, F (t, b) =
        ENNReal.ofReal (frobSq (col t * Zᴴ)) := by
      intro t
      have := frobSq_eq' (col t * Zᴴ)
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ,
        ← hZ, ← Matrix.mul_assoc] at this
      simp only [F]
      rw [← this, RCLike.ofReal_re]
    simp_rw [h3]
    rw [gam_mul, frobSq_conjTranspose, ENNReal.ofReal_mul (by positivity), hZ, ← frobSq_eq,
      RCLike.ofReal_re]
  simp_rw [h2]
  have hm : Measurable fun b : Fin p → EuclideanSpace 𝕜 κ =>
      ENNReal.ofReal (RCLike.re (((col b)ᴴ * col b)⁻¹).trace) :=
    ENNReal.measurable_ofReal.comp (RCLike.measurable_re.comp
      (meas_trace (meas_inv (meas_mul (meas_star col_meas) col_meas))))
  rw [lintegral_const_mul _ hm]
  have hle : p ≤ Fintype.card κ := by omega
  have hd : 3 ≤ (Fintype.card κ + 1 - p) * finrank ℝ 𝕜 := by
    unfold alpha at hp
    rcases dim_cases 𝕜 with h | h <;> rw [h] at hp ⊢ <;> omega
  refine le_trans ?_ (mul_le_mul_right (inv_trace (𝕜 := 𝕜) hle hd) _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hp' : (p : ℝ) + alpha 𝕜 < Fintype.card κ := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega)]
  unfold alpha at hp' ⊢
  rcases dim_cases 𝕜 with h | h <;> rw [h] at hp' ⊢ <;> norm_num at hp' ⊢
  · ring
  · rw [show ((Fintype.card κ : ℝ) + 1 - p) * 2 - 2 = 2 * (Fintype.card κ - p) by ring]
    have hp2 : (p : ℝ) < Fintype.card κ := by exact_mod_cast hp'
    have : (Fintype.card κ : ℝ) - p ≠ 0 := by linarith
    field_simp

end SketchReal
