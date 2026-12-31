import SketchReal.Schur
import SketchReal.GaussUp

/-! Upper bounds for the mean trace of the Nyström residual, from explicit trial matrices that depend
on weights `θ`. Different weights give a strict gain away from equal tail eigenvalues and away from
infinitely large leading eigenvalues. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal ComplexOrder

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Real diagonal matrix. -/
abbrev dg (𝕜 : Type) [RCLike 𝕜] (θ : ι → ℝ) : Matrix ι ι 𝕜 := diagonal fun i => (θ i : 𝕜)

theorem dg_star (θ : ι → ℝ) : (dg 𝕜 θ)ᴴ = dg 𝕜 θ := by
  simp only [dg, diagonal_conjTranspose]; congr 1; funext i; simp

theorem dg_psd {θ : ι → ℝ} (h : ∀ i, 0 ≤ θ i) : (dg 𝕜 θ).PosSemidef :=
  PosSemidef.diagonal fun i => by simpa using h i

noncomputable def gth (θ : ι → ℝ) (X : Matrix ι κ 𝕜) : Matrix κ κ 𝕜 := Xᴴ * dg 𝕜 θ * X

/-- The trial matrix: `X* Q = X*`, and row `i` is zero when `θ i = 0`. -/
noncomputable def Qth (θ : ι → ℝ) (X : Matrix ι κ 𝕜) : Matrix ι ι 𝕜 :=
  dg 𝕜 θ * (X * (gth θ X)⁻¹ * Xᴴ)

noncomputable def cth (θ : ι → ℝ) (X : Matrix ι κ 𝕜) (i : ι) : ℝ := ∑ k, ‖Qth θ X i k‖ ^ 2

theorem cth_nonneg (θ : ι → ℝ) (X : Matrix ι κ 𝕜) (i : ι) : 0 ≤ cth θ X i := by
  unfold cth; positivity

theorem Qth_apply (θ : ι → ℝ) (X : Matrix ι κ 𝕜) (i k : ι) :
    Qth θ X i k = (θ i : 𝕜) * (X * (gth θ X)⁻¹ * Xᴴ) i k := by
  rw [Qth, diagonal_mul]

theorem gth_unit {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) {X : Matrix ι κ 𝕜} {σ : Type} [Fintype σ]
    [DecidableEq σ] {f : σ → ι} (hf : ∀ s, 0 < θ (f s))
    (hX : IsUnit ((X.submatrix f id)ᴴ * X.submatrix f id).det) : IsUnit (gth θ X).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
  apply hv0
  rw [gram_unit_iff] at hX
  apply hX
  have h1 : star v ⬝ᵥ (gth θ X *ᵥ v) = ((∑ i, θ i * ‖(X *ᵥ v) i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [gth, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul]
  rw [hv, dotProduct_zero] at h1
  have h2 : ∑ i, θ i * ‖(X *ᵥ v) i‖ ^ 2 = 0 := by exact_mod_cast h1.symm
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hθ i) (sq_nonneg _)).1 h2
  funext s
  have h4 := h3 (f s) (Finset.mem_univ _)
  have h5 : ‖(X *ᵥ v) (f s)‖ ^ 2 = 0 := (mul_eq_zero.1 h4).resolve_left (hf s).ne'
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

theorem gth_star (θ : ι → ℝ) (X : Matrix ι κ 𝕜) : (gth θ X)ᴴ = gth θ X := by
  rw [gth, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, dg_star,
    Matrix.mul_assoc]

theorem Qth_comp (θ : ι → ℝ) (X : Matrix ι κ 𝕜) {T : Matrix κ κ 𝕜} (hT : IsUnit T.det) :
    Qth θ (X * T) = Qth θ X := by
  have hT' : IsUnit (Tᴴ).det := by rw [det_conjTranspose]; exact hT.star
  have e : gth θ (X * T) = Tᴴ * (gth θ X * T) := by
    simp only [gth, conjTranspose_mul, Matrix.mul_assoc]
  rw [Qth, Qth, e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  congr 1
  calc _ = X * (T * T⁻¹) * (gth θ X)⁻¹ * ((Tᴴ)⁻¹ * Tᴴ) * Xᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hT, nonsing_inv_mul _ hT', Matrix.mul_one, Matrix.mul_one]

theorem Qth_fix {θ : ι → ℝ} {X : Matrix ι κ 𝕜} (h : IsUnit (gth θ X).det) : Xᴴ * Qth θ X = Xᴴ := by
  calc _ = gth θ X * (gth θ X)⁻¹ * Xᴴ := by rw [Qth, gth]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ h, Matrix.one_mul]

/-- `Q_θ` minimises `∑ d_i |row i|²`, where `d_i = 1 / θ_i`, with an exact remainder. -/
theorem Qth_opt {θ θ' d : ι → ℝ} (hd : ∀ i, θ i ≠ 0 → d i * θ i = 1) (h0 : ∀ i, θ i = 0 → θ' i = 0)
    {X : Matrix ι κ 𝕜} (h : IsUnit (gth θ X).det) (h' : IsUnit (gth θ' X).det) :
    ∑ i, d i * cth θ' X i =
      ∑ i, d i * cth θ X i + ∑ i, d i * ∑ k, ‖(Qth θ' X - Qth θ X) i k‖ ^ 2 := by
  set Δ := Qth θ' X - Qth θ X with hΔ
  set P := X * (gth θ X)⁻¹ * Xᴴ with hP
  have hXΔ : Xᴴ * Δ = 0 := by rw [hΔ, Matrix.mul_sub, Qth_fix h, Qth_fix h', sub_self]
  have hcross : ∑ i, ∑ k, RCLike.re (star (P i k) * Δ i k) = 0 := by
    have h1 : Pᴴ * Δ = 0 := by
      have hPs : Pᴴ = P := by
        rw [hP, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_nonsing_inv, gth_star, Matrix.mul_assoc]
      rw [hPs, hP, Matrix.mul_assoc, hXΔ, Matrix.mul_zero]
    have h2 : RCLike.re (Pᴴ * Δ).trace = 0 := by rw [h1]; simp
    rw [trace, map_sum, Finset.sum_comm] at *
    simpa [mul_apply] using h2
  have hrow : ∀ i k, d i * ‖Qth θ' X i k‖ ^ 2 = d i * ‖Qth θ X i k‖ ^ 2 + d i * ‖Δ i k‖ ^ 2 +
      2 * RCLike.re (star (P i k) * Δ i k) := by
    intro i k
    have e : Qth θ' X i k = Qth θ X i k + Δ i k := by simp [hΔ]
    by_cases hi : θ i = 0
    · have a1 : Qth θ X i k = 0 := by rw [Qth_apply, hi]; simp
      have a2 : Qth θ' X i k = 0 := by rw [Qth_apply, h0 i hi]; simp
      have a3 : Δ i k = 0 := by rw [a1, a2] at e; simpa using e.symm
      rw [a1, a2, a3]; simp
    · have a1 : ‖Qth θ X i k + Δ i k‖ ^ 2 = ‖Qth θ X i k‖ ^ 2 + ‖Δ i k‖ ^ 2 +
          2 * RCLike.re (star (Qth θ X i k) * Δ i k) := by
        have := norm_add_sq (𝕜 := 𝕜) (Qth θ X i k) (Δ i k)
        rw [RCLike.inner_apply, mul_comm (Δ i k)] at this
        rw [this, RCLike.star_def]; ring
      have a2 : RCLike.re (star (Qth θ X i k) * Δ i k) = θ i * RCLike.re (star (P i k) * Δ i k) := by
        rw [Qth_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal, mul_assoc,
          RCLike.re_ofReal_mul]
      rw [e, a1, a2]
      have := hd i hi
      linear_combination 2 * RCLike.re (star (P i k) * Δ i k) * this
  have h3 : ∑ i, ∑ k, d i * ‖Qth θ' X i k‖ ^ 2 =
      ∑ i, ∑ k, (d i * ‖Qth θ X i k‖ ^ 2 + d i * ‖Δ i k‖ ^ 2 +
        2 * RCLike.re (star (P i k) * Δ i k)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hrow i k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  rw [hcross, mul_zero, add_zero] at h3
  exact h3

theorem lcancel {σ τ : Type} [Fintype σ] [DecidableEq σ] {Y : Matrix σ κ 𝕜}
    (hY : IsUnit (Yᴴ * Y).det) {M : Matrix κ τ 𝕜} (h : Y * M = 0) : M = 0 := by
  calc M = (Yᴴ * Y)⁻¹ * (Yᴴ * (Y * M)) := by
        rw [← Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc, nonsing_inv_mul _ hY, Matrix.one_mul]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.mul_zero]

/-- The trial matrices for two weights differ. -/
theorem Qth_ne {θ θ' : ι → ℝ} {X : Matrix ι κ 𝕜} (h : IsUnit (gth θ X).det)
    {σ : Type} [Fintype σ] [DecidableEq σ] {f : σ → ι}
    (hX : IsUnit ((X.submatrix f id)ᴴ * X.submatrix f id).det) {c : ℝ} (hf : ∀ s, θ (f s) = c)
    (hf' : ∀ s, θ' (f s) = 1) {i₀ : ι} (hi : θ i₀ ≠ c * θ' i₀) {j : κ} (hj : X i₀ j ≠ 0) :
    Qth θ' X ≠ Qth θ X := by
  intro he
  set Y := X.submatrix f id with hY
  set G := (gth θ X)⁻¹ with hG
  set G' := (gth θ' X)⁻¹ with hG'
  have ent : ∀ i k, (θ' i : 𝕜) * (X * G' * Xᴴ) i k = (θ i : 𝕜) * (X * G * Xᴴ) i k := by
    intro i k
    have := congrFun (congrFun he i) k
    rwa [Qth_apply, Qth_apply] at this
  have sub1 : ∀ (M : Matrix κ κ 𝕜) s t, (Y * M * Yᴴ) s t = (X * M * Xᴴ) (f s) (f t) := by
    intro M s t; simp [hY, mul_apply]
  have h1 : Y * ((G' - (c : 𝕜) • G) * Yᴴ) = 0 := by
    ext s t
    have h2 := ent (f s) (f t)
    rw [hf, hf', ← sub1, ← sub1] at h2
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← h2]
    simp
  have h3 : G' = (c : 𝕜) • G := by
    have h4 := congrArg conjTranspose (lcancel hX h1)
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h4
    have h5 := congrArg conjTranspose (lcancel hX h4)
    rw [conjTranspose_conjTranspose, conjTranspose_zero] at h5
    exact sub_eq_zero.1 h5
  let R : Matrix Unit κ 𝕜 := Matrix.of fun _ k => X i₀ k
  have h6 : R * G * Yᴴ = 0 := by
    ext u t
    have h7 := ent i₀ (f t)
    rw [h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h7
    have h8 : ((θ i₀ - c * θ' i₀ : ℝ) : 𝕜) * (X * G * Xᴴ) i₀ (f t) = 0 := by
      push_cast; linear_combination -h7
    have h9 : ((θ i₀ - c * θ' i₀ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hi
    have h10 := (mul_eq_zero.1 h8).resolve_left h9
    rw [Matrix.zero_apply, ← h10]
    simp [R, hY, mul_apply]
  have h7 : R * G = 0 := by
    have h8 := congrArg conjTranspose h6
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h8
    have := congrArg conjTranspose (lcancel hX h8)
    rwa [conjTranspose_conjTranspose, conjTranspose_zero] at this
  have h8 : R = 0 := by
    calc R = R * G * gth θ X := by
          rw [Matrix.mul_assoc, hG, nonsing_inv_mul _ h, Matrix.mul_one]
      _ = 0 := by rw [h7, Matrix.zero_mul]
  exact hj (congrFun (congrFun h8 ()) j)

theorem trace_dg (l : ι → ℝ) {τ : Type} [Fintype τ] [DecidableEq τ] (Q : Matrix ι τ 𝕜) :
    RCLike.re (Qᴴ * dg 𝕜 l * Q).trace = ∑ i, l i * ∑ k, ‖Q i k‖ ^ 2 := by
  have : (Qᴴ * dg 𝕜 l * Q).trace = ((∑ i, l i * ∑ k, ‖Q i k‖ ^ 2 : ℝ) : 𝕜) := by
    rw [trace]
    simp only [diag, Matrix.mul_assoc, mul_apply (M := Qᴴ), diagonal_mul, conjTranspose_apply]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul]
  rw [this, RCLike.ofReal_re]

/-! Measurability. -/

theorem meas_const_mul {X : Type*} [MeasurableSpace X] {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ ι 𝕜)
    {f : X → Matrix ι κ 𝕜} (hf : Measurable f) : Measurable fun x => M * f x :=
  meas_mul measurable_const hf

theorem gth_meas (θ : ι → ℝ) : Measurable (gth θ : Matrix ι κ 𝕜 → _) :=
  meas_mul (meas_mul (meas_star measurable_id) measurable_const) measurable_id

theorem Qth_meas (θ : ι → ℝ) : Measurable (Qth θ : Matrix ι κ 𝕜 → _) :=
  meas_const_mul _ (meas_mul (meas_mul measurable_id (meas_inv (gth_meas θ)))
    (meas_star measurable_id))

theorem cth_meas (θ : ι → ℝ) (i : ι) : Measurable fun X : Matrix ι κ 𝕜 => cth θ X i :=
  Finset.measurable_sum _ fun _ _ => (Qth_meas θ).eval_matrix.norm.pow_const 2

theorem gth_ae {p : ℕ} {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i) {f : κ → ι} (hi : Function.Injective f)
    (hf : ∀ s, 0 < θ (f s)) (hp : p ≤ Fintype.card κ) :
    ∀ᵐ g ∂(gam 𝕜 ι p), IsUnit (gth θ (col g)).det := by
  filter_upwards [ae_block (𝕜 := 𝕜) hi hp] with g hg using gth_unit hθ hf hg

/-! Transfer from `Ω` to its complement. -/

/-- If `F A ≤ φ C` for some orthonormal complement `C` of `A`, then the mean of `F` is at most the
Gaussian mean of `φ`. -/
theorem compl_gauss {l p : ℕ} (hc : p + l = Fintype.card ι) (F : Matrix ι (Fin l) 𝕜 → ℝ≥0∞)
    (hF : Measurable F) (φ : Matrix ι (Fin p) 𝕜 → ℝ≥0∞) (hφ : Measurable φ)
    (hinv : ∀ (B : Matrix ι (Fin p) 𝕜) (T : Matrix (Fin p) (Fin p) 𝕜), IsUnit T.det → φ (B * T) = φ B)
    (hle : ∀ A : Matrix ι (Fin l) 𝕜, IsUnit (Aᴴ * A).det → ∀ C : Matrix ι (Fin p) 𝕜,
      Cᴴ * C = 1 → (∀ M : Matrix ι ι 𝕜, Cᴴ * M = 0 → ∃ X : Matrix (Fin l) ι 𝕜, M = A * X) →
      F A ≤ φ C) :
    ∫⁻ g, F (col g) ∂(gam 𝕜 ι l) ≤ ∫⁻ h, φ (col h) ∂(gam 𝕜 ι p) := by
  have h1 : ∀ U : unitaryGroup ι 𝕜, ∫⁻ g, F ((U⁻¹).1 * col g) ∂(gam 𝕜 ι l) =
      ∫⁻ g, F (col g) ∂(gam 𝕜 ι l) := fun U =>
    gam_int (U⁻¹).1 (mem_unitaryGroup_iff.1 (U⁻¹).2) F hF
  have hm : Measurable fun x : unitaryGroup ι 𝕜 × (Fin l → EuclideanSpace 𝕜 ι) =>
      F ((x.1⁻¹).1 * col x.2) :=
    hF.comp (meas_mul (meas_unitary_inv.comp measurable_fst) (col_meas.comp measurable_snd))
  calc _ = ∫⁻ U, ∫⁻ g, F ((U⁻¹).1 * col g) ∂(gam 𝕜 ι l) ∂(haarU 𝕜 ι) := by simp_rw [h1]; simp
    _ = ∫⁻ g, ∫⁻ U, F ((U⁻¹).1 * col g) ∂(haarU 𝕜 ι) ∂(gam 𝕜 ι l) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _g : Fin l → EuclideanSpace 𝕜 ι, ∫⁻ h, φ (col h) ∂(gam 𝕜 ι p) ∂(gam 𝕜 ι l) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_indep (𝕜 := 𝕜) (ι := ι) (p := l) (by omega)] with g hg
        obtain ⟨C, hC, -, hCX⟩ := exists_frame (col g) hg hc
        rw [← haar_gauss (by omega) C hC φ hφ hinv]
        refine lintegral_mono fun U => ?_
        have hU : ((U⁻¹).1)ᴴ * (U⁻¹).1 = 1 := mem_unitaryGroup_iff'.1 (U⁻¹).2
        refine hle _ ?_ _ ?_ ?_
        · rwa [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (col g), hU,
            Matrix.one_mul]
        · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ C, hU, Matrix.one_mul, hC]
        · intro M hM
          have hU' : (U⁻¹).1 * ((U⁻¹).1)ᴴ = 1 := mem_unitaryGroup_iff.1 (U⁻¹).2
          rw [conjTranspose_mul, Matrix.mul_assoc] at hM
          obtain ⟨X, hX⟩ := hCX _ hM
          exact ⟨X, by rw [Matrix.mul_assoc, ← hX, ← Matrix.mul_assoc, hU', Matrix.one_mul]⟩
    _ = _ := by simp

theorem dg_gram {l : ι → ℝ} (hl : ∀ i, 0 < l i) {A : Matrix ι κ 𝕜} (hA : IsUnit (Aᴴ * A).det) :
    IsUnit (Aᴴ * (dg 𝕜 l * A)).det := by
  have := gth_unit (θ := l) (X := A) (f := id) (fun i => (hl i).le) hl (by simpa using hA)
  rwa [gth, Matrix.mul_assoc] at this

theorem dg_psd' {l : ι → ℝ} (hl : ∀ i, 0 < l i) : (dg 𝕜 l).PosSemidef := dg_psd fun i => (hl i).le

theorem res_trace_le {l p : ℕ} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (θ : ι → ℝ) {A : Matrix ι (Fin l) 𝕜} (hA : IsUnit (Aᴴ * A).det) {C : Matrix ι (Fin p) 𝕜}
    (hCX : ∀ M : Matrix ι ι 𝕜, Cᴴ * M = 0 → ∃ X : Matrix (Fin l) ι 𝕜, M = A * X)
    (h : IsUnit (gth θ C).det) :
    RCLike.re (res (dg 𝕜 w) A).trace ≤ ∑ i, w i * cth θ C i := by
  obtain ⟨X, hX⟩ := hCX (1 - Qth θ C) (by rw [Matrix.mul_sub, Qth_fix h, Matrix.mul_one, sub_self])
  have h1 := res_trace_min (dg_psd' hw) (dg_gram hw hA) X
  rwa [← hX, sub_sub_cancel, trace_dg] at h1

theorem res_meas (H : Matrix ι ι 𝕜) : Measurable fun A : Matrix ι κ 𝕜 => res H A := by
  have h1 : Measurable fun A : Matrix ι κ 𝕜 => H * A := meas_const_mul _ measurable_id
  exact meas_sub measurable_const (meas_mul (meas_mul h1 (meas_inv
    (meas_mul (meas_star measurable_id) h1))) (meas_star h1))

/-- Mean of `c_i` for Gaussian input. -/
noncomputable def Ec (𝕜 : Type) [RCLike 𝕜] (p : ℕ) (θ : ι → ℝ) (i : ι) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (cth θ (col g) i) ∂(gam 𝕜 ι p)

theorem Ec_meas {p : ℕ} (θ : ι → ℝ) (i : ι) :
    Measurable fun g : Fin p → EuclideanSpace 𝕜 ι => ENNReal.ofReal (cth θ (col g) i) :=
  ENNReal.measurable_ofReal.comp ((cth_meas θ i).comp col_meas)

theorem sum_Ec {p : ℕ} (θ : ι → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∫⁻ g, ENNReal.ofReal (∑ i, w i * cth θ (col g) i) ∂(gam 𝕜 ι p) =
      ∑ i, ENNReal.ofReal (w i) * Ec 𝕜 p θ i := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg (hw i) (cth_nonneg θ _ i), ENNReal.ofReal_mul (hw _)]
  rw [lintegral_finsetSum _ fun i _ => (Ec_meas θ i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (Ec_meas θ i)

/-- Mean trace of the residual, bounded by any trial weights. -/
theorem mean_le {l p : ℕ} (hc : p + l = Fintype.card ι) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (θ : ι → ℝ) (hae : ∀ᵐ g ∂(gam 𝕜 ι p), IsUnit (gth θ (col g)).det) :
    ∫⁻ g, ENNReal.ofReal (RCLike.re (res (dg 𝕜 w) (col g)).trace) ∂(gam 𝕜 ι l) ≤
      ∑ i, ENNReal.ofReal (w i) * Ec 𝕜 p θ i := by
  classical
  have hs : MeasurableSet {C : Matrix ι (Fin p) 𝕜 | (gth θ C).det = 0} :=
    meas_det (gth_meas θ) (measurableSet_singleton 0)
  have hS : Measurable fun C : Matrix ι (Fin p) 𝕜 => ENNReal.ofReal (∑ i, w i * cth θ C i) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun i _ => (cth_meas θ i).const_mul (w i))
  let φ : Matrix ι (Fin p) 𝕜 → ℝ≥0∞ := fun C =>
    if (gth θ C).det = 0 then ⊤ else ENNReal.ofReal (∑ i, w i * cth θ C i)
  have hφ : Measurable φ := Measurable.ite hs measurable_const hS
  have hinv : ∀ (B : Matrix ι (Fin p) 𝕜) (T : Matrix (Fin p) (Fin p) 𝕜),
      IsUnit T.det → φ (B * T) = φ B := by
    intro B T hT
    have e : gth θ (B * T) = Tᴴ * (gth θ B * T) := by
      simp only [gth, conjTranspose_mul, Matrix.mul_assoc]
    have hT' : (Tᴴ).det ≠ 0 := by rw [det_conjTranspose]; exact hT.star.ne_zero
    have e2 : ((gth θ (B * T)).det = 0) = ((gth θ B).det = 0) := by
      rw [e, det_mul, det_mul]; simp [hT', hT.ne_zero]
    simp only [φ, e2, cth, Qth_comp θ B hT]
  have h1 := compl_gauss (𝕜 := 𝕜) hc
    (fun A => ENNReal.ofReal (RCLike.re (res (dg 𝕜 w) A).trace))
    (ENNReal.measurable_ofReal.comp (RCLike.measurable_re.comp (meas_trace (res_meas _))))
    φ hφ hinv (by
      intro A hA C _ hCX
      by_cases h : (gth θ C).det = 0
      · simp only [φ, if_pos h, le_top]
      · simp only [φ, if_neg h]
        exact ENNReal.ofReal_le_ofReal (res_trace_le hw θ hA hCX (isUnit_iff_ne_zero.2 h)))
  refine h1.trans (le_of_eq ?_)
  rw [← sum_Ec θ fun i => (hw i).le]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with g hg
  simp only [φ, if_neg hg.ne_zero]

/-- Weights constant along a permutation give equal means. -/
theorem Ec_perm {p : ℕ} (θ : ι → ℝ) (σ : Equiv.Perm ι) (hσ : ∀ i, θ (σ i) = θ i) (i : ι) :
    Ec 𝕜 p θ (σ i) = Ec 𝕜 p θ i := by
  have h1 : ∀ X : Matrix ι (Fin p) 𝕜, cth θ (sel 𝕜 σ * X) i = cth θ X (σ i) := by
    intro X
    have hg : gth θ (X.submatrix σ id) = gth θ X := by
      ext a b
      simp only [gth, Matrix.mul_assoc, mul_apply (M := (X.submatrix σ id)ᴴ), mul_apply (M := Xᴴ),
        diagonal_mul, conjTranspose_apply, submatrix_apply, id]
      conv_rhs => rw [← Equiv.sum_comp σ]
      simp only [hσ]
    have hQ : ∀ k, Qth θ (X.submatrix σ id) i k = Qth θ X (σ i) (σ k) := by
      intro k
      rw [Qth_apply, Qth_apply, hg, hσ]
      simp [mul_apply]
    rw [sel_mul]
    unfold cth
    rw [← Equiv.sum_comp σ fun k => ‖Qth θ X (σ i) k‖ ^ 2]
    exact Finset.sum_congr rfl fun k _ => by rw [hQ]
  have h2 := gam_int (p := p) (sel 𝕜 σ) (sel_iso σ.injective)
    (fun X => ENNReal.ofReal (cth θ X i)) (ENNReal.measurable_ofReal.comp (cth_meas θ i))
  simp only [h1] at h2
  exact h2

theorem Ec_zero {p : ℕ} {θ : ι → ℝ} {i : ι} (h : θ i = 0) : Ec 𝕜 p θ i = 0 := by
  have : ∀ X : Matrix ι (Fin p) 𝕜, cth θ X i = 0 := by
    intro X; unfold cth
    exact Finset.sum_eq_zero fun k _ => by rw [Qth_apply, h]; simp
  simp [Ec, this]

section opt
variable {p : ℕ} {θ θ' d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, θ i ≠ 0 → d i * θ i = 1)
  (h0 : ∀ i, θ i = 0 → θ' i = 0) (hfin : ∀ i, Ec 𝕜 p θ' i ≠ ⊤)
  (hu : ∀ᵐ g ∂(gam 𝕜 ι p), IsUnit (gth θ (col g)).det)
  (hu' : ∀ᵐ g ∂(gam 𝕜 ι p), IsUnit (gth θ' (col g)).det)
include hd0 hd h0 hfin hu hu'

theorem Ec_opt : ∑ i, ENNReal.ofReal (d i) * Ec 𝕜 p θ i ≤ ∑ i, ENNReal.ofReal (d i) * Ec 𝕜 p θ' i := by
  rw [← sum_Ec θ hd0, ← sum_Ec θ' hd0]
  refine lintegral_mono_ae ?_
  filter_upwards [hu, hu'] with g h h'
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Qth_opt hd h0 h h']
  have : 0 ≤ ∑ i, d i * ∑ k, ‖(Qth θ' (col g) - Qth θ (col g)) i k‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hd0 i) (by positivity)
  linarith

theorem Ec_fin (i : ι) : Ec 𝕜 p θ i ≠ ⊤ := by
  by_cases hi : θ i = 0
  · rw [Ec_zero hi]; simp
  · have h1 := Ec_opt hd0 hd h0 hfin hu hu'
    have h2 : ∑ i, ENNReal.ofReal (d i) * Ec 𝕜 p θ' i ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)
    have h3 := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top h2 h1) i (Finset.mem_univ _)
    intro h4
    have h5 : d i ≠ 0 := by intro h5; have := hd i hi; rw [h5] at this; simp at this
    rw [h4, ENNReal.mul_top (ENNReal.ofReal_pos.2 ((hd0 i).lt_of_ne' h5)).ne'] at h3
    exact h3 rfl

theorem Ec_opt_real : ∑ i, d i * (Ec 𝕜 p θ i).toReal ≤ ∑ i, d i * (Ec 𝕜 p θ' i).toReal := by
  have h1 := Ec_opt hd0 hd h0 hfin hu hu'
  have hf := Ec_fin hd0 hd h0 hfin hu hu'
  have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)) h1
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf i),
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)] at h2
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd0 _)] using h2

theorem Ec_strict (hne : ∀ᵐ g ∂(gam 𝕜 ι p), Qth θ' (col g) ≠ Qth θ (col g)) :
    ∑ i, d i * (Ec 𝕜 p θ i).toReal < ∑ i, d i * (Ec 𝕜 p θ' i).toReal := by
  have hf := Ec_fin hd0 hd h0 hfin hu hu'
  have fin1 : ∑ i, ENNReal.ofReal (d i) * Ec 𝕜 p θ i ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf i)
  have fin2 : ∑ i, ENNReal.ofReal (d i) * Ec 𝕜 p θ' i ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)
  have h1 : ∑ i, ENNReal.ofReal (d i) * Ec 𝕜 p θ i < ∑ i, ENNReal.ofReal (d i) * Ec 𝕜 p θ' i := by
    rw [← sum_Ec θ hd0] at fin1
    rw [← sum_Ec θ hd0, ← sum_Ec θ' hd0]
    refine lintegral_strict_mono (IsProbabilityMeasure.ne_zero _) ?_ fin1 ?_
    · exact (ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun i _ =>
        (cth_meas θ' i).const_mul (d i)).comp col_meas)).aemeasurable
    · filter_upwards [hu, hu', hne] with g h h' hn
      have h2 := Qth_opt hd h0 h h'
      have h3 : 0 < ∑ i, d i * ∑ k, ‖(Qth θ' (col g) - Qth θ (col g)) i k‖ ^ 2 := by
        have : ∃ i k, Qth θ' (col g) i k ≠ Qth θ (col g) i k := by
          by_contra hcon; push Not at hcon; exact hn (Matrix.ext hcon)
        obtain ⟨i, k, hik⟩ := this
        have hi : θ i ≠ 0 := by
          intro hi; apply hik; rw [Qth_apply, Qth_apply, hi, h0 i hi]; simp
        have hdi : 0 < d i := (hd0 i).lt_of_ne' fun h5 => by
          have := hd i hi; rw [h5] at this; simp at this
        refine Finset.sum_pos' (fun i _ => mul_nonneg (hd0 i) (by positivity))
          ⟨i, Finset.mem_univ _, mul_pos hdi ?_⟩
        refine Finset.sum_pos' (fun k _ => by positivity) ⟨k, Finset.mem_univ _, ?_⟩
        have : (Qth θ' (col g) - Qth θ (col g)) i k ≠ 0 := sub_ne_zero.2 hik
        positivity
      have h4 : 0 ≤ ∑ i, d i * cth θ (col g) i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hd0 i) (cth_nonneg _ _ _)
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have h2 := ENNReal.toReal_strict_mono fin2 h1
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf i),
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)] at h2
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd0 _)] using h2
end opt

/-! The three bounds, for indices split into a leading and a tail block. -/

section block
variable {q m p l : ℕ}

/-- Weight one on the tail block, zero on the leading block. -/
def th0 : Fin q ⊕ Fin m → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The constant of the conjecture. -/
noncomputable def bet (𝕜 : Type) [RCLike 𝕜] (q m p : ℕ) : ℝ :=
  (p + q * p / (m - p - alpha 𝕜)) / m

theorem th0_sum {X : Matrix (Fin q ⊕ Fin m) (Fin p) 𝕜} (h : IsUnit ((bot X)ᴴ * bot X).det) :
    ∑ j, cth (th0 (q := q)) X (Sum.inr j) = p + chi X := by
  have hg : gth (th0 (q := q)) X = (bot X)ᴴ * bot X := by
    ext a b
    simp only [gth, Matrix.mul_assoc]
    rw [mul_apply, mul_apply, Fintype.sum_sum_type]
    simp [th0, bot, diagonal_mul]
  have h1 : ∑ j, cth (th0 (q := q)) X (Sum.inr j) =
      frobSq (bot X * ((bot X)ᴴ * bot X)⁻¹ * Xᴴ) := by
    unfold cth frobSq
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Qth_apply, hg]
    simp [th0, bot, mul_apply]
  have h2 : (X * ((bot X)ᴴ * bot X)⁻¹ * Xᴴ).trace =
      (top X * ((bot X)ᴴ * bot X)⁻¹ * (top X)ᴴ).trace +
        (bot X * ((bot X)ᴴ * bot X)⁻¹ * (bot X)ᴴ).trace := by
    simp only [trace, Fintype.sum_sum_type, diag]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [top, bot, mul_apply]
  have h3 : (bot X * ((bot X)ᴴ * bot X)⁻¹ * (bot X)ᴴ).trace = (p : 𝕜) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ h, trace_one, Fintype.card_fin]
  rw [h1, frob_quot, h2, h3, map_add, chi, RCLike.natCast_re, add_comm]

variable (hp0 : 0 < p) (hpm : p + alpha 𝕜 < m)

theorem th0_ae (hp : p ≤ m) :
    ∀ᵐ g ∂(gam 𝕜 (Fin q ⊕ Fin m) p), IsUnit (gth (th0 (q := q)) (col g)).det :=
  gth_ae (f := (Sum.inr : Fin m → Fin q ⊕ Fin m)) (by rintro (i | i) <;> simp [th0])
    Sum.inr_injective (by simp [th0]) (by simpa using hp)

theorem swap_eq {θ : Fin q ⊕ Fin m → ℝ} {i j : Fin q ⊕ Fin m} (h : θ i = θ j) :
    Ec 𝕜 p θ i = Ec 𝕜 p θ j := by
  have := Ec_perm (𝕜 := 𝕜) (p := p) θ (Equiv.swap j i) (fun k => by
    rcases eq_or_ne k j with rfl | h1
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne k i with rfl | h2
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]) j
  rwa [Equiv.swap_apply_left] at this

include hpm

theorem th0_total : ∑ j : Fin m, Ec 𝕜 p (th0 (q := q)) (Sum.inr j) ≤
    ENNReal.ofReal (m * bet 𝕜 q m p) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp' : (p : ℝ) + alpha 𝕜 < m := by exact_mod_cast hpm
  unfold Ec
  rw [← lintegral_finsetSum _ fun j _ => Ec_meas _ _]
  have h1 : ∀ᵐ g ∂(gam 𝕜 (Fin q ⊕ Fin m) p),
      ∑ j : Fin m, ENNReal.ofReal (cth (th0 (q := q)) (col g) (Sum.inr j)) =
        ENNReal.ofReal p + ENNReal.ofReal (chi (col g)) := by
    filter_upwards [ae_block (𝕜 := 𝕜) (f := (Sum.inr : Fin m → Fin q ⊕ Fin m)) (p := p)
      Sum.inr_injective (by simp; omega)] with g hg
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => cth_nonneg _ _ _, th0_sum hg,
      ENNReal.ofReal_add (by positivity)]
    exact trace_psd ((inv_psd (bot (col g))).mul_mul_conjTranspose_same (top (col g)))
  rw [lintegral_congr_ae h1, lintegral_add_left measurable_const, lintegral_const, measure_univ,
    mul_one]
  refine (add_le_add_right (trace_gauss_le (𝕜 := 𝕜) (ι := Fin q) (κ := Fin m)
    (by simpa using hpm)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by
    simp only [Fintype.card_fin]
    exact div_nonneg (by positivity) (by linarith))]
  congr 1
  simp only [Fintype.card_fin, bet]
  field_simp

theorem th0_fin (i : Fin q ⊕ Fin m) : Ec 𝕜 p (th0 (q := q)) i ≠ ⊤ := by
  rcases i with i | j
  · rw [Ec_zero (by simp [th0])]; simp
  · exact ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (th0_total hpm)) j
      (Finset.mem_univ _)

/-- Common mean of the tail coefficients. -/
theorem th0_real (j : Fin m) : (Ec 𝕜 p (th0 (q := q)) (Sum.inr j)).toReal ≤ bet 𝕜 q m p := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp' : (p : ℝ) + alpha 𝕜 < m := by exact_mod_cast hpm
  have hb : 0 ≤ (m : ℝ) * bet 𝕜 q m p := by
    unfold bet
    have : 0 ≤ (q : ℝ) * p / (m - p - alpha 𝕜) := div_nonneg (by positivity) (by linarith)
    positivity
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (th0_total (q := q) hpm)
  rw [ENNReal.toReal_ofReal hb, ENNReal.toReal_sum fun i _ => th0_fin hpm _,
    Finset.sum_congr rfl fun k _ => congrArg ENNReal.toReal
      (swap_eq (𝕜 := 𝕜) (p := p) (θ := th0 (q := q)) (i := Sum.inr k) (j := Sum.inr j)
        (by simp [th0])), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact le_of_mul_le_mul_left h1 hm

/-- The mean of `tr S` over Gaussian `Ω` of the given width. -/
noncomputable def mS (𝕜 : Type) [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι] (l : ℕ)
    (w : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (RCLike.re (res (dg 𝕜 w) (col g)).trace) ∂(gam 𝕜 ι l)

omit hpm in
theorem mS_le (hc : p + l = q + m) {w : Fin q ⊕ Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {θ : Fin q ⊕ Fin m → ℝ} (hae : ∀ᵐ g ∂(gam 𝕜 (Fin q ⊕ Fin m) p), IsUnit (gth θ (col g)).det)
    (hf : ∀ i, Ec 𝕜 p θ i ≠ ⊤) :
    mS 𝕜 l w ≤ ENNReal.ofReal (∑ i, w i * (Ec 𝕜 p θ i).toReal) := by
  refine (mean_le (by simpa using hc) hw θ hae).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i).le ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (hw i).le, ENNReal.ofReal_toReal (hf i)]

/-- `E tr S ≤ β tail`. -/
theorem base_le (hc : p + l = q + m) {w : Fin q ⊕ Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    mS 𝕜 l w ≤ ENNReal.ofReal (bet 𝕜 q m p * ∑ j, w (Sum.inr j)) := by
  refine (mS_le hc hw (th0_ae (by omega)) (th0_fin hpm)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  have h1 : ∀ i : Fin q, (Ec 𝕜 p (th0 (q := q) (m := m)) (Sum.inl i)).toReal = 0 := fun i => by
    rw [Ec_zero (by simp [th0])]; simp
  simp only [h1, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (th0_real hpm j) (hw _).le

include hp0

/-- A leading eigenvalue that is not large gives a strict gain. -/
theorem far_top (hc : p + l = q + m) {L : ℝ} (hL : 0 < L) (i₀ : Fin q) :
    ∃ b < bet 𝕜 q m p, ∀ w : Fin q ⊕ Fin m → ℝ, (∀ i, 0 < w i) →
      m * w (Sum.inl i₀) ≤ L * ∑ j, w (Sum.inr j) →
      mS 𝕜 l w ≤ ENNReal.ofReal (b * ∑ j, w (Sum.inr j)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let θ : Fin q ⊕ Fin m → ℝ := Sum.elim (fun i => if i = i₀ then 1 / L else 0) (fun _ => 1)
  let d : Fin q ⊕ Fin m → ℝ := Sum.elim (fun i => if i = i₀ then L else 0) (fun _ => 1)
  have hθ : ∀ i, 0 ≤ θ i := by
    rintro (i | i) <;> simp only [θ, Sum.elim_inl, Sum.elim_inr]
    · split_ifs <;> positivity
    · exact zero_le_one
  have hd0 : ∀ i, 0 ≤ d i := by
    rintro (i | i) <;> simp only [d, Sum.elim_inl, Sum.elim_inr]
    · split_ifs <;> positivity
    · exact zero_le_one
  have hd : ∀ i, θ i ≠ 0 → d i * θ i = 1 := by
    rintro (i | i) <;> simp only [θ, d, Sum.elim_inl, Sum.elim_inr]
    · split_ifs
      · intro _; field_simp
      · intro h; exact absurd rfl h
    · intro _; norm_num
  have h0 : ∀ i, θ i = 0 → th0 i = 0 := by
    rintro (i | i) h
    · simp [th0]
    · simp [θ] at h
  have hblock := ae_block (𝕜 := 𝕜) (f := (Sum.inr : Fin m → Fin q ⊕ Fin m)) (p := p)
      Sum.inr_injective (by simp; omega)
  have hu : ∀ᵐ g ∂(gam 𝕜 (Fin q ⊕ Fin m) p), IsUnit (gth θ (col g)).det :=
    gth_ae (f := (Sum.inr : Fin m → Fin q ⊕ Fin m)) hθ Sum.inr_injective
      (fun s => by simp [θ]) (by simp; omega)
  have hu' := th0_ae (𝕜 := 𝕜) (q := q) (m := m) (p := p) (by omega)
  have hne : ∀ᵐ g ∂(gam 𝕜 (Fin q ⊕ Fin m) p), Qth th0 (col g) ≠ Qth θ (col g) := by
    filter_upwards [hblock, hu, ae_entry (𝕜 := 𝕜) (Sum.inl i₀ : Fin q ⊕ Fin m) (⟨0, hp0⟩ : Fin p)]
      with g h1 h2 h3
    exact Qth_ne h2 h1 (c := 1) (fun s => by simp [θ]) (fun s => by simp [th0])
      (i₀ := Sum.inl i₀) (by simp [θ, th0, hL.ne']) h3
  have hf := Ec_fin hd0 hd h0 (th0_fin hpm) hu hu'
  have hs := Ec_strict hd0 hd h0 (th0_fin hpm) hu hu' hne
  set e : ℝ := (Ec 𝕜 p θ (Sum.inl i₀)).toReal with he
  obtain ⟨j₀⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set e' : ℝ := (Ec 𝕜 p θ (Sum.inr j₀)).toReal with he'
  have hj : ∀ j, (Ec 𝕜 p θ (Sum.inr j)).toReal = e' := fun j => by
    rw [he', swap_eq (𝕜 := 𝕜) (p := p) (θ := θ) (i := Sum.inr j) (j := Sum.inr j₀) (by simp [θ])]
  have hi : ∀ i, i ≠ i₀ → (Ec 𝕜 p θ (Sum.inl i)).toReal = 0 := fun i hi => by
    rw [Ec_zero (by simp [θ, hi])]; simp
  have hsum : ∀ w : Fin q ⊕ Fin m → ℝ, ∑ i, w i * (Ec 𝕜 p θ i).toReal =
      w (Sum.inl i₀) * e + (∑ j, w (Sum.inr j)) * e' := by
    intro w
    rw [Fintype.sum_sum_type, Finset.sum_eq_single i₀ (fun i _ h => by rw [hi i h, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Finset.sum_mul]
    simp only [hj, he]
  have h5 : L * e + m * e' < m * bet 𝕜 q m p := by
    rw [hsum] at hs
    have h6 : ∑ i, d i * (Ec 𝕜 p (th0 (q := q) (m := m)) i).toReal ≤ m * bet 𝕜 q m p := by
      rw [Fintype.sum_sum_type]
      have h1 : ∀ i : Fin q, (Ec 𝕜 p (th0 (q := q) (m := m)) (Sum.inl i)).toReal = 0 := fun i => by
        rw [Ec_zero (by simp [th0])]; simp
      simp only [h1, mul_zero, Finset.sum_const_zero, zero_add, d, Sum.elim_inr, one_mul]
      calc _ ≤ ∑ _j : Fin m, bet 𝕜 q m p := Finset.sum_le_sum fun j _ => th0_real hpm j
        _ = _ := by simp
    have h7 : d (Sum.inl i₀) = L := by simp [d]
    have h8 : ∑ j : Fin m, d (Sum.inr j) = m := by simp [d]
    rw [h7, h8] at hs
    linarith
  refine ⟨(L * e + m * e') / m, by rw [div_lt_iff₀ hm]; linarith, fun w hw hwL => ?_⟩
  refine (mS_le hc hw hu hf).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hsum, div_mul_eq_mul_div, le_div_iff₀ hm]
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_right hwL he0]

/-- A tail eigenvalue that is a large part of the tail gives a strict gain. -/
theorem far_tail (hc : p + l = q + m) {x : ℝ} (hx : 1 < m * x) (hx1 : x < 1) (a : Fin m) :
    ∃ b < bet 𝕜 q m p, ∀ w : Fin q ⊕ Fin m → ℝ, (∀ i, 0 < w i) →
      x * ∑ j, w (Sum.inr j) ≤ w (Sum.inr a) →
      mS 𝕜 l w ≤ ENNReal.ofReal (b * ∑ j, w (Sum.inr j)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < m - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    linarith
  have hx0 : 0 < x := by by_contra h; push Not at h; nlinarith
  have hx1' : 0 < 1 - x := by linarith
  let θ : Fin q ⊕ Fin m → ℝ :=
    Sum.elim (fun _ => 0) (fun j => if j = a then 1 / x else (m - 1) / (1 - x))
  let d : Fin q ⊕ Fin m → ℝ :=
    Sum.elim (fun _ => 0) (fun j => if j = a then x else (1 - x) / (m - 1))
  have hθp : ∀ j, 0 < θ (Sum.inr j) := by
    intro j; simp only [θ, Sum.elim_inr]; split_ifs <;> positivity
  have hθ : ∀ i, 0 ≤ θ i := by
    rintro (i | i)
    · simp [θ]
    · exact (hθp i).le
  have hd0 : ∀ i, 0 ≤ d i := by
    rintro (i | i) <;> simp only [d, Sum.elim_inl, Sum.elim_inr]
    · exact le_rfl
    · split_ifs <;> positivity
  have hd : ∀ i, θ i ≠ 0 → d i * θ i = 1 := by
    rintro (i | i) <;> simp only [θ, d, Sum.elim_inl, Sum.elim_inr]
    · intro h; exact absurd rfl h
    · intro _; split_ifs <;> field_simp
  have h0 : ∀ i, θ i = 0 → th0 i = 0 := by
    rintro (i | i) h
    · simp [th0]
    · exact absurd h (hθp i).ne'
  have h0' : ∀ i, th0 i = 0 → θ i = 0 := by
    rintro (i | i) h
    · simp [θ]
    · simp [th0] at h
  have hu : ∀ᵐ g ∂(gam 𝕜 (Fin q ⊕ Fin m) p), IsUnit (gth θ (col g)).det :=
    gth_ae (f := (Sum.inr : Fin m → Fin q ⊕ Fin m)) hθ Sum.inr_injective hθp (by simp; omega)
  have hu' := th0_ae (𝕜 := 𝕜) (q := q) (m := m) (p := p) (by omega)
  have hblock := ae_block (𝕜 := 𝕜) (p := p)
    (f := fun s : {j : Fin m // j ≠ a} => (Sum.inr s.1 : Fin q ⊕ Fin m))
    (fun s t h => Subtype.ext (Sum.inr_injective h)) (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega)
  have hne : ∀ᵐ g ∂(gam 𝕜 (Fin q ⊕ Fin m) p), Qth th0 (col g) ≠ Qth θ (col g) := by
    filter_upwards [hblock, hu, ae_entry (𝕜 := 𝕜) (Sum.inr a : Fin q ⊕ Fin m) (⟨0, hp0⟩ : Fin p)]
      with g h1 h2 h3
    refine Qth_ne h2 h1 (c := (m - 1) / (1 - x)) (fun s => ?_) (fun s => by simp [th0])
      (i₀ := Sum.inr a) ?_ h3
    · simp [θ, s.2]
    · simp only [θ, th0, Sum.elim_inr, if_true, mul_one]
      intro h
      rw [div_eq_div_iff hx0.ne' hx1'.ne'] at h
      nlinarith
  have hf := Ec_fin hd0 hd h0 (th0_fin hpm) hu hu'
  have hs := Ec_strict hd0 hd h0 (th0_fin hpm) hu hu' hne
  have ho := Ec_opt_real (𝕜 := 𝕜) (p := p) (θ := th0 (q := q) (m := m)) (θ' := θ) (d := th0)
    (by rintro (i | i) <;> simp [th0]) (by rintro (i | i) <;> simp [th0]) h0' hf hu' hu
  obtain ⟨j₁, hj₁⟩ : ∃ j : Fin m, j ≠ a := by
    by_contra h; push Not at h
    have : Fintype.card (Fin m) ≤ 1 := Fintype.card_le_one_iff.2 fun s t => by rw [h s, h t]
    rw [Fintype.card_fin] at this; omega
  set e : ℝ := (Ec 𝕜 p θ (Sum.inr a)).toReal with he
  set e' : ℝ := (Ec 𝕜 p θ (Sum.inr j₁)).toReal with he'
  have hj : ∀ j, j ≠ a → (Ec 𝕜 p θ (Sum.inr j)).toReal = e' := fun j hj => by
    rw [he', swap_eq (𝕜 := 𝕜) (p := p) (θ := θ) (i := Sum.inr j) (j := Sum.inr j₁)
      (by simp [θ, hj, hj₁])]
  have hi : ∀ i, (Ec 𝕜 p θ (Sum.inl i)).toReal = 0 := fun i => by
    rw [Ec_zero (by simp [θ])]; simp
  have hsum : ∀ w : Fin q ⊕ Fin m → ℝ, ∑ i, w i * (Ec 𝕜 p θ i).toReal =
      w (Sum.inr a) * e + (∑ j, w (Sum.inr j) - w (Sum.inr a)) * e' := by
    intro w
    rw [Fintype.sum_sum_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun j => w (Sum.inr j)) (Finset.mem_univ a), add_sub_cancel_left,
      Finset.sum_mul]
    simp only [hi, mul_zero, Finset.sum_const_zero, zero_add]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j h => by rw [hj j (Finset.ne_of_mem_erase h)])
  set b₀ : ℝ := (Ec 𝕜 p (th0 (q := q) (m := m)) (Sum.inr a)).toReal with hb₀
  have hsum0 : ∀ w : Fin q ⊕ Fin m → ℝ, ∑ i, w i * (Ec 𝕜 p (th0 (q := q) (m := m)) i).toReal =
      (∑ j, w (Sum.inr j)) * b₀ := by
    intro w
    have h1 : ∀ i : Fin q, (Ec 𝕜 p (th0 (q := q) (m := m)) (Sum.inl i)).toReal = 0 := fun i => by
      rw [Ec_zero (by simp [th0])]; simp
    rw [Fintype.sum_sum_type, Finset.sum_mul]
    simp only [h1, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb₀, swap_eq (𝕜 := 𝕜) (p := p) (θ := th0 (q := q) (m := m)) (i := Sum.inr j)
      (j := Sum.inr a) (by simp [th0])]
  have hda : d (Sum.inr a) = x := by simp [d]
  have hdt : ∑ j : Fin m, d (Sum.inr j) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hda,
      Finset.sum_congr rfl fun j h => show d (Sum.inr j) = (1 - x) / (m - 1) by
        simp [d, Finset.ne_of_mem_erase h], Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  have h1t : ∑ j : Fin m, th0 (q := q) (Sum.inr j) = (m : ℝ) := by simp [th0]
  rw [hsum, hsum0, hda, hdt, one_mul] at hs
  rw [hsum, hsum0, h1t, show th0 (q := q) (Sum.inr a) = 1 by simp [th0], one_mul] at ho
  -- `hs : x e + (1 - x) e' < b₀`, `ho : m b₀ ≤ e + (m - 1) e'`
  have hee : e < e' := by
    by_contra h; push Not at h
    have : m * (x * e + (1 - x) * e') < m * b₀ := mul_lt_mul_of_pos_left hs hm
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m * x - 1) (sub_nonneg.2 h)]
  refine ⟨x * e + (1 - x) * e', hs.trans_le (th0_real hpm a), fun w hw hwx => ?_⟩
  refine (mS_le hc hw hu hf).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hsum]
  nlinarith [mul_nonneg (sub_nonneg.2 hwx) (sub_pos.2 hee).le]
end block

theorem fin_max {α : Type} [Finite α] {β : ℝ} (P : α → ℝ → Prop)
    (hmono : ∀ a b b', b ≤ b' → P a b → P a b') (h : ∀ a, ∃ b < β, P a b) :
    ∃ b < β, ∀ a, P a b := by
  cases nonempty_fintype α
  choose f hf hP using h
  rcases isEmpty_or_nonempty α with he | hne
  · exact ⟨β - 1, by linarith, fun a => he.elim a⟩
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty f, ?_, fun a =>
      hmono a _ _ (Finset.le_sup' f (Finset.mem_univ a)) (hP a)⟩
    rw [Finset.sup'_lt_iff]; exact fun a _ => hf a

end SketchReal
