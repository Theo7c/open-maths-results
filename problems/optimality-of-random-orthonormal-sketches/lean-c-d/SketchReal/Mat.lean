import SketchReal.Meas
import SketchReal.Gauss2

/-! Copied from `SKETCH/Mat` (Theo7c/open-maths-results, Apache 2.0), with one
statement strengthened (`exists_proj'`). Matrix helpers: square roots, extension of orthonormal frames, complements. -/

open Matrix WithLp Module MeasureTheory
open scoped ComplexOrder

namespace SketchReal

/-- Squared Frobenius norm. -/
def frobSq {𝕜 : Type} [RCLike 𝕜] {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

theorem frobSq_nonneg {𝕜 : Type} [RCLike 𝕜] {m n : Type} [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) : 0 ≤ frobSq M := by unfold frobSq; positivity

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section
open scoped MatrixOrder Matrix.Norms.L2Operator
theorem exists_sqrt {S : Matrix κ κ 𝕜} (h : S.PosSemidef) : ∃ Y : Matrix κ κ 𝕜, S = Yᴴ * Y :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
end

theorem frobSq_eq (M : Matrix ι κ 𝕜) : ((frobSq M : ℝ) : 𝕜) = (Mᴴ * M).trace := by
  simp only [frobSq, trace, diag, mul_apply, conjTranspose_apply, RCLike.star_def,
    RCLike.conj_mul]
  push_cast
  exact Finset.sum_comm

theorem frobSq_eq' (M : Matrix ι κ 𝕜) : ((frobSq M : ℝ) : 𝕜) = (M * Mᴴ).trace := by
  rw [frobSq_eq, trace_mul_comm]

theorem frobSq_unitary_mul {ρ : Type} [Fintype ρ] [DecidableEq ρ] (J : Matrix ρ ι 𝕜)
    (hJ : Jᴴ * J = 1) (M : Matrix ι κ 𝕜) : frobSq (J * M) = frobSq M := by
  have : ((frobSq (J * M) : ℝ) : 𝕜) = (frobSq M : ℝ) := by
    rw [frobSq_eq, frobSq_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ,
      Matrix.one_mul]
  exact_mod_cast this

theorem frobSq_conjTranspose (M : Matrix ι κ 𝕜) : frobSq Mᴴ = frobSq M := by
  have : ((frobSq Mᴴ : ℝ) : 𝕜) = (frobSq M : ℝ) := by
    rw [frobSq_eq, frobSq_eq', conjTranspose_conjTranspose]
  exact_mod_cast this

theorem frobSq_mul_unitary {ρ : Type} [Fintype ρ] [DecidableEq ρ] (J : Matrix ρ κ 𝕜)
    (hJ : Jᴴ * J = 1) (M : Matrix ι κ 𝕜) : frobSq (M * Jᴴ) = frobSq M := by
  rw [← frobSq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    frobSq_unitary_mul J hJ, frobSq_conjTranspose]

/-- Parallelogram inequality in the form used for the reflections. -/
theorem frobSq_pair (A B G : Matrix ι κ 𝕜) :
    frobSq (A - B) ≤ 2 * (frobSq (A - G) + frobSq (B - G)) := by
  simp only [frobSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h : ‖(A - B) i j‖ ≤ ‖(A - G) i j‖ + ‖(B - G) i j‖ := by
    have : (A - B) i j = (A - G) i j - (B - G) i j := by simp
    rw [this]; exact norm_sub_le _ _
  nlinarith [sq_nonneg (‖(A - G) i j‖ - ‖(B - G) i j‖), norm_nonneg ((A - B) i j)]

theorem orth_cols (C : Matrix ι κ 𝕜) :
    Cᴴ * C = 1 ↔ Orthonormal 𝕜 (fun j => (toLp 2 (fun i => C i j) : EuclideanSpace 𝕜 ι)) := by
  rw [orthonormal_iff_ite, ← Matrix.ext_iff]
  refine forall₂_congr fun a b => ?_
  rw [Matrix.one_apply, mul_apply, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, mul_comm]

/-- An orthonormal frame extends to a unitary matrix with the frame in prescribed columns. -/
theorem extend_frame (f : κ → ι) (hf : Function.Injective f) (C : Matrix ι κ 𝕜)
    (h : Cᴴ * C = 1) : ∃ V : unitaryGroup ι 𝕜, ∀ i j, V.1 i (f j) = C i j := by
  let c : κ → EuclideanSpace 𝕜 ι := fun j => toLp 2 (fun i => C i j)
  have hc : Orthonormal 𝕜 c := (orth_cols C).1 h
  let v : ι → EuclideanSpace 𝕜 ι := Function.extend f c 0
  have hv : Orthonormal 𝕜 ((Set.range f).domRestrict v) := by
    have : (Set.range f).domRestrict v = c ∘ (Equiv.ofInjective f hf).symm := by
      funext ⟨i, j, hj⟩
      subst hj
      have : (Equiv.ofInjective f hf).symm ⟨f j, j, rfl⟩ = j := by
        rw [Equiv.symm_apply_eq]; rfl
      simp only [Function.comp, this]
      exact hf.extend_apply c 0 j
    rw [this]
    exact hc.comp _ (Equiv.injective _)
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let V : Matrix ι ι 𝕜 := Matrix.of fun i j => b j i
  have hV : Vᴴ * V = 1 := (orth_cols V).2 b.orthonormal
  refine ⟨⟨V, mem_unitaryGroup_iff'.2 hV⟩, fun i j => ?_⟩
  change b (f j) i = _
  rw [hb _ ⟨j, rfl⟩]
  change (Function.extend f c 0 (f j)) i = _
  rw [hf.extend_apply]

/-- Two orthonormal frames of the same size differ by a unitary matrix. -/
theorem frame_trans (C D : Matrix ι κ 𝕜) (hC : Cᴴ * C = 1) (hD : Dᴴ * D = 1) :
    ∃ V : unitaryGroup ι 𝕜, V.1 * C = D := by
  have hcard : Fintype.card κ ≤ Fintype.card ι := by
    have := ((orth_cols C).1 hC).linearIndependent.fintype_card_le_finrank
    simpa using this
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨V, hV⟩ := extend_frame f f.injective C hC
  obtain ⟨W, hW⟩ := extend_frame f f.injective D hD
  refine ⟨W * V⁻¹, ?_⟩
  have e1 : C = V.1 * (1 : Matrix ι ι 𝕜).submatrix id f := by
    ext i j; simp [← hV, mul_apply, one_apply]
  have e2 : D = W.1 * (1 : Matrix ι ι 𝕜).submatrix id f := by
    ext i j; simp [← hW, mul_apply, one_apply]
  have e3 : (W * V⁻¹).1 = W.1 * (V.1)ᴴ := rfl
  have e4 : (V.1)ᴴ * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
  rw [e3, Matrix.mul_assoc]
  conv_lhs => rw [e1]
  rw [← Matrix.mul_assoc (V.1)ᴴ, e4, Matrix.one_mul, ← e2]

/-- Orthonormal vectors orthogonal to the columns of `Ω`. -/
theorem exists_compl {l p : ℕ} (Ω : Matrix ι (Fin l) 𝕜) (h : p + l ≤ Fintype.card ι) :
    ∃ C : Matrix ι (Fin p) 𝕜, Cᴴ * C = 1 ∧ Cᴴ * Ω = 0 := by
  let w : Fin l → EuclideanSpace 𝕜 ι := fun j => toLp 2 (fun i => Ω i j)
  let S := Submodule.span 𝕜 (Set.range w)
  have h1 : finrank 𝕜 S ≤ l := (finrank_range_le_card (R := 𝕜) w).trans (by simp)
  have h2 := S.finrank_add_finrank_orthogonal
  have h3 : p ≤ finrank 𝕜 Sᗮ := by rw [finrank_euclideanSpace] at h2; omega
  let b := stdOrthonormalBasis 𝕜 Sᗮ
  refine ⟨Matrix.of fun i j => (b (Fin.castLE h3 j) : EuclideanSpace 𝕜 ι) i, ?_, ?_⟩
  · rw [orth_cols]
    exact (b.orthonormal.comp_linearIsometry Sᗮ.subtypeₗᵢ).comp _ (Fin.castLE_injective h3)
  · ext a j
    have := (Submodule.mem_orthogonal S _).1 (b (Fin.castLE h3 a)).2 (w j)
      (Submodule.subset_span ⟨j, rfl⟩)
    rw [← inner_conj_symm, map_eq_zero, EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [mul_apply, dotProduct, w, mul_comm] using this

theorem gram_psd {ρ : Type} [Fintype ρ] (H : Matrix ρ κ 𝕜) : (Hᴴ * H).PosSemidef :=
  posSemidef_conjTranspose_mul_self H

/-- Orthonormalisation. -/
theorem exists_orth {ρ : Type} [Fintype ρ] [DecidableEq ρ] (H : Matrix ρ κ 𝕜)
    (h : IsUnit (Hᴴ * H).det) :
    ∃ T : Matrix κ κ 𝕜, IsUnit T.det ∧ (H * T)ᴴ * (H * T) = 1 := by
  obtain ⟨Y, hY⟩ := exists_sqrt (gram_psd H)
  have hy : IsUnit Y.det := by
    rw [hY, det_mul] at h; exact isUnit_of_mul_isUnit_right h
  refine ⟨Y⁻¹, (isUnit_nonsing_inv_det Y hy), ?_⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ, hY, Matrix.mul_assoc,
    mul_nonsing_inv Y hy, Matrix.mul_one, conjTranspose_nonsing_inv,
    nonsing_inv_mul _ (by rw [det_conjTranspose]; exact hy.star)]

/-- Complement of the columns of an injective `H`, with the resolution of the identity. -/
theorem exists_proj' (H : Matrix ι κ 𝕜) (h : IsUnit (Hᴴ * H).det) :
    ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (C : Matrix ι ρ 𝕜),
      Fintype.card ρ + Fintype.card κ = Fintype.card ι ∧ Cᴴ * C = 1 ∧ Cᴴ * H = 0 ∧
      ∀ x : ι → 𝕜, ∃ c, x - C *ᵥ (Cᴴ *ᵥ x) = H *ᵥ c := by
  obtain ⟨T, hTu, hT⟩ := exists_orth H h
  have hcard : Fintype.card κ ≤ Fintype.card ι := by
    have := ((orth_cols _).1 hT).linearIndependent.fintype_card_le_finrank
    simpa using this
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨V, hV⟩ := extend_frame f f.injective _ hT
  have hV1 : V.1ᴴ * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
  have hV2 : V.1 * V.1ᴴ = 1 := mem_unitaryGroup_iff.1 V.2
  classical
  let C : Matrix ι {i // i ∉ Set.range f} 𝕜 := V.1.submatrix id Subtype.val
  refine ⟨{i // i ∉ Set.range f}, inferInstance, inferInstance, C, ?_, ?_, ?_, fun x => ?_⟩
  · have h1 := Fintype.card_subtype_compl (fun i => i ∈ Set.range f)
    have h2 : Fintype.card {i // i ∈ Set.range f} = Fintype.card κ :=
      (Fintype.card_congr (Equiv.ofInjective f f.injective)).symm
    have h3 : Fintype.card {i // i ∉ Set.range f} = Fintype.card ι - Fintype.card κ := by
      rw [← h2, ← h1]
    omega
  · ext a b
    have := congrFun (congrFun hV1 a.1) b.1
    simpa [C, mul_apply, one_apply, Subtype.ext_iff] using this
  · have h0 : Cᴴ * (H * T) = 0 := by
      ext a b
      have h1 := congrFun (congrFun hV1 a.1) (f b)
      have h2 : a.1 ≠ f b := fun e => a.2 ⟨b, e.symm⟩
      rw [mul_apply, one_apply_ne h2] at h1
      rw [mul_apply, Matrix.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun i _ => by rw [hV]; rfl
    calc Cᴴ * H = Cᴴ * (H * T) * T⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hTu, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  · refine ⟨T *ᵥ ((H * T)ᴴ *ᵥ x), ?_⟩
    have key : (H * T) * (H * T)ᴴ + C * Cᴴ = 1 := by
      rw [← hV2]
      ext a b
      simp only [Matrix.add_apply, mul_apply, conjTranspose_apply]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ Set.range f)
        (fun i => V.1 a i * star (V.1 b i))]
      have e := (Equiv.ofInjective f f.injective).sum_comp
        (fun i : Set.range f => V.1 a i * star (V.1 b i))
      simp only [Equiv.ofInjective_apply, hV] at e
      refine congrArg₂ (· + ·) (Eq.trans e ?_) rfl
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, sub_eq_iff_eq_add,
      ← add_mulVec, key, one_mulVec]

theorem exists_proj (H : Matrix ι κ 𝕜) (h : IsUnit (Hᴴ * H).det) :
    ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (C : Matrix ι ρ 𝕜),
      Fintype.card ρ + Fintype.card κ = Fintype.card ι ∧ Cᴴ * C = 1 ∧
      ∀ x : ι → 𝕜, ∃ c, x - C *ᵥ (Cᴴ *ᵥ x) = H *ᵥ c := by
  obtain ⟨ρ, h1, h2, C, h3, h4, -, h5⟩ := exists_proj' H h
  exact ⟨ρ, h1, h2, C, h3, h4, h5⟩

theorem meas_frob {X : Type*} [MeasurableSpace X] {f : X → Matrix ι κ 𝕜} (hf : Measurable f) :
    Measurable fun x => frobSq (f x) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => hf.eval_matrix.norm.pow_const 2

theorem meas_unitary : Measurable (fun U : unitaryGroup ι 𝕜 => U.1) := measurable_subtype_coe

theorem meas_unitary_inv : Measurable (fun U : unitaryGroup ι 𝕜 => (U⁻¹).1) :=
  meas_star meas_unitary

end SketchReal
