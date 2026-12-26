import RitzEnd.Index

/-! Forms, diagonalisation, block matrices and eigenvalue lists. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix
open scoped ComplexOrder

noncomputable section

/-! ## Forms -/

/-- The squared Euclidean norm of a coordinate vector. -/
def nsq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem nsq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nsq_pos {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) : 0 < nsq x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

section Forms

variable {ι η : Type*} [Fintype ι] [Fintype η]

theorem form_add (A B : Matrix ι ι ℂ) (x : ι → ℂ) : form (A + B) x = form A x + form B x := by
  simp [form, Matrix.add_mulVec, dotProduct_add]

theorem form_sub (A B : Matrix ι ι ℂ) (x : ι → ℂ) : form (A - B) x = form A x - form B x := by
  simp [form, Matrix.sub_mulVec, dotProduct_sub]

theorem form_neg (A : Matrix ι ι ℂ) (x : ι → ℂ) : form (-A) x = -form A x := by
  simp [form, Matrix.neg_mulVec, dotProduct_neg]

theorem form_zero (x : ι → ℂ) : form (0 : Matrix ι ι ℂ) x = 0 := by
  simp [form]

theorem form_smul (r : ℝ) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    form ((r : ℂ) • A) x = r * form A x := by
  simp [form, Matrix.smul_mulVec, dotProduct_smul]

theorem form_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    form (∑ j ∈ s, A j) x = ∑ j ∈ s, form (A j) x := by
  simp [form, Matrix.sum_mulVec, dotProduct_sum]

theorem form_at_zero (A : Matrix ι ι ℂ) : form A 0 = 0 := by
  simp [form]

theorem form_diagonal [DecidableEq ι] (w : ι → ℝ) (x : ι → ℂ) :
    form (Matrix.diagonal fun i => (w i : ℂ)) x = ∑ i, w i * ‖x i‖ ^ 2 := by
  simp only [form, dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem form_one [DecidableEq ι] (x : ι → ℂ) : form (1 : Matrix ι ι ℂ) x = nsq x := by
  have h : (1 : Matrix ι ι ℂ) = Matrix.diagonal fun _ => ((1 : ℝ) : ℂ) := by simp
  rw [h, form_diagonal]
  simp [nsq]

theorem form_sandwich (A : Matrix ι ι ℂ) (B : Matrix ι η ℂ) (x : η → ℂ) :
    form (Bᴴ * A * B) x = form A (B *ᵥ x) := by
  unfold form
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem form_gram [DecidableEq ι] (B : Matrix ι η ℂ) (x : η → ℂ) :
    form (Bᴴ * B) x = nsq (B *ᵥ x) := by
  have h := form_sandwich (1 : Matrix ι ι ℂ) B x
  rwa [Matrix.mul_one, form_one] at h

theorem form_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι → ℂ) : 0 ≤ form A x :=
  hA.re_dotProduct_nonneg x

theorem isometry_nsq [DecidableEq ι] [DecidableEq η] (A : Matrix ι η ℂ) (hA : Aᴴ * A = 1)
    (v : η → ℂ) : nsq (A *ᵥ v) = nsq v := by
  rw [← form_gram, hA, form_one]

theorem isometry_adjoint_le [DecidableEq ι] [DecidableEq η] (A : Matrix ι η ℂ) (hA : Aᴴ * A = 1)
    (x : ι → ℂ) : nsq (Aᴴ *ᵥ x) ≤ nsq x := by
  have h := nsq_nonneg ((1 - A * Aᴴ) *ᵥ x)
  have hP : A * Aᴴ * (A * Aᴴ) = A * Aᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]
  have hg : (1 - A * Aᴴ)ᴴ * (1 - A * Aᴴ) = 1 - (Aᴴ)ᴴ * Aᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hP, sub_self, sub_zero]
  rw [← form_gram, hg, form_sub, form_one, form_gram] at h
  linarith

/-! ## Diagonal form of the index -/

theorem herm_diag [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    ∃ (U : Matrix ι ι ℂ) (w : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ :=
  ⟨(hH.eigenvectorUnitary : Matrix ι ι ℂ), hH.eigenvalues,
    Unitary.coe_star_mul_self hH.eigenvectorUnitary,
    Unitary.coe_mul_star_self hH.eigenvectorUnitary,
    hH.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)⟩

theorem form_of_diag [DecidableEq ι] {H U : Matrix ι ι ℂ} {w : ι → ℝ}
    (hd : H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ) (x : ι → ℂ) :
    form H x = ∑ i, w i * ‖(Uᴴ *ᵥ x) i‖ ^ 2 := by
  have h : H = (Uᴴ)ᴴ * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hd
  rw [h, form_sandwich, form_diagonal]

theorem formIndex_of_diag [DecidableEq ι] {H U : Matrix ι ι ℂ} {w : ι → ℝ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hd : H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ) (s t : ℝ) :
    formIndex (fun x => s * form H x - t * nsq x) =
      Fintype.card {i : ι // 0 < s * w i - t} := by
  let e := matrixEquiv Uᴴ U hU₁ hU₂
  have hform : (fun x => s * form H x - t * nsq x) =
      fun x => ∑ i, (s * w i - t) * ‖e x i‖ ^ 2 := by
    funext x
    have he : ∀ i, e x i = (Uᴴ *ᵥ x) i := fun _ => rfl
    have hn : nsq x = ∑ i, ‖(Uᴴ *ᵥ x) i‖ ^ 2 :=
      (isometry_nsq Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU₂) x).symm
    simp only [he, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [form_of_diag hd, hn]
  rw [hform, formIndex_comp_equiv (fun y => ∑ i, (s * w i - t) * ‖y i‖ ^ 2) e,
    formIndex_diag_sum]

theorem formIndex_form_of_diag [DecidableEq ι] {H U : Matrix ι ι ℂ} {w : ι → ℝ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hd : H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ) :
    formIndex (form H) = Fintype.card {i : ι // 0 < w i} := by
  have h := formIndex_of_diag hU₁ hU₂ hd 1 0
  simpa using h

/-- Positive and negative directions of a Hermitian form cannot exceed the dimension. -/
theorem formIndex_pos_neg [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (t : ℝ)
    (ht : 0 ≤ t) :
    formIndex (fun x => 1 * form H x - t * nsq x) +
      formIndex (fun x => (-1) * form H x - t * nsq x) ≤ Fintype.card ι := by
  classical
  obtain ⟨U, w, hU₁, hU₂, hd⟩ := herm_diag H hH
  rw [formIndex_of_diag hU₁ hU₂ hd, formIndex_of_diag hU₁ hU₂ hd,
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith

/-! ## Block matrices -/

theorem form_blocks_diag (A : Matrix ι ι ℂ) (D : Matrix η η ℂ) (x : ι ⊕ η → ℂ) :
    form (Matrix.fromBlocks A 0 0 D) x =
      form A (fun i => x (Sum.inl i)) + form D (fun i => x (Sum.inr i)) := by
  simp [form, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_def]

theorem formIndex_blocks_diag [DecidableEq ι] [DecidableEq η] (A : Matrix ι ι ℂ)
    (D : Matrix η η ℂ) (hA : A.IsHermitian) (hD : D.IsHermitian) :
    formIndex (form (Matrix.fromBlocks A 0 0 D)) = formIndex (form A) + formIndex (form D) := by
  classical
  obtain ⟨U, a, hU₁, hU₂, hda⟩ := herm_diag A hA
  obtain ⟨V, b, hV₁, hV₂, hdb⟩ := herm_diag D hD
  have h1 : Matrix.fromBlocks Uᴴ 0 0 Vᴴ * Matrix.fromBlocks U 0 0 V = 1 := by
    simp [Matrix.fromBlocks_multiply, hU₁, hV₁]
  have h2 : Matrix.fromBlocks U 0 0 V * Matrix.fromBlocks Uᴴ 0 0 Vᴴ = 1 := by
    simp [Matrix.fromBlocks_multiply, hU₂, hV₂]
  let e := matrixEquiv _ _ h1 h2
  have hform : form (Matrix.fromBlocks A 0 0 D) =
      fun x => ∑ i, Sum.elim a b i * ‖e x i‖ ^ 2 := by
    funext x
    have hl : ∀ i, e x (Sum.inl i) = (Uᴴ *ᵥ fun j => x (Sum.inl j)) i := by
      intro i
      change (Matrix.fromBlocks Uᴴ 0 0 Vᴴ *ᵥ x) (Sum.inl i) = _
      simp [Matrix.fromBlocks_mulVec, Function.comp_def]
    have hr : ∀ i, e x (Sum.inr i) = (Vᴴ *ᵥ fun j => x (Sum.inr j)) i := by
      intro i
      change (Matrix.fromBlocks Uᴴ 0 0 Vᴴ *ᵥ x) (Sum.inr i) = _
      simp [Matrix.fromBlocks_mulVec, Function.comp_def]
    rw [form_blocks_diag, Fintype.sum_sum_type, form_of_diag hda, form_of_diag hdb]
    simp only [Sum.elim_inl, Sum.elim_inr, hl, hr]
  rw [hform, formIndex_comp_equiv (fun y => ∑ i, Sum.elim a b i * ‖y i‖ ^ 2) e,
    formIndex_diag_sum, formIndex_form_of_diag hU₁ hU₂ hda, formIndex_form_of_diag hV₁ hV₂ hdb,
    Fintype.card_congr (Equiv.subtypeSum (p := fun i : ι ⊕ η => 0 < Sum.elim a b i)),
    Fintype.card_sum]
  rfl

theorem formIndex_blocks_elim [DecidableEq ι] [DecidableEq η] (A AI : Matrix ι ι ℂ)
    (B : Matrix ι η ℂ) (D : Matrix η η ℂ) (hA : A.IsHermitian) (hD : D.IsHermitian)
    (hL : AI * A = 1) (hR : A * AI = 1) :
    formIndex (form (Matrix.fromBlocks A B Bᴴ D)) =
      formIndex (form A) + formIndex (form (D - Bᴴ * AI * B)) := by
  have hAI : AI.IsHermitian := by
    have h : AIᴴ * A = 1 := by
      have := congrArg Matrix.conjTranspose hR
      rwa [Matrix.conjTranspose_mul, hA.eq, Matrix.conjTranspose_one] at this
    calc AIᴴ = AIᴴ * (A * AI) := by rw [hR, Matrix.mul_one]
      _ = AI := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  have hC : (D - Bᴴ * AI * B).IsHermitian :=
    hD.sub (Matrix.isHermitian_conjTranspose_mul_mul B hAI)
  rw [schur_upper_index A AI B D hAI hL hR, formIndex_blocks_diag A _ hA hC]

theorem formIndex_blocks_swap (A : Matrix ι ι ℂ) (B : Matrix ι η ℂ) (C : Matrix η ι ℂ)
    (D : Matrix η η ℂ) :
    formIndex (form (Matrix.fromBlocks D C B A)) =
      formIndex (form (Matrix.fromBlocks A B C D)) := by
  let e : (ι ⊕ η → ℂ) ≃ₗ[ℂ] (η ⊕ ι → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.sumComm η ι)
  have h : form (Matrix.fromBlocks A B C D) = fun x => form (Matrix.fromBlocks D C B A) (e x) := by
    funext x
    have h1 : (fun i => e x (Sum.inl i)) = fun i => x (Sum.inr i) := rfl
    have h2 : (fun i => e x (Sum.inr i)) = fun i => x (Sum.inl i) := rfl
    simp only [form, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, h1, h2]
    rw [add_comm, add_comm (C *ᵥ fun i => x (Sum.inl i)), add_comm (A *ᵥ fun i => x (Sum.inl i))]
    all_goals rfl
  rw [h, formIndex_comp_equiv]

/-- Composing with a linear map that has a right inverse does not change the index. -/
theorem formIndex_comp_surj (F : (ι → ℂ) → ℝ) (hF : F 0 = 0) (f : (η → ℂ) →ₗ[ℂ] (ι → ℂ))
    (g : (ι → ℂ) →ₗ[ℂ] (η → ℂ)) (hfg : ∀ y, f (g y) = y) :
    formIndex (fun x => F (f x)) = formIndex F := by
  apply le_antisymm
  · apply formIndex_le_of_dim
    intro S hS
    have hinj : Function.Injective (f.comp S.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hx0
      have hv : (x : η → ℂ) ≠ 0 := fun h => hx0 (Subtype.ext h)
      have h := hS x x.property hv
      have hfx : f x = 0 := hx
      rw [hfx, hF] at h
      exact lt_irrefl _ h
    have h := dim_le_formIndex (F := F) (LinearMap.range (f.comp S.subtype)) (by
      rintro _ ⟨x, rfl⟩ hx0
      exact hS x x.property (fun h => hx0 (by
        have : x = 0 := Subtype.ext h
        rw [this, map_zero])))
    rwa [LinearMap.finrank_range_of_inj hinj] at h
  · apply formIndex_le_of_dim
    intro S hS
    have hinj : Function.Injective (g.comp S.subtype) := by
      intro x y h
      apply Subtype.ext
      have := congrArg f h
      simpa [hfg] using this
    have h := dim_le_formIndex (F := fun x => F (f x)) (LinearMap.range (g.comp S.subtype)) (by
      rintro _ ⟨x, rfl⟩ hx0
      have hx : (x : ι → ℂ) ≠ 0 := fun h => hx0 (by
        have : x = 0 := Subtype.ext h
        rw [this, map_zero])
      simpa [hfg] using hS x x.property hx)
    rwa [LinearMap.finrank_range_of_inj hinj] at h

/-- The bordered matrix with diagonal blocks `sigma I` and `J`, eliminated both ways. -/
theorem bordered_count [DecidableEq ι] [DecidableEq η] (W : Matrix ι η ℂ) (J JI : Matrix η η ℂ)
    (hJ : J.IsHermitian) (hL : JI * J = 1) (hR : J * JI = 1) (σ : ℝ) (hσ : 0 < σ) :
    formIndex (form (-J)) + formIndex (fun x => form (W * JI * Wᴴ) x - σ * nsq x) =
      formIndex (form (Wᴴ * W - (σ : ℂ) • J)) := by
  let S : Matrix ι ι ℂ := ((-σ : ℝ) : ℂ) • 1
  let SI : Matrix ι ι ℂ := ((-σ⁻¹ : ℝ) : ℂ) • 1
  have hS : S.IsHermitian := by
    simp [S, Matrix.IsHermitian, Matrix.conjTranspose_smul]
  have hc : ((-σ⁻¹ : ℝ) : ℂ) * ((-σ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, neg_mul_neg, inv_mul_cancel₀ hσ.ne', Complex.ofReal_one]
  have hS₁ : SI * S = 1 := by
    simp only [S, SI, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [mul_comm, hc, one_smul]
  have hS₂ : S * SI = 1 := by
    simp only [S, SI, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [hc, one_smul]
  have h1 := formIndex_blocks_elim S SI (-W) (-J) hS hJ.neg hS₁ hS₂
  have h2 := formIndex_blocks_elim (-J) (-JI) (-W)ᴴ S hJ.neg hS
    (by rw [neg_mul_neg, hL]) (by rw [neg_mul_neg, hR])
  rw [Matrix.conjTranspose_conjTranspose, formIndex_blocks_swap, h1] at h2
  have hS0 : formIndex (form S) = 0 := by
    apply Nat.le_zero.1
    apply formIndex_le_of_dim
    intro T hT
    have : T = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have h := hT x hx hx0
      rw [show S = ((-σ : ℝ) : ℂ) • 1 from rfl, form_smul, form_one] at h
      have := mul_nonneg hσ.le (nsq_nonneg x)
      linarith
    simp [this]
  have hc1 : -J - (-W)ᴴ * SI * -W = ((σ⁻¹ : ℝ) : ℂ) • (Wᴴ * W - (σ : ℂ) • J) := by
    have hcc : ((σ⁻¹ : ℝ) : ℂ) * (σ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hσ.ne', Complex.ofReal_one]
    rw [smul_sub, smul_smul, hcc, one_smul]
    simp only [SI, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Complex.ofReal_neg, neg_smul, smul_neg]
    module
  have hc2 : form (S - -W * -JI * (-W)ᴴ) = fun x => form (W * JI * Wᴴ) x - σ * nsq x := by
    funext x
    have h : S - -W * -JI * (-W)ᴴ = W * JI * Wᴴ + ((-σ : ℝ) : ℂ) • 1 := by
      simp only [S, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    rw [h, form_add, form_smul, form_one]
    ring
  have hs : formIndex (form (((σ⁻¹ : ℝ) : ℂ) • (Wᴴ * W - (σ : ℂ) • J))) =
      formIndex (form (Wᴴ * W - (σ : ℂ) • J)) := by
    have h : form (((σ⁻¹ : ℝ) : ℂ) • (Wᴴ * W - (σ : ℂ) • J)) =
        fun x => σ⁻¹ * form (Wᴴ * W - (σ : ℂ) • J) x := funext fun x => form_smul _ _ _
    rw [h, formIndex_scale _ (inv_pos.2 hσ)]
  rw [hS0, hc1, hc2, hs, zero_add] at h2
  exact h2.symm

end Forms

/-! ## Lists of eigenvalues -/

theorem above_ofFn {n : ℕ} (f : Fin n → ℝ) (t : ℝ) :
    above (List.ofFn f) t = Fintype.card {i : Fin n // t < f i} := by
  rw [above, List.ofFn_eq_map, List.filter_map, List.length_map, Fintype.card_subtype]
  rfl

theorem eigs_diag {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) :
    ∃ (U : Mat n n) (w : Fin n → ℝ), eigs H hH = List.ofFn w ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ := by
  obtain ⟨U, w, _, hw, hU₁, hU₂, hd⟩ := K3.sp_diag H hH
  refine ⟨U, w, ?_, hU₁, hU₂, hd⟩
  apply List.ext_getElem
  · rw [K3.eigs_length, List.length_ofFn]
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    have h := hw ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ h1] at h
    rw [h, List.getElem_ofFn]

theorem above_eigs {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) (t : ℝ) :
    above (eigs H hH) t = formIndex (fun x => 1 * form H x - t * nsq x) := by
  obtain ⟨U, w, he, hU₁, hU₂, hd⟩ := eigs_diag H hH
  rw [he, above_ofFn, formIndex_of_diag hU₁ hU₂ hd]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    rw [one_mul, sub_pos])

theorem above_neg_eigs {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) (t : ℝ) :
    above ((eigs H hH).map Neg.neg) t = formIndex (fun x => (-1) * form H x - t * nsq x) := by
  obtain ⟨U, w, he, hU₁, hU₂, hd⟩ := eigs_diag H hH
  rw [he, List.map_ofFn, above_ofFn, formIndex_of_diag hU₁ hU₂ hd]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    rw [neg_one_mul, sub_pos]; rfl)

theorem above_eigs_zero {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) :
    above (eigs H hH) 0 = formIndex (form H) := by
  rw [above_eigs]
  congr 1
  funext x
  ring

theorem above_neg_eigs_zero {n : ℕ} (H : Mat n n) (hH : H.IsHermitian) :
    above ((eigs H hH).map Neg.neg) 0 = formIndex (form (-H)) := by
  rw [above_neg_eigs]
  congr 1
  funext x
  rw [form_neg]
  ring

end
end OMA.S_g_knyazev_argentati_sine.Endpoint
