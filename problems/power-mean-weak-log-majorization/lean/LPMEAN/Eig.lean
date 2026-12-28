import LPMEAN.Pow

/-! Ordered eigenvalues: uniqueness, functional calculus, trace, determinant, Weyl monotonicity.
`eig_unique` follows `decreasingEigenvalues_eq_of_diagonalization` in github.com/marcotom/Negative-Power-Means
(MIT licence, commit 8d9452844a62864ff6fc54ee6f11473fde6d98cd). -/

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

namespace LPMEAN
variable {m : ℕ} {A B : Mat m}

/-- Index change between `eigDown` and Mathlib's `eigenvalues`. -/
noncomputable def ix (m : ℕ) : Fin m ≃ Fin m :=
  (finCongr (Fintype.card_fin m).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))

lemma eig_ix (hA : A.IsHermitian) (i : Fin m) : hA.eigenvalues (ix m i) = eigDown A i := by
  simp [eigDown, hA, IsHermitian.eigenvalues, ix]

lemma eig_anti (A : Mat m) : Antitone (eigDown A) := by
  intro i j hij
  by_cases h : A.IsHermitian
  · simp only [eigDown, h, dite_true]; exact h.eigenvalues₀_antitone hij
  · simp [eigDown, h]

lemma charpoly_eig (hA : A.IsHermitian) : A.charpoly = ∏ i, (X - C (eigDown A i : ℂ)) := by
  rw [hA.charpoly_eq, ← (ix m).prod_comp]; simp [eig_ix hA]

lemma eig_unique (hA : A.IsHermitian) {f : Fin m → ℝ} (hf : Antitone f)
    (h : A.charpoly = ∏ i, (X - C (f i : ℂ))) : eigDown A = f := by
  have key : ∀ g : Fin m → ℝ, Antitone g → A.charpoly = ∏ i, (X - C (g i : ℂ)) →
      (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn g := by
    intro g hg h
    have hr : A.charpoly.roots = Multiset.map (fun i => (g i : ℂ)) Finset.univ.val := by
      rw [h, roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero]
    simp_rw [hr, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hg.sortedGE_ofFn
  exact List.ofFn_injective
    ((key _ (eig_anti A) (charpoly_eig hA)).symm.trans (key f hf h))

lemma eig_congr (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) :
    eigDown A = eigDown B :=
  eig_unique hA (eig_anti B) (h.trans (charpoly_eig hB))

lemma eig_pos (hA : A.PosDef) (i : Fin m) : 0 < eigDown A i := by
  rw [← eig_ix hA.isHermitian]; exact hA.eigenvalues_pos _

lemma eig_mem (hA : A.IsHermitian) (i : Fin m) : eigDown A i ∈ spectrum ℝ A := by
  rw [← eig_ix hA]; exact hA.eigenvalues_mem_spectrum_real _

lemma eig_cfc (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : MonotoneOn f (spectrum ℝ A)) :
    eigDown (cfc f A) = fun i => f (eigDown A i) := by
  apply eig_unique (cfc_predicate f A)
  · intro i j hij; exact hf (eig_mem hA j) (eig_mem hA i) (eig_anti A hij)
  · rw [hA.charpoly_cfc_eq, ← (ix m).prod_comp]; simp [eig_ix hA]

lemma eig_rpow (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) (i : Fin m) :
    eigDown (A ^ t) i = eigDown A i ^ t := by
  rw [CFC.rpow_eq_cfc_real (sp hA).nonneg, eig_cfc hA.isHermitian]
  intro x hx y _ hxy
  exact Real.rpow_le_rpow ((sp hA).spectrum_pos hx).le hxy ht

lemma eig_smul (hA : A.PosDef) {c : ℝ} (hc : 0 < c) (i : Fin m) :
    eigDown (c • A) i = c * eigDown A i := by
  rw [← cfc_const_mul_id c A hA.isHermitian.isSelfAdjoint, eig_cfc hA.isHermitian]
  intro x _ y _ hxy; exact mul_le_mul_of_nonneg_left hxy hc.le

lemma trace_eig (hA : A.IsHermitian) : A.trace.re = ∑ i, eigDown A i := by
  rw [hA.trace_eq_sum_eigenvalues, ← (ix m).sum_comp]; simp [eig_ix hA]

lemma det_eig (hA : A.IsHermitian) : A.det.re = ∏ i, eigDown A i := by
  rw [hA.det_eq_prod_eigenvalues, ← (ix m).prod_comp]
  simp only [eig_ix hA, Complex.coe_algebraMap]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- `det` of a positive definite matrix as a real number. -/
noncomputable def rdet (A : Mat m) : ℝ := A.det.re

lemma det_real (hA : A.IsHermitian) : A.det = (rdet A : ℂ) := by
  rw [rdet, det_eig hA, hA.det_eq_prod_eigenvalues, ← (ix m).prod_comp]
  simp [eig_ix hA]

lemma rdet_pos (hA : A.PosDef) : 0 < rdet A := by
  rw [rdet, det_eig hA.isHermitian]; exact Finset.prod_pos fun i _ => eig_pos hA i

lemma rdet_rpow (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) : rdet (A ^ t) = rdet A ^ t := by
  rw [rdet, rdet, det_eig hA.isHermitian, det_eig (pd_rpow hA t).isHermitian,
    ← Real.finsetProd_rpow _ _ fun i _ => (eig_pos hA i).le]
  exact Finset.prod_congr rfl fun i _ => eig_rpow hA ht i

lemma rdet_mul3 (hA : A.PosDef) (hB : B.PosDef) : rdet (A * B * A) = rdet A * rdet B * rdet A := by
  rw [rdet, det_mul, det_mul, det_real hA.isHermitian, det_real hB.isHermitian]
  norm_cast

lemma rdet_inv (hA : A.PosDef) : rdet A⁻¹ = (rdet A)⁻¹ := by
  rw [rdet, det_nonsing_inv, det_real hA.isHermitian, Ring.inverse_eq_inv', ← Complex.ofReal_inv,
    Complex.ofReal_re]

/-- Spectral decomposition in decreasing order, as a quadratic form. -/
lemma quad (hA : A.IsHermitian) : ∃ U : Mat m, Uᴴ * U = 1 ∧
    A = Uᴴ * diagonal (fun i => (eigDown A i : ℂ)) * U := by
  let V : Mat m := hA.eigenvectorUnitary
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hs : A = V * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Vᴴ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨Vᴴ.submatrix (ix m) id, ?_, ?_⟩
  · rw [conjTranspose_submatrix, conjTranspose_conjTranspose, submatrix_mul_equiv, hV',
      submatrix_one _ Function.injective_id]
  · have hd : diagonal (fun i => (eigDown A i : ℂ))
        = (diagonal (fun i => (hA.eigenvalues i : ℂ))).submatrix (ix m) (ix m) := by
      rw [submatrix_diagonal_equiv]; congr 1; ext1 i; simp [eig_ix hA]
    rw [hd, conjTranspose_submatrix, conjTranspose_conjTranspose, submatrix_mul_equiv,
      submatrix_mul_equiv, ← hs, submatrix_id_id]

lemma quad_form (d : Fin m → ℝ) (U : Mat m) (v : Fin m → ℂ) :
    (star v ⬝ᵥ (Uᴴ * diagonal (fun i => (d i : ℂ)) * U) *ᵥ v).re
      = ∑ i, d i * Complex.normSq ((U *ᵥ v) i) := by
  have : star v ⬝ᵥ (Uᴴ * diagonal (fun i => (d i : ℂ)) * U) *ᵥ v
      = star (U *ᵥ v) ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ (U *ᵥ v)) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [this, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply]
  simp [Complex.normSq_apply]; ring

/-- Weyl monotonicity of the ordered eigenvalues. -/
lemma eig_mono (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A ≤ B) (i : Fin m) :
    eigDown A i ≤ eigDown B i := by
  obtain ⟨U, hU, eA⟩ := quad hA
  obtain ⟨W, hW, eB⟩ := quad hB
  let M : Mat m := fun j => if j < i then W j else if i < j then U j else 0
  have hM : M.det = 0 := det_eq_zero_of_row_eq_zero i fun k => by simp [M]
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 hM
  have h1 : ∀ j, j < i → (W *ᵥ v) j = 0 := fun j hj => by
    have := congrFun hMv j; simpa [M, mulVec, hj] using this
  have h2 : ∀ j, i < j → (U *ᵥ v) j = 0 := fun j hj => by
    have := congrFun hMv j; simpa [M, mulVec, hj, hj.not_gt] using this
  have hn : ∀ U : Mat m, Uᴴ * U = 1 →
      ∑ j, Complex.normSq ((U *ᵥ v) j) = (star v ⬝ᵥ v).re := fun U hU => by
    have := quad_form (fun _ => 1) U v
    simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, hU, one_mulVec, one_mul] at this
    exact this.symm
  have hp : 0 < (star v ⬝ᵥ v).re := by
    have := dotProduct_star_self_pos_iff.2 hv
    exact (Complex.lt_def.1 this).1
  have hq : (star v ⬝ᵥ A *ᵥ v).re ≤ (star v ⬝ᵥ B *ᵥ v).re := by
    have := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg v
    rw [sub_mulVec, dotProduct_sub] at this
    simpa using (Complex.le_def.1 this).1
  have a1 : eigDown A i * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ A *ᵥ v).re := by
    rw [← hn U hU, Finset.mul_sum]
    conv_rhs => rw [eA]
    rw [quad_form]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_or_ge i j with hj | hj
    · simp [h2 j hj]
    · exact mul_le_mul_of_nonneg_right (eig_anti A hj) (Complex.normSq_nonneg _)
  have a2 : (star v ⬝ᵥ B *ᵥ v).re ≤ eigDown B i * (star v ⬝ᵥ v).re := by
    rw [← hn W hW, Finset.mul_sum]
    conv_lhs => rw [eB]
    rw [quad_form]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_or_ge j i with hj | hj
    · simp [h1 j hj]
    · exact mul_le_mul_of_nonneg_right (eig_anti B hj) (Complex.normSq_nonneg _)
  exact le_of_mul_le_mul_right (a1.trans (hq.trans a2)) hp

end LPMEAN
