import BLOCK.Defs
namespace BLOCK
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rows of `A` on `γ`, rows of the identity elsewhere. -/
def Dr (γ : Finset ι) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i ∈ γ then A i j else (1 : Matrix ι ι ℝ) i j

lemma det_Dr (A : Matrix ι ι ℝ) (γ : Finset ι) : (Dr γ A).det = pminor A γ := by
  rw [twoBlockTriangular_det (Dr γ A) (fun i => i ∈ γ)]
  · have h1 : toSquareBlockProp (Dr γ A) (fun i => i ∈ γ) = blk A γ γ := by
      ext i j; simp [toSquareBlockProp, Dr, i.2]
    have h2 : toSquareBlockProp (Dr γ A) (fun i => ¬ i ∈ γ) = 1 := by
      ext i j; simp [toSquareBlockProp, Dr, i.2, Matrix.one_apply, Subtype.ext_iff]
    rw [h2, det_one, mul_one]
    unfold pminor
    rw [← h1]
    congr!
  · intro i hi j hj
    have : i ≠ j := by rintro rfl; exact hi hj
    simp [Dr, hi, this]

lemma sum_split (γ : Finset ι) (g : ι → ℝ) :
    ∑ k, g k = ∑ k : γ, g k + ∑ k ∈ γᶜ, g k := by
  rw [Finset.sum_coe_sort γ g, Finset.sum_add_sum_compl]

lemma ppt_mul_Dr (A : Matrix ι ι ℝ) (γ : Finset ι) (h : pminor A γ ≠ 0) :
    ppt A γ * Dr γ A = Dr γᶜ A := by
  have hu : IsUnit (blk A γ γ).det := isUnit_iff_ne_zero.2 h
  have hB : (blk A γ γ)⁻¹ * blk A γ γ = 1 := nonsing_inv_mul _ hu
  have hC : blk A γᶜ γ * (blk A γ γ)⁻¹ * blk A γ γ = blk A γᶜ γ := by
    rw [Matrix.mul_assoc, hB, Matrix.mul_one]
  ext i j
  rw [Matrix.mul_apply, sum_split γ]
  have e1 : ∀ k : γ, Dr γ A k j = A k j := fun k => by simp [Dr]
  have e2 : ∑ k ∈ γᶜ, ppt A γ i k * Dr γ A k j = if j ∈ γ then 0 else ppt A γ i j := by
    have : ∀ k ∈ γᶜ, ppt A γ i k * Dr γ A k j = if j = k then ppt A γ i j else 0 := by
      intro k hk
      have hk' : k ∉ γ := Finset.mem_compl.1 hk
      by_cases hkj : j = k
      · subst hkj; simp [Dr, hk']
      · simp [Dr, hk', hkj, Ne.symm hkj]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    by_cases hj : j ∈ γ <;> simp [hj]
  rw [e2]
  simp only [e1]
  by_cases hi : i ∈ γ
  · have a : ∀ k : γ, ppt A γ i k = (blk A γ γ)⁻¹ ⟨i, hi⟩ k := fun k => by simp [ppt, hi]
    simp only [a]
    by_cases hj : j ∈ γ
    · have := congrFun (congrFun hB ⟨i, hi⟩) ⟨j, hj⟩
      rw [Matrix.mul_apply] at this
      simp only [hj, ite_true, add_zero, Dr, Finset.mem_compl, hi, not_true, ite_false]
      simpa [Matrix.one_apply] using this
    · have : ppt A γ i j = -∑ k : γ, (blk A γ γ)⁻¹ ⟨i, hi⟩ k * A k j := by
        simp [ppt, hi, hj, Matrix.mul_apply]
      have hij : i ≠ j := by rintro rfl; exact hj hi
      simp [hj, this, Dr, hi, hij]
  · have a : ∀ k : γ, ppt A γ i k =
        (blk A γᶜ γ * (blk A γ γ)⁻¹) ⟨i, Finset.mem_compl.2 hi⟩ k := fun k => by simp [ppt, hi]
    simp only [a]
    by_cases hj : j ∈ γ
    · have := congrFun (congrFun hC ⟨i, Finset.mem_compl.2 hi⟩) ⟨j, hj⟩
      rw [Matrix.mul_apply] at this
      simp only [hj, ite_true, add_zero, Dr, Finset.mem_compl, hi, not_false_iff]
      simpa using this
    · have : ppt A γ i j = A i j - ∑ k : γ,
          (blk A γᶜ γ * (blk A γ γ)⁻¹) ⟨i, Finset.mem_compl.2 hi⟩ k * A k j := by
        simp only [ppt, hi, hj, dite_eq_right, not_false_iff, Matrix.sub_apply]
        rw [Matrix.mul_apply (M := blk A γᶜ γ * (blk A γ γ)⁻¹)]
        rfl
      simp [hj, this, Dr, hi]

lemma ppt_unique (A M : Matrix ι ι ℝ) (γ : Finset ι) (h : pminor A γ ≠ 0)
    (hM : M * Dr γ A = Dr γᶜ A) : M = ppt A γ := by
  have hu : IsUnit (Dr γ A).det := isUnit_iff_ne_zero.2 (by rwa [det_Dr])
  have := hM.trans (ppt_mul_Dr A γ h).symm
  calc M = M * Dr γ A * (Dr γ A)⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = ppt A γ := by rw [this, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

lemma Dr_ppt (A : Matrix ι ι ℝ) (γ S : Finset ι) (h : pminor A γ ≠ 0) :
    Dr S (ppt A γ) * Dr γ A = Dr (symmDiff S γ) A := by
  ext i j
  by_cases hi : i ∈ S
  · have : (Dr S (ppt A γ) * Dr γ A) i j = (ppt A γ * Dr γ A) i j := by
      simp [Matrix.mul_apply, Dr, hi]
    rw [this, ppt_mul_Dr A γ h]
    by_cases hg : i ∈ γ <;> simp [Dr, Finset.mem_symmDiff, hi, hg]
  · have : (Dr S (ppt A γ) * Dr γ A) i j = ((1 : Matrix ι ι ℝ) * Dr γ A) i j := by
      simp only [Matrix.mul_apply, Dr, hi, ite_false]
    rw [this, Matrix.one_mul]
    by_cases hg : i ∈ γ <;> simp [Dr, Finset.mem_symmDiff, hi, hg]

lemma pminor_ppt (A : Matrix ι ι ℝ) (γ S : Finset ι) (h : pminor A γ ≠ 0) :
    pminor (ppt A γ) S * pminor A γ = pminor A (symmDiff S γ) := by
  rw [← det_Dr, ← det_Dr, ← det_Dr, ← det_mul, Dr_ppt A γ S h]

lemma ppt_ppt (A : Matrix ι ι ℝ) (γ S : Finset ι) (h : pminor A γ ≠ 0)
    (h' : pminor A (symmDiff S γ) ≠ 0) : ppt (ppt A γ) S = ppt A (symmDiff S γ) := by
  have h1 : pminor (ppt A γ) S ≠ 0 := by
    intro h0; apply h'; rw [← pminor_ppt A γ S h, h0, zero_mul]
  apply ppt_unique _ _ _ h'
  rw [← Dr_ppt A γ S h, ← Matrix.mul_assoc, ppt_mul_Dr _ _ h1, Dr_ppt A γ _ h]
  congr 1
  ext i; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto

@[simp] lemma pminor_empty (A : Matrix ι ι ℝ) : pminor A ∅ = 1 := by
  simp [pminor]

@[simp] lemma pminor_singleton (A : Matrix ι ι ℝ) (i : ι) : pminor A {i} = A i i := by
  unfold pminor
  rw [Matrix.det_unique]
  rfl

lemma ppt_empty (A : Matrix ι ι ℝ) : ppt A ∅ = A := by
  symm; apply ppt_unique _ _ _ (by simp)
  ext i j; simp [Dr, Matrix.mul_apply, Matrix.one_apply]

lemma Nondegenerate.ppt {A : Matrix ι ι ℝ} (h : Nondegenerate A) (γ : Finset ι) :
    Nondegenerate (ppt A γ) := by
  intro S h0; apply h (symmDiff S γ); rw [← pminor_ppt A γ S (h γ), h0, zero_mul]

lemma B0.ppt {A : Matrix ι ι ℝ} (h : B0 A) (γ : Finset ι) : B0 (ppt A γ) := by
  refine ⟨h.1.ppt γ, fun S i j => ?_⟩
  rw [ppt_ppt A γ S (h.1 _) (h.1 _)]
  exact h.2 _ i j

lemma B0.nonpos {A : Matrix ι ι ℝ} (h : B0 A) {i j : ι} (hi : A i i < 0) (hj : A j j < 0) :
    A i j ≤ 0 := by
  have := h.2 ∅ i j; rw [ppt_empty] at this; exact this hi hj

lemma Nondegenerate.diag {A : Matrix ι ι ℝ} (h : Nondegenerate A) (i : ι) : A i i ≠ 0 := by
  have := h {i}; rwa [pminor_singleton] at this

/-- Exchange of `w` and `z` on `γ`. -/
def sw (γ : Finset ι) (w z : ι → ℝ) : ι → ℝ := fun i => if i ∈ γ then w i else z i

lemma Dr_mulVec (A : Matrix ι ι ℝ) (γ : Finset ι) (z : ι → ℝ) :
    Dr γ A *ᵥ z = sw γ (A *ᵥ z) z := by
  ext i; by_cases hi : i ∈ γ
  · simp [Dr, sw, hi, mulVec, dotProduct]
  · simp [Dr, sw, hi, mulVec, dotProduct, Matrix.one_apply]

lemma ppt_sw (A : Matrix ι ι ℝ) (γ : Finset ι) (h : pminor A γ ≠ 0) (z : ι → ℝ) :
    ppt A γ *ᵥ sw γ (A *ᵥ z) z = sw γ z (A *ᵥ z) := by
  rw [← Dr_mulVec, mulVec_mulVec, ppt_mul_Dr A γ h, Dr_mulVec]
  ext i; by_cases hi : i ∈ γ <;> simp [sw, hi]

/-- The one-element pivot, entry by entry. -/
noncomputable def piv (M : Matrix ι ι ℝ) (k : ι) : Matrix ι ι ℝ := fun i j =>
  if i = k then (if j = k then (M k k)⁻¹ else -(M k j / M k k))
  else (if j = k then M i k / M k k else M i j - M i k * M k j / M k k)

lemma ppt_single (M : Matrix ι ι ℝ) (k : ι) (h : M k k ≠ 0) : ppt M {k} = piv M k := by
  symm; apply ppt_unique _ _ _ (by simpa using h)
  ext i j
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have : ∀ x ∈ Finset.univ.erase k, piv M k i x * Dr {k} M x j =
      if j = x then piv M k i j else 0 := by
    intro x hx
    have hx' : x ≠ k := Finset.ne_of_mem_erase hx
    by_cases hxj : j = x
    · subst hxj; simp [Dr, hx']
    · simp [Dr, hx', hxj, Ne.symm hxj]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi; subst hj; simp [piv, Dr, h]
  · subst hi; simp [piv, Dr, hj, Ne.symm hj]; field_simp; ring
  · subst hj; simp [piv, Dr, hi, h]
  · simp [piv, Dr, hi, hj]; field_simp; ring

/-! Principal submatrices. -/
lemma pminor_blk (A : Matrix ι ι ℝ) (ν : Finset ι) (γ : Finset ν) :
    pminor (blk A ν ν) γ = pminor A (γ.map (Function.Embedding.subtype _)) := by
  unfold pminor
  let e : γ ≃ (γ.map (Function.Embedding.subtype (· ∈ ν))) :=
    Equiv.ofBijective (fun x => ⟨x.1.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩) (by
      constructor
      · intro x y h
        exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        exact ⟨⟨y, hy⟩, rfl⟩)
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl

lemma ppt_blk (A : Matrix ι ι ℝ) (ν : Finset ι) (γ : Finset ν)
    (h : pminor (blk A ν ν) γ ≠ 0) :
    ppt (blk A ν ν) γ = blk (ppt A (γ.map (Function.Embedding.subtype _))) ν ν := by
  symm; apply ppt_unique _ _ _ h
  have h' := h; rw [pminor_blk] at h'
  have key := ppt_mul_Dr A _ h'
  have mem : ∀ k : ν, (k : ι) ∈ γ.map (Function.Embedding.subtype (· ∈ ν)) ↔ k ∈ γ := by
    intro k; simp
  ext i j
  have k1 := congrFun (congrFun key i) j
  rw [Matrix.mul_apply, sum_split ν] at k1
  rw [Finset.sum_eq_zero (s := νᶜ), add_zero] at k1
  · rw [Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (k1.trans ?_)
    · simp only [Dr, mem, Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
    · simp only [Dr, mem, Finset.mem_compl, Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
  · intro k hk
    have hk' : k ∉ ν := Finset.mem_compl.1 hk
    have a : k ∉ γ.map (Function.Embedding.subtype (· ∈ ν)) := by
      simp [hk']
    have b : k ≠ j := by rintro rfl; exact hk' j.2
    simp only [Dr, a, ite_false, Matrix.one_apply, b, mul_zero]

lemma B0.blk {A : Matrix ι ι ℝ} (h : B0 A) (ν : Finset ι) : B0 (blk A ν ν) := by
  have n : Nondegenerate (BLOCK.blk A ν ν) := fun γ => by rw [pminor_blk]; exact h.1 _
  refine ⟨n, fun γ i j => ?_⟩
  rw [ppt_blk A ν γ (n γ)]
  exact h.2 _ i j
end BLOCK
