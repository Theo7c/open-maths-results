import RitzEnd.Statement

/-! Strict positive index via subspaces, the Schur counts of formula (2), and Lemma 1. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix
open scoped ComplexOrder

noncomputable section

def positiveDimensions {ι : Type*} (F : (ι → ℂ) → ℝ) : Set ℕ :=
  {n | ∃ S : Submodule ℂ (ι → ℂ), Module.finrank ℂ S = n ∧
    ∀ x ∈ S, x ≠ 0 → 0 < F x}

theorem positiveDimensions_nonempty {ι : Type*} (F : (ι → ℂ) → ℝ) :
    (positiveDimensions F).Nonempty := by
  refine ⟨0, ⊥, by simp, ?_⟩
  intro x hx hn
  exact False.elim (hn ((Submodule.mem_bot ℂ).mp hx))

theorem positiveDimensions_bddAbove {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) :
    BddAbove (positiveDimensions F) := by
  refine ⟨Fintype.card ι, ?_⟩
  rintro n ⟨S, rfl, _⟩
  simpa [Module.finrank_pi] using Submodule.finrank_le S

theorem formIndex_le_of_dim {ι : Type*} {F : (ι → ℂ) → ℝ} {n : ℕ}
    (h : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ x ∈ S, x ≠ 0 → 0 < F x) → Module.finrank ℂ S ≤ n) :
    formIndex F ≤ n := by
  change sSup (positiveDimensions F) ≤ n
  apply csSup_le (positiveDimensions_nonempty F)
  rintro j ⟨S, rfl, hS⟩
  exact h S hS

theorem dim_le_formIndex {ι : Type*} [Fintype ι] {F : (ι → ℂ) → ℝ}
    (S : Submodule ℂ (ι → ℂ)) (h : ∀ x ∈ S, x ≠ 0 → 0 < F x) :
    Module.finrank ℂ S ≤ formIndex F :=
  le_csSup (positiveDimensions_bddAbove F) ⟨S, rfl, h⟩

theorem formIndex_witness {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) :
    ∃ S : Submodule ℂ (ι → ℂ), Module.finrank ℂ S = formIndex F ∧
      ∀ x ∈ S, x ≠ 0 → 0 < F x := by
  have h := Nat.sSup_mem (positiveDimensions_nonempty F) (positiveDimensions_bddAbove F)
  exact h

theorem formIndex_le_card {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) :
    formIndex F ≤ Fintype.card ι := by
  exact formIndex_le_of_dim fun S _ => by
    simpa [Module.finrank_pi] using Submodule.finrank_le S

theorem formIndex_eq_card_iff {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) :
    formIndex F = Fintype.card ι ↔ ∀ x, x ≠ 0 → 0 < F x := by
  constructor
  · intro h x hx
    obtain ⟨S, hdim, hpos⟩ := formIndex_witness F
    have hS : S = ⊤ := Submodule.eq_top_of_finrank_eq
      (by simpa [h, Module.finrank_pi] using hdim)
    exact hpos x (by simp [hS]) hx
  · intro h
    apply le_antisymm (formIndex_le_card F)
    simpa [Module.finrank_pi] using
      dim_le_formIndex (F := F) ⊤ (fun x _ hx => h x hx)

theorem formIndex_mono {ι : Type*} {F G : (ι → ℂ) → ℝ}
    (h : ∀ x, F x ≤ G x) [Fintype ι] : formIndex F ≤ formIndex G := by
  apply formIndex_le_of_dim
  intro S hS
  exact dim_le_formIndex S fun x hx hx0 => (hS x hx hx0).trans_le (h x)

theorem formIndex_le_of_test {ι η : Type*} [Fintype ι] [Fintype η]
    {F : (ι → ℂ) → ℝ} (φ : η → (ι → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ x, (∀ i, φ i x = 0) → F x ≤ 0) :
    formIndex F ≤ Fintype.card η := by
  apply formIndex_le_of_dim
  intro S hS
  by_contra! hd
  obtain ⟨x, hx0, hφ⟩ := K3.sp_exists_ne_zero
    (fun i => (φ i).comp S.subtype) hd
  have hv : (x : ι → ℂ) ≠ 0 := fun hz => hx0 (Subtype.ext hz)
  exact (not_lt_of_ge (h x hφ)) (hS x x.property hv)

private theorem formIndex_comp_le {ι η : Type*} [Fintype ι] [Fintype η]
    (F : (ι → ℂ) → ℝ) (e : (η → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    formIndex (fun x => F (e x)) ≤ formIndex F := by
  apply formIndex_le_of_dim
  intro S hS
  have h := dim_le_formIndex (F := F) (S.map e.toLinearMap)
    (by
      rintro _ ⟨x, hx, rfl⟩ hx0
      exact hS x hx (fun he => hx0 (by simp [he])))
  rw [LinearEquiv.finrank_map_eq] at h
  exact h

theorem formIndex_comp_equiv {ι η : Type*} [Fintype ι] [Fintype η]
    (F : (ι → ℂ) → ℝ) (e : (η → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    formIndex (fun x => F (e x)) = formIndex F := by
  apply le_antisymm (formIndex_comp_le F e)
  simpa using formIndex_comp_le (fun x => F (e x)) e.symm

theorem formIndex_scale {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) {r : ℝ} (hr : 0 < r) :
    formIndex (fun x => r * F x) = formIndex F := by
  apply le_antisymm
  · apply formIndex_le_of_dim
    intro S hS
    exact dim_le_formIndex S fun x hx hx0 => pos_of_mul_pos_right (hS x hx hx0) hr.le
  · apply formIndex_le_of_dim
    intro S hS
    exact dim_le_formIndex S fun x hx hx0 => mul_pos hr (hS x hx hx0)


/-- Dimension of a coordinate embedding whose range is positive. -/
theorem card_le_formIndex_of_injective {ι η : Type*} [Fintype ι] [Fintype η]
    {F : (ι → ℂ) → ℝ} (e : (η → ℂ) →ₗ[ℂ] (ι → ℂ)) (he : Function.Injective e)
    (hF : ∀ x, x ≠ 0 → 0 < F (e x)) : Fintype.card η ≤ formIndex F := by
  have h := dim_le_formIndex (F := F) (LinearMap.range e) (by
    rintro _ ⟨x, rfl⟩ hx
    exact hF x (fun hz => hx (by simp [hz])))
  rwa [LinearMap.finrank_range_of_inj he, Module.finrank_pi] at h

theorem formIndex_diag_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    formIndex (fun x : ι → ℂ => ∑ i, w i * ‖x i‖ ^ 2) =
      Fintype.card {i : ι // 0 < w i} := by
  classical
  let P := {i : ι // 0 < w i}
  apply le_antisymm
  · apply formIndex_le_of_test (η := P) (fun i => LinearMap.proj i.val)
    intro x hx
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < w i
    · have h := hx (⟨i, hi⟩ : P)
      change x i = 0 at h
      simp [h]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  · let e : (P → ℂ) →ₗ[ℂ] (ι → ℂ) :=
      LinearMap.pi fun i => if hi : 0 < w i then LinearMap.proj ⟨i, hi⟩ else 0
    have hr (x : P → ℂ) (i : P) : e x i.val = x i := by
      simp [e, i.property]
    apply card_le_formIndex_of_injective e
    · intro x y hxy
      funext i
      rw [← hr x i, ← hr y i, hxy]
    · intro x hx
      have hx' : ∃ i, x i ≠ 0 := by
        by_contra! hall
        exact hx (funext hall)
      obtain ⟨i, hi⟩ := hx'
      apply Finset.sum_pos'
      · intro j _
        by_cases hj : 0 < w j
        · exact mul_nonneg hj.le (sq_nonneg _)
        · have hz : e x j = 0 := by simp [e, hj]
          simp [hz]
      · refine ⟨i.val, Finset.mem_univ _, ?_⟩
        rw [hr x i]
        exact mul_pos i.property (pow_pos (norm_pos_iff.mpr hi) _)

theorem split_positive_square {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℝ) (r : ℝ) :
    formIndex (fun x : Unit ⊕ ι → ℂ =>
      r * ‖x (Sum.inl ())‖ ^ 2 + F (fun i => x (Sum.inr i))) ≤ formIndex F + 1 := by
  apply formIndex_le_of_dim
  intro S hS
  let head : S →ₗ[ℂ] ℂ := (LinearMap.proj (Sum.inl ())).comp S.subtype
  let K := LinearMap.ker head
  let rest : K →ₗ[ℂ] (ι → ℂ) :=
    LinearMap.pi fun i => (LinearMap.proj (Sum.inr i)).comp (S.subtype.comp K.subtype)
  have hhead (v : K) : (v.val : Unit ⊕ ι → ℂ) (Sum.inl ()) = 0 :=
    LinearMap.mem_ker.mp v.property
  have hre (v : K) (i : ι) : rest v i = (v.val : Unit ⊕ ι → ℂ) (Sum.inr i) := rfl
  have hrest : Function.Injective rest := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | inl u => cases u; rw [hhead x, hhead y]
    | inr i => rw [← hre x i, ← hre y i, h]
  have hpos : ∀ x ∈ LinearMap.range rest, x ≠ 0 → 0 < F x := by
    rintro _ ⟨v, rfl⟩ hv
    have hne : (v.val : Unit ⊕ ι → ℂ) ≠ 0 := by
      intro hz
      apply hv
      funext i
      simp [hre, hz]
    have h := hS (v.val : Unit ⊕ ι → ℂ) v.val.property hne
    change 0 < F (fun i => (v.val : Unit ⊕ ι → ℂ) (Sum.inr i))
    simpa [hhead v] using h
  have hK := dim_le_formIndex _ hpos
  rw [LinearMap.finrank_range_of_inj hrest] at hK
  have hheadRange : Module.finrank ℂ (LinearMap.range head) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range head)
  have hdim := LinearMap.finrank_range_add_finrank_ker head
  change Module.finrank ℂ (LinearMap.range head) + Module.finrank ℂ K =
    Module.finrank ℂ S at hdim
  omega


def matrixEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (B C : Matrix ι ι ℂ)
    (hBC : B * C = 1) (hCB : C * B = 1) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toLinearMap := B.mulVecLin
  invFun x := C *ᵥ x
  left_inv x := by
    change C *ᵥ (B *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
  right_inv x := by
    change B *ᵥ (C *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hBC, Matrix.one_mulVec]

theorem formIndex_congruence {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ)
    (hBC : B * C = 1) (hCB : C * B = 1) :
    formIndex (form (Bᴴ * A * B)) = formIndex (form A) := by
  let e := matrixEquiv B C hBC hCB
  have h : form (Bᴴ * A * B) = fun x => form A (e x) := by
    funext x
    unfold form
    change (star x ⬝ᵥ ((Bᴴ * A * B) *ᵥ x)).re =
      (star (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x))).re
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h, formIndex_comp_equiv]

theorem formIndex_spectrum {n : ℕ} (A : Mat n n) (hA : A.IsHermitian) (t : ℝ) :
    formIndex (fun x => form A x - t * (star x ⬝ᵥ x).re) =
      Fintype.card {i : Fin n // t < (eigs A hA).getD i.val 0} := by
  obtain ⟨U, w, _, hw, hU₁, hU₂, hA'⟩ := K3.sp_diag A hA
  let e := matrixEquiv Uᴴ U hU₁ hU₂
  have he (x : Fin n → ℂ) (i : Fin n) : e x i = K3.spCoord U i x := rfl
  have hform : (fun x => form A x - t * (star x ⬝ᵥ x).re) =
      fun x => ∑ i, (w i - t) * ‖e x i‖ ^ 2 := by
    funext x
    simp only [he, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [K3.sp_coord_norm U hU₂, K3.sp_coord_form A U w hA', form]
  have hPred : (fun i : Fin n => 0 < w i - t) =
      fun i => t < (eigs A hA).getD i.val 0 := by
    funext i
    rw [hw i]
    exact propext (sub_pos)
  rw [hform, formIndex_comp_equiv (fun y => ∑ i, (w i - t) * ‖y i‖ ^ 2) e, formIndex_diag_sum]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => iff_of_eq (congrFun hPred i))


/-- The two unit triangular matrices used to eliminate a Hermitian leading block
are actual inverses, even when the resulting complement is singular. -/
theorem schur_upper_inverse {ι η : Type*} [Fintype ι] [Fintype η]
    [DecidableEq ι] [DecidableEq η] (B : Matrix ι η ℂ) :
    Matrix.fromBlocks (1 : Matrix ι ι ℂ) B 0 (1 : Matrix η η ℂ) *
        Matrix.fromBlocks (1 : Matrix ι ι ℂ) (-B) 0 (1 : Matrix η η ℂ) = 1 ∧
    Matrix.fromBlocks (1 : Matrix ι ι ℂ) (-B) 0 (1 : Matrix η η ℂ) *
        Matrix.fromBlocks (1 : Matrix ι ι ℂ) B 0 (1 : Matrix η η ℂ) = 1 := by
  constructor <;>
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Elimination of a leading block by a Hermitian inverse. -/
theorem schur_upper_congruence {ι η : Type*} [Fintype ι] [Fintype η]
    [DecidableEq ι] [DecidableEq η]
    (A AI : Matrix ι ι ℂ) (B : Matrix ι η ℂ) (D : Matrix η η ℂ)
    (hAI : AI.IsHermitian) (hL : AI * A = 1) (hR : A * AI = 1) :
    let L := Matrix.fromBlocks 1 (AI * B) 0 1
    Matrix.fromBlocks A B Bᴴ D =
      Lᴴ * Matrix.fromBlocks A 0 0 (D - Bᴴ * AI * B) * L := by
  have hg : (AI * B)ᴴ = Bᴴ * AI := by rw [Matrix.conjTranspose_mul, hAI.eq]
  have h1 : A * (AI * B) = B := by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
  have h2 : Bᴴ * AI * A = Bᴴ := by rw [Matrix.mul_assoc, hL, Matrix.mul_one]
  dsimp only
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hg]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h2]
  rw [Matrix.mul_assoc Bᴴ AI B, add_sub_cancel]

/-- Strict inertia is preserved by the Schur congruence. -/
theorem schur_upper_index {ι η : Type*} [Fintype ι] [Fintype η]
    [DecidableEq ι] [DecidableEq η]
    (A AI : Matrix ι ι ℂ) (B : Matrix ι η ℂ) (D : Matrix η η ℂ)
    (hAI : AI.IsHermitian) (hL : AI * A = 1) (hR : A * AI = 1) :
    formIndex (form (Matrix.fromBlocks A B Bᴴ D)) =
      formIndex (form (Matrix.fromBlocks A 0 0 (D - Bᴴ * AI * B))) := by
  rw [schur_upper_congruence A AI B D hAI hL hR]
  obtain ⟨h₁,h₂⟩ := schur_upper_inverse (AI * B)
  exact formIndex_congruence _ _ _ h₁ h₂

theorem normalized_minus_algebra {k : ℕ} (Z G P : Mat k k) (s σ : ℝ) :
    Z - realScale σ (Z - 2 * G) - realScale s (1 - realScale σ (1 - 2 * P)) =
      realScale (1 - σ) (Z - realScale s 1) +
        realScale (2 * σ) (G - realScale s P) := by
  have h₂ (A : Mat k k) : (2 : Mat k k) * A = realScale 2 A := by
    rw [show (2 : Mat k k) = 1 + 1 by norm_num, add_mul, one_mul]
    simp [realScale, two_smul]
  rw [h₂, h₂]
  ext i j
  simp [realScale, smul_eq_mul]
  ring

theorem normalized_plus_algebra {k : ℕ} (Z G P : Mat k k) (s σ : ℝ) :
    Z + realScale σ (Z - 2 * G) - realScale s (1 + realScale σ (1 - 2 * P)) =
      realScale (1 + σ) (Z - realScale s 1) -
        realScale (2 * σ) (G - realScale s P) := by
  have h₂ (A : Mat k k) : (2 : Mat k k) * A = realScale 2 A := by
    rw [show (2 : Mat k k) = 1 + 1 by norm_num, add_mul, one_mul]
    simp [realScale, two_smul]
  rw [h₂, h₂]
  ext i j
  simp [realScale, smul_eq_mul]
  ring

end
end OMA.S_g_knyazev_argentati_sine.Endpoint
