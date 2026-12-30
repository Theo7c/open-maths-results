/-
Integral forms: from a Chevalley basis over a ring of characteristic zero to the lattice it spans,
and from the lattice to any field; a nonzero invariant form in characteristic 3.
AI-written. Apache 2.0.
-/
import Coc33.Vanish

open Module Set RootPairing TensorProduct

set_option linter.unusedSectionVars false

namespace Coc33

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic] {b : P.Base}

local notation "p" => P.pairingIn ℤ

namespace ChevalleyBasis

/-! ### Extension of scalars -/

section baseChange

variable {L₀ : Type*} [LieRing L₀]

/-- A Chevalley basis over `ℤ` gives one over every commutative ring `K`. -/
noncomputable def baseChange (C : ChevalleyBasis b ℤ L₀) (K : Type*) [CommRing K] :
    ChevalleyBasis b K (K ⊗[ℤ] L₀) where
  h := (TensorProduct.mk ℤ K L₀ 1).toAddMonoidHom.comp C.h
  e α := 1 ⊗ₜ C.e α
  basis := Algebra.TensorProduct.basis K C.basis
  basis_inl i := by
    rw [Algebra.TensorProduct.basis_apply, C.basis_inl]; rfl
  basis_inr α := by
    rw [Algebra.TensorProduct.basis_apply, C.basis_inr]
  lie_h_h x y := by
    change ⁅(1 : K) ⊗ₜ[ℤ] C.h x, (1 : K) ⊗ₜ[ℤ] C.h y⁆ = 0
    rw [LieAlgebra.ExtendScalars.bracket_tmul, C.lie_h_h, tmul_zero]
  lie_h_e β α := by
    change ⁅(1 : K) ⊗ₜ[ℤ] C.h _, (1 : K) ⊗ₜ[ℤ] C.e α⁆ = _
    rw [LieAlgebra.ExtendScalars.bracket_tmul, C.lie_h_e, mul_one, tmul_smul]
  lie_e_neg α β hβ := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, C.lie_e_neg α β hβ, mul_one]; rfl
  lie_e_e α β γ hγ := by
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, ← tmul_smul]
    rcases C.lie_e_e α β γ hγ with h | h
    · left; rw [h]
    · right; rw [h]
  lie_e_e_zero α β h0 hr := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, C.lie_e_e_zero α β h0 hr, tmul_zero]

end baseChange

/-! ### The lattice -/

section lattice

variable {F L : Type*} [CommRing F] [CharZero F] [IsDomain F] [LieRing L] [LieAlgebra F L]
  (C : ChevalleyBasis b F L)

lemma h_mem_span (x : P.corootSpan ℤ) : C.h x ∈ Submodule.span ℤ (range C.basis) := by
  have hx : x ∈ (⊤ : Submodule ℤ (P.corootSpan ℤ)) := Submodule.mem_top
  have hs : Submodule.span ℤ (P.corootSpanMem ℤ '' b.support) = ⊤ := b.flip.spanIntRootSupport
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact Submodule.subset_span ⟨Sum.inl ⟨i, hi⟩, C.basis_inl ⟨i, hi⟩⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ z hx

lemma e_mem_span (α : ι) : C.e α ∈ Submodule.span ℤ (range C.basis) :=
  Submodule.subset_span ⟨Sum.inr α, C.basis_inr α⟩

lemma lie_mem_span {x y : L} (hx : x ∈ Submodule.span ℤ (range C.basis))
    (hy : y ∈ Submodule.span ℤ (range C.basis)) :
    ⁅x, y⁆ ∈ Submodule.span ℤ (range C.basis) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_lie]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_lie]; exact add_mem hx hx'
  | smul z x _ hx => rw [zsmul_lie]; exact Submodule.smul_mem _ z hx
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => rw [lie_zero]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [lie_add]; exact add_mem hx hx'
    | smul z x _ hx => rw [lie_zsmul]; exact Submodule.smul_mem _ z hx
    | mem y hy =>
      obtain ⟨i | α, rfl⟩ := hx <;> obtain ⟨j | β, rfl⟩ := hy
      · rw [C.basis_inl, C.basis_inl, C.lie_h_h]; exact zero_mem _
      · rw [C.basis_inl, C.basis_inr, C.lie_h_e]
        exact Submodule.smul_mem _ _ (C.e_mem_span β)
      · rw [C.basis_inl, C.basis_inr, ← lie_skew, C.lie_h_e]
        exact neg_mem (Submodule.smul_mem _ _ (C.e_mem_span α))
      · rw [C.basis_inr, C.basis_inr]
        by_cases h0 : P.root α + P.root β = 0
        · rw [C.lie_e_neg α β (eq_neg_of_add_eq_zero_right h0)]
          exact C.h_mem_span _
        · rcases C.ee_cases h0 with h | ⟨k, z, -, h⟩
          · rw [h]; exact zero_mem _
          · rw [h]; exact Submodule.smul_mem _ _ (C.e_mem_span k)

/-- The `ℤ`-span of a Chevalley basis, a Lie algebra over `ℤ`. -/
def lattice : LieSubalgebra ℤ L where
  __ := Submodule.span ℤ (range C.basis)
  lie_mem' := C.lie_mem_span

/-- The lattice as a Lie ring; its `ℤ`-structure is the one of any additive group. -/
def Lattice : Type _ := C.lattice

instance : LieRing C.Lattice := inferInstanceAs (LieRing C.lattice)

/-- The Chevalley basis, as a basis over `ℤ` of the lattice it spans. -/
noncomputable def latticeBasis : ChevalleyBasis b ℤ C.Lattice where
  h := C.h.codRestrict C.lattice.toSubmodule.toAddSubgroup C.h_mem_span
  e α := ⟨C.e α, C.e_mem_span α⟩
  basis := .ofRepr (AddEquiv.toIntLinearEquiv
    (C.basis.restrictScalars ℤ).repr.toAddEquiv : C.Lattice ≃ₗ[ℤ] _)
  basis_inl i := Subtype.ext ((C.basis.restrictScalars_apply ℤ _).trans (C.basis_inl i))
  basis_inr α := Subtype.ext ((C.basis.restrictScalars_apply ℤ _).trans (C.basis_inr α))
  lie_h_h x y := Subtype.ext (C.lie_h_h x y)
  lie_h_e β α := Subtype.ext (C.lie_h_e β α)
  lie_e_neg α β h := Subtype.ext (C.lie_e_neg α β h)
  lie_e_e α β γ h := (C.lie_e_e α β γ h).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  lie_e_e_zero α β h h' := Subtype.ext (C.lie_e_e_zero α β h h')

end lattice

/-! ### A nonzero invariant form in characteristic 3 -/

section form

variable {L₀ : Type*} [LieRing L₀]

lemma killing_pos (C : ChevalleyBasis b ℤ L₀) (α : ι) :
    0 < killingForm ℤ L₀ (C.hh α) (C.hh α) := by
  classical
  have := Fintype.ofFinite ι
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℤ C.basis, Matrix.trace,
    Fintype.sum_sum_type]
  have h1 : ∀ i : b.support, (LinearMap.toMatrix C.basis C.basis
      (LieAlgebra.ad ℤ L₀ (C.hh α) ∘ₗ LieAlgebra.ad ℤ L₀ (C.hh α))).diag (Sum.inl i) = 0 := by
    intro i
    have h : C.basis (Sum.inl i) = C.hh i := C.basis_inl i
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, h, hh_hh, lie_zero, map_zero]
    rfl
  have h2 : ∀ β : ι, (LinearMap.toMatrix C.basis C.basis
      (LieAlgebra.ad ℤ L₀ (C.hh α) ∘ₗ LieAlgebra.ad ℤ L₀ (C.hh α))).diag (Sum.inr β)
        = p β α * p β α := by
    intro β
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, C.basis_inr, hh_e, lie_zsmul, hh_e, smul_smul, ← C.basis_inr, map_zsmul]
    simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_const_zero, zero_add]
  refine Finset.sum_pos' (fun β _ => mul_self_nonneg _) ⟨α, Finset.mem_univ _, ?_⟩
  rw [p_same]; norm_num

/-- Dividing an integral symmetric invariant form by powers of 3 until it is nonzero mod 3. -/
lemma primitive_form : ∀ (n : ℕ) (κ : LinearMap.BilinForm ℤ L₀),
    IsSymmInvariant κ → (∃ x y, κ x y ≠ 0 ∧ (κ x y).natAbs ≤ n) →
    ∃ κ' : LinearMap.BilinForm ℤ L₀, IsSymmInvariant κ' ∧ ∃ x y, ¬ (3 : ℤ) ∣ κ' x y := by
  intro n
  induction n with
  | zero =>
    rintro κ - ⟨x, y, h1, h2⟩
    omega
  | succ n ih =>
    rintro κ hκ ⟨x, y, h1, h2⟩
    by_cases h : ∃ x y, ¬ (3 : ℤ) ∣ κ x y
    · exact ⟨κ, hκ, h⟩
    push Not at h
    choose q hq using h
    let κ' : LinearMap.BilinForm ℤ L₀ := LinearMap.mk₂ ℤ q
      (fun x x' y => by
        have h1 := hq (x + x') y
        rw [map_add, LinearMap.add_apply, hq x y, hq x' y] at h1
        omega)
      (fun c x y => by
        have h1 := hq (c • x) y
        rw [map_smul, LinearMap.smul_apply, hq x y, smul_eq_mul] at h1
        rw [smul_eq_mul]
        linarith)
      (fun x y y' => by
        have h1 := hq x (y + y')
        rw [map_add, hq x y, hq x y'] at h1
        omega)
      (fun c x y => by
        have h1 := hq x (c • y)
        rw [map_smul, hq x y, smul_eq_mul] at h1
        rw [smul_eq_mul]
        linarith)
    have hκ' : ∀ x y, κ x y = 3 * κ' x y := hq
    refine ih κ' ⟨fun x y => ?_, fun x y z => ?_⟩ ⟨x, y, ?_, ?_⟩
    · have := hκ.1 x y
      rw [hκ', hκ'] at this; omega
    · have := hκ.2 x y z
      rw [hκ', hκ'] at this; omega
    · have := hκ' x y; omega
    · have := hκ' x y; omega

lemma baseChange_invariant (K : Type*) [CommRing K]
    {κ : LinearMap.BilinForm ℤ L₀} (h : IsSymmInvariant κ) :
    IsSymmInvariant (κ.baseChange K) := by
  constructor
  · intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
      | tmul c y =>
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h.1 x y,
          mul_comm]
  · intro x y z
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_lie, hx, hx']
    | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, lie_add, add_lie, hy, hy']
      | tmul c y =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => simp only [map_add, lie_add, hy, hy']
        | tmul d z =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
            LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h.2 x y z,
            mul_assoc]

/-- Existence half of Theorem 2: a nonzero symmetric invariant form. -/
theorem exists_form [Nonempty ι] (C : ChevalleyBasis b ℤ L₀) (K : Type*) [Field K] [CharP K 3] :
    ∃ φ : LinearMap.BilinForm K (K ⊗[ℤ] L₀), IsSymmInvariant φ ∧ φ ≠ 0 := by
  obtain ⟨α⟩ := ‹Nonempty ι›
  have h0 := C.killing_pos α
  have hinv : IsSymmInvariant (killingForm ℤ L₀) :=
    ⟨fun x y => LieModule.traceForm_comm ℤ L₀ L₀ x y,
      fun x y z => LieModule.traceForm_apply_lie_apply ℤ L₀ L₀ x y z⟩
  obtain ⟨κ, hκ, x, y, hxy⟩ := primitive_form _ _ hinv ⟨_, _, h0.ne', le_rfl⟩
  refine ⟨κ.baseChange K, baseChange_invariant K hκ, fun h => hxy ?_⟩
  have h1 := LinearMap.congr_fun₂ h ((1 : K) ⊗ₜ[ℤ] x) ((1 : K) ⊗ₜ[ℤ] y)
  rw [LinearMap.BilinForm.baseChange_tmul] at h1
  rw [← cast0 K]
  simpa using h1

end form

end ChevalleyBasis

end Coc33
