import GQ65.Degen

/-! The theorem. -/

universe v u

namespace GQ65
open CategoryTheory Abelian
open scoped ModuleCat

section Iso
variable {k : Type v} [Field k] {R : Type u} [Ring R] [Algebra k R]

/-- `Ext¹` depends on the modules only up to isomorphism. -/
noncomputable def extCongr {X X' Y Y' : ModuleCat.{u} R} (e : X ≅ X') (f : Y ≅ Y') :
    Ext X Y 1 ≃ₗ[k] Ext X' Y' 1 where
  toFun x := (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ f.hom) (add_zero 1)) (zero_add 1)
  invFun x := (Ext.mk₀ e.hom).comp (x.comp (Ext.mk₀ f.inv) (add_zero 1)) (zero_add 1)
  map_add' x y := by simp
  map_smul' r x := by simp
  left_inv x := by simp
  right_inv x := by simp

variable (k) in
/-- The vertex of a simple module. -/
def vtx (S : {S : ModuleCat.{u} R // IsSimpleModule R S}) : GabrielQuiver k R :=
  Quotient.mk (simpleSetoid R) S

theorem rep_iso (S : {S : ModuleCat.{u} R // IsSimpleModule R S}) :
    Nonempty ((vtx k S).rep ≃ₗ[R] S.1) :=
  Quotient.mk_out (s := simpleSetoid R) S

instance rep_simple (S : GabrielQuiver k R) : IsSimpleModule R S.rep := (Quotient.out S).2

/-- Sanity check: the number of arrows does not depend on the chosen representatives. -/
theorem card_arrows (S T : {S : ModuleCat.{u} R // IsSimpleModule R S}) :
    Nat.card (vtx k S ⟶ vtx k T) = Module.finrank k (Ext S.1 T.1 1) := by
  obtain ⟨e⟩ := rep_iso (k := k) S
  obtain ⟨f⟩ := rep_iso (k := k) T
  refine (Nat.card_fin _).trans ?_
  exact (extCongr e.toModuleIso f.toModuleIso).finrank_eq

/-- Sanity check: over a finite-dimensional algebra the `Ext¹` counted by the arrows is
finite-dimensional, so `finrank` is the true dimension. -/
theorem arrows_finite [FiniteDimensional k R] (S T : GabrielQuiver k R) :
    FiniteDimensional k (Ext S.rep T.rep 1) := by
  have : FiniteDimensional k S.rep := Module.Finite.trans R _
  have : FiniteDimensional k T.rep := Module.Finite.trans R _
  exact ext_finite (k := k) (R := R) (M := S.rep) (N := T.rep)

end Iso

section
variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ]
  (φ : A ≃ₐ[k] B)

/-- Degeneration on simple modules. -/
noncomputable def degS [FiniteDimensional k (Trunc 𝒜)]
    (S : {S : ModuleCat.{u} (Trunc 𝒜) // IsSimpleModule (Trunc 𝒜) S}) :
    {S : ModuleCat.{u} (Trunc ℬ) // IsSimpleModule (Trunc ℬ) S} :=
  ⟨ModuleCat.of _ (Res (dg 𝒜 ℬ φ) S.1), have := S.2; res_simple 𝒜 ℬ φ S.1⟩

/-- Degeneration on vertices. -/
noncomputable def degV [FiniteDimensional k (Trunc 𝒜)] :
    GabrielQuiver k (Trunc 𝒜) → GabrielQuiver k (Trunc ℬ) :=
  Quotient.map (sa := simpleSetoid _) (sb := simpleSetoid _) (degS 𝒜 ℬ φ)
    fun S T h => by
      obtain ⟨e⟩ : Nonempty (S.1 ≃ₗ[Trunc 𝒜] T.1) := h
      have r := resEquiv (dg 𝒜 ℬ φ) (M := S.1) (N := T.1) e
      exact ⟨r⟩

theorem degV_degV [FiniteDimensional k (Trunc 𝒜)] [FiniteDimensional k (Trunc ℬ)]
    (S : GabrielQuiver k (Trunc 𝒜)) : degV ℬ 𝒜 φ.symm (degV 𝒜 ℬ φ S) = S := by
  induction S using Quotient.inductionOn with
  | h S =>
    have := S.2
    exact Quotient.sound (s := simpleSetoid _) (res_res 𝒜 ℬ φ S.1)

theorem arrows_le [FiniteDimensional k (Trunc 𝒜)] [FiniteDimensional k (Trunc ℬ)]
    (hs : Standard ℬ) (S T : GabrielQuiver k (Trunc 𝒜)) :
    Nat.card (S ⟶ T) ≤ Nat.card (degV 𝒜 ℬ φ S ⟶ degV 𝒜 ℬ φ T) := by
  induction S using Quotient.inductionOn with
  | h S =>
    induction T using Quotient.inductionOn with
    | h T =>
      have := S.2
      have := T.2
      refine (card_arrows (k := k) S T).trans_le (le_of_le_of_eq ?_
        (card_arrows (k := k) (degS 𝒜 ℬ φ S) (degS 𝒜 ℬ φ T)).symm)
      exact finrank_ext_le 𝒜 ℬ φ S.1 T.1 hs

include φ in
/-- The theorem over any field. -/
theorem main_field (h0 : LocallyFinite 𝒜) (h1 : Standard 𝒜) (h2 : LocallyFinite ℬ)
    (h3 : Standard ℬ) :
    QuiversIsomorphic (GabrielQuiver k (Trunc 𝒜)) (GabrielQuiver k (Trunc ℬ)) := by
  have := trunc_finite 𝒜 h0 h1
  have := trunc_finite ℬ h2 h3
  refine ⟨⟨degV 𝒜 ℬ φ, degV ℬ 𝒜 φ.symm, degV_degV 𝒜 ℬ φ, degV_degV ℬ 𝒜 φ.symm⟩, fun S T => ?_⟩
  have e1 := arrows_le 𝒜 ℬ φ h3 S T
  have e2 := arrows_le ℬ 𝒜 φ.symm h1 (degV 𝒜 ℬ φ S) (degV 𝒜 ℬ φ T)
  rw [degV_degV, degV_degV] at e2
  have e3 := le_antisymm e1 e2
  have : ∀ {R : Type u} [Ring R] [Algebra k R] (X Y : GabrielQuiver k R),
      Nat.card (X ⟶ Y) = Module.finrank k (Ext X.rep Y.rep 1) := fun X Y => Nat.card_fin _
  rw [this, this] at e3
  exact ⟨finCongr e3⟩

end

/-- **Theorem.** -/
theorem main : MainTheorem.{v, u} := by
  intro k _ _ A B _ _ _ _ 𝒜 ℬ _ _ h0 h1 h2 h3 ⟨φ⟩
  exact main_field 𝒜 ℬ φ h0 h1 h2 h3

end GQ65

#print axioms GQ65.main
