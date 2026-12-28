import Mathlib

/-!
# GQ65: definitions and the statement

Dramburg, Question 6.5 (arXiv:2609.03288v1). Paper text: `paper-proof.md`.
Modules are unital left modules.
-/

universe v u

namespace GQ65

open CategoryTheory

/-! ## Gradings -/

section Grading

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- Every homogeneous piece is finite-dimensional. -/
def LocallyFinite (𝒜 : ℕ → Submodule k A) : Prop :=
  ∀ i, FiniteDimensional k (𝒜 i)

/-- A grading by `ℕ` is standard when the algebra is generated in degrees `0` and `1`. -/
def Standard (𝒜 : ℕ → Submodule k A) : Prop :=
  Algebra.adjoin k ((𝒜 0 : Set A) ∪ (𝒜 1 : Set A)) = ⊤

/-- `A_+`, the ideal of elements whose degree `0` component vanishes. -/
def plus (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] : Ideal A :=
  (HomogeneousIdeal.irrelevant 𝒜).toIdeal

theorem mem_plus (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (a : A) :
    a ∈ plus 𝒜 ↔ GradedRing.projZeroRingHom 𝒜 a = 0 := Iff.rfl

instance (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] : (plus 𝒜).IsTwoSided :=
  inferInstanceAs (RingHom.ker (GradedRing.projZeroRingHom 𝒜)).IsTwoSided

/-- The algebra `A / A_+ ^ 2`. -/
abbrev Trunc (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] : Type u := A ⧸ (plus 𝒜) ^ 2

end Grading

/-! ## Gabriel quivers -/

/-- Isomorphism of simple modules, as an equivalence relation. -/
def simpleSetoid (R : Type u) [Ring R] :
    Setoid {S : ModuleCat.{u} R // IsSimpleModule R S} where
  r S T := Nonempty (S.1 ≃ₗ[R] T.1)
  iseqv := ⟨fun _ => ⟨.refl _ _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The vertices of the Gabriel quiver of the `k`-algebra `R`: isomorphism classes of simple
left `R`-modules. (`k` is recorded because the arrows depend on it.) -/
def GabrielQuiver (k : Type v) (R : Type u) [Field k] [Ring R] [Algebra k R] : Type (u + 1) :=
  Quotient (simpleSetoid R)

/-- A simple module in the given isomorphism class. -/
noncomputable def GabrielQuiver.rep {k : Type v} {R : Type u} [Field k] [Ring R] [Algebra k R]
    (S : GabrielQuiver k R) : ModuleCat.{u} R := (Quotient.out S).1

/-- There are `dim_k Ext¹_R(S, T)` arrows from `S` to `T`; `Ext` is Mathlib's `Ext` in the abelian
category of `R`-modules. -/
noncomputable instance (k : Type v) (R : Type u) [Field k] [Ring R] [Algebra k R] :
    Quiver (GabrielQuiver k R) where
  Hom S T := Fin (Module.finrank k (Abelian.Ext S.rep T.rep 1))

/-- Two quivers are isomorphic: a bijection of vertices and, for all pairs of vertices,
a bijection of arrows. -/
def QuiversIsomorphic (V : Type*) (W : Type*) [Quiver V] [Quiver W] : Prop :=
  ∃ e : V ≃ W, ∀ S T : V, Nonempty ((S ⟶ T) ≃ (e S ⟶ e T))

/-! ## The statement -/

/-- **Theorem** (answer "yes" to Question 6.5). -/
def MainTheorem : Prop :=
  ∀ (k : Type v) [Field k] [IsAlgClosed k]
    (A B : Type u) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (𝒜 : ℕ → Submodule k A) (ℬ : ℕ → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ],
    LocallyFinite 𝒜 → Standard 𝒜 → LocallyFinite ℬ → Standard ℬ →
    Nonempty (A ≃ₐ[k] B) →
    QuiversIsomorphic (GabrielQuiver k (Trunc 𝒜)) (GabrielQuiver k (Trunc ℬ))

end GQ65
