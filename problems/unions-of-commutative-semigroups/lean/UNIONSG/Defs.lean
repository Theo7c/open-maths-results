import Mathlib

/-! # Disjoint unions of finitely generated commutative semigroups: definitions and statements
Source: Abu-Ghazalh and Ruskuc, arXiv:1205.6169v2, Question 5.1. -/

namespace UNIONSG
universe u

/-- `S` is the union of finitely many commutative subsemigroups, each finitely generated. -/
def IsFiniteUnion (S : Type u) [Semigroup S] : Prop :=
  ∃ (n : ℕ) (A : Fin n → Subsemigroup S),
    (∀ i, ∃ F : Finset S, Subsemigroup.closure (F : Set S) = A i) ∧
    (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x * y = y * x) ∧
    (∀ x : S, ∃ i, x ∈ A i)

/-- The same with pairwise disjoint pieces, as in the source. (An empty piece is allowed; this only
adds trivial cases.) -/
def IsFiniteDisjointUnion (S : Type u) [Semigroup S] : Prop :=
  ∃ (n : ℕ) (A : Fin n → Subsemigroup S),
    (∀ i, ∃ F : Finset S, Subsemigroup.closure (F : Set S) = A i) ∧
    (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x * y = y * x) ∧
    (∀ i j, i ≠ j → Disjoint (A i : Set S) (A j : Set S)) ∧
    (∀ x : S, ∃ i, x ∈ A i)

/-- `S` is given by finitely many generators and finitely many relations. -/
def IsFinitelyPresented (S : Type u) [Semigroup S] : Prop :=
  ∃ (m : ℕ) (r : Finset (FreeSemigroup (Fin m) × FreeSemigroup (Fin m))),
    Nonempty ((conGen fun a b => (a, b) ∈ r).Quotient ≃* S)

/-- Different elements of `S` are separated by a homomorphism to a finite semigroup. -/
def IsResiduallyFinite (S : Type u) [Semigroup S] : Prop :=
  ∀ x y : S, x ≠ y → ∃ (T : Type) (_ : Semigroup T) (_ : Finite T) (f : S →ₙ* T), f x ≠ f y

/-- **Theorem 1**: pieces may overlap. -/
def Theorem1 : Prop := ∀ (S : Type u) [Semigroup S], IsFiniteUnion S → IsFinitelyPresented S

/-- **Theorem 5**: pieces may overlap. -/
def Theorem5 : Prop := ∀ (S : Type u) [Semigroup S], IsFiniteUnion S → IsResiduallyFinite S

/-- **Question 5.1, both parts, answered yes** for disjoint unions, as printed. -/
def Question51 : Prop :=
  ∀ (S : Type u) [Semigroup S], IsFiniteDisjointUnion S →
    IsFinitelyPresented S ∧ IsResiduallyFinite S

theorem IsFiniteDisjointUnion.isFiniteUnion {S : Type u} [Semigroup S]
    (h : IsFiniteDisjointUnion S) : IsFiniteUnion S := by
  obtain ⟨n, A, h1, h2, -, h4⟩ := h
  exact ⟨n, A, h1, h2, h4⟩

theorem question51_of (h1 : Theorem1.{u}) (h5 : Theorem5.{u}) : Question51.{u} :=
  fun S _ h => ⟨h1 S h.isFiniteUnion, h5 S h.isFiniteUnion⟩

/-! ### Sanity check -/

/-- A finite semigroup is residually finite. -/
example (S : Type) [Semigroup S] [Finite S] : IsResiduallyFinite S :=
  fun _ _ h => ⟨S, inferInstance, inferInstance, MulHom.id S, h⟩

end UNIONSG
