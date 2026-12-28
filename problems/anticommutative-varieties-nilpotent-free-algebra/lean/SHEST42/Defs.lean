import Mathlib

/-! # SHEST42: definitions and final statement (as a `Prop`; nothing assumed).
Algebras are non-unital, non-associative, over a field `F`. -/
namespace SHEST42
universe u

/-- `IsProd k x`: `x` is a product of `k` elements in some bracketing. -/
inductive IsProd {A : Type*} [Mul A] : ℕ → A → Prop
  | one (x : A) : IsProd 1 x
  | mul {a b : ℕ} {x y : A} : IsProd a x → IsProd b y → IsProd (a + b) (x * y)

/-- All products of `k` elements vanish. -/
def NilpotentOf (k : ℕ) (A : Type*) [Mul A] [Zero A] : Prop := ∀ x : A, IsProd k x → x = 0

section
variable (F : Type u) [Field F]
/-- `B` lies in the variety `Var(A)`: `B` satisfies every polynomial identity of `A`. -/
def InVar (A B : Type u) [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [NonUnitalNonAssocRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B] : Prop :=
  ∀ P : FreeNonUnitalNonAssocAlgebra F ℕ,
    (∀ v : ℕ → A, FreeNonUnitalNonAssocAlgebra.lift F v P = 0) → ∀ v : ℕ → B, FreeNonUnitalNonAssocAlgebra.lift F v P = 0

/-- `Var(A)` is locally nilpotent: every finitely generated algebra in it is nilpotent. -/
def VarLocallyNilpotent (A : Type u) [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] : Prop :=
  ∀ (B : Type u) [NonUnitalNonAssocRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B],
    InVar F A B → (∃ S : Finset B, NonUnitalAlgebra.adjoin F (S : Set B) = ⊤) → ∃ k, 1 ≤ k ∧ NilpotentOf k B

/-- `G` with `x_1..x_n` is the free algebra of rank `n` in `Var(A)`. -/
def IsRelFree (A : Type u) [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (n : ℕ) (G : Type u) [NonUnitalNonAssocRing G] [Module F G] [IsScalarTower F G G] [SMulCommClass F G G] (x : Fin n → G) : Prop :=
  InVar F A G ∧ NonUnitalAlgebra.adjoin F (Set.range x) = ⊤ ∧
  ∀ (B : Type u) [NonUnitalNonAssocRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B],
    InVar F A B → ∀ y : Fin n → B, ∃ φ : G →ₙₐ[F] B, ∀ i, φ (x i) = y i
end

/-- Theorem A: `F_V(n)` exists and every copy of it is nilpotent of index at most `2n+4`, but `V = Var(A)` is not locally nilpotent. -/
def TheoremA : Prop := ∀ (F : Type u) [Field F] (n : ℕ), 2 ≤ n →
  ∃ (A : Type u) (_ : NonUnitalNonAssocRing A) (_ : Module F A) (_ : IsScalarTower F A A) (_ : SMulCommClass F A A),
    Module.Finite F A ∧ (∀ x : A, x * x = 0) ∧
    (∃ (G : Type u) (_ : NonUnitalNonAssocRing G) (_ : Module F G) (_ : IsScalarTower F G G) (_ : SMulCommClass F G G)
      (x : Fin n → G), IsRelFree F A n G x) ∧
    (∀ (G : Type u) [NonUnitalNonAssocRing G] [Module F G] [IsScalarTower F G G] [SMulCommClass F G G] (x : Fin n → G),
      IsRelFree F A n G x → NilpotentOf (2 * n + 4) G) ∧
    ¬ VarLocallyNilpotent F A

end SHEST42
