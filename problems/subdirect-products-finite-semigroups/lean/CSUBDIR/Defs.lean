import Mathlib

/-! # CSUBDIR: definitions and final statements
Source: Clayton, Reilly, Ruskuc, arXiv:2404.18122v1, Section 5, first two closing questions.
Commutative semigroups and groups are written multiplicatively. -/

open Cardinal

universe u v

namespace CSUBDIR

/-- A subsemigroup of `C × S` projecting onto `C` and onto `S`. -/
def IsSubdirect {C : Type u} {S : Type v} [Mul C] [Mul S] (P : Subsemigroup (C × S)) : Prop :=
  (∀ c, ∃ s, (c, s) ∈ P) ∧ ∀ s, ∃ c, (c, s) ∈ P

/-- The subdirect products in `C × S`, as sets. -/
abbrev SP (C : Type u) (S : Type v) [Mul C] [Mul S] : Type (max u v) :=
  {P : Subsemigroup (C × S) // IsSubdirect P}

/-- Isomorphism of subdirect products (as semigroups). -/
def isoSetoid (C : Type u) (S : Type v) [Mul C] [Mul S] : Setoid (SP C S) where
  r P Q := Nonempty (P.1 ≃* Q.1)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- The subdirect products in `C × S` up to isomorphism. -/
abbrev Classes (C : Type u) (S : Type v) [Mul C] [Mul S] : Type (max u v) :=
  Quotient (isoSetoid C S)

/-- Every `x` has some `y` with `x y x = x`. -/
def Regular (S : Type v) [Semigroup S] : Prop := ∀ x : S, ∃ y, x * y * x = x

/-- A two-sided ideal, possibly empty. -/
def IsIdeal {S : Type v} [Semigroup S] (I : Set S) : Prop :=
  ∀ x ∈ I, ∀ s, s * x ∈ I ∧ x * s ∈ I

/-- No proper (nonempty) ideal. -/
def Simple (S : Type v) [Semigroup S] : Prop :=
  ∀ I : Set S, I.Nonempty → IsIdeal I → I = Set.univ

/-- `S ≅ L × H` with `L` a left zero semigroup and `H` a group. -/
def IsLeftGroup (S : Type v) [Semigroup S] : Prop :=
  ∃ (L H : Type v) (_ : Semigroup L) (_ : Group H),
    (∀ a b : L, a * b = a) ∧ Nonempty (S ≃* L × H)

/-- `S ≅ R × H` with `R` a right zero semigroup and `H` a group. -/
def IsRightGroup (S : Type v) [Semigroup S] : Prop :=
  ∃ (R H : Type v) (_ : Semigroup R) (_ : Group H),
    (∀ a b : R, a * b = b) ∧ Nonempty (S ≃* R × H)

/-- Finitely generated as a semigroup. -/
def SemigroupFG (C : Type u) [Semigroup C] : Prop :=
  ∃ T : Set C, T.Finite ∧ Subsemigroup.closure T = ⊤

/-- Question 1 as asked, counting sets. -/
def Question1 : Prop :=
  ∀ (S : Type) [Semigroup S] [Finite S], Regular S →
    ∀ (G : Type) [CommGroup G] [Group.FG G], Countable (SP G S)

/-- Question 1, counting up to isomorphism. -/
def Question1Iso : Prop :=
  ∀ (S : Type) [Semigroup S] [Finite S], Regular S →
    ∀ (G : Type) [CommGroup G] [Group.FG G], Countable (Classes G S)

/-- The answer to Question 1 is no, with `S = {0,1}` under multiplication and `G = ℤ²`. -/
def Question1No : Prop :=
  ¬ Question1 ∧ ¬ Question1Iso ∧ Regular (Fin 2) ∧
    #(SP (Multiplicative (ℤ × ℤ)) (Fin 2)) = 𝔠 ∧
    #(Classes (Multiplicative (ℤ × ℤ)) (Fin 2)) = 𝔠

/-- Question 2: the characterisation. -/
def TheoremB : Prop :=
  ∀ (S : Type v) [Semigroup S] [Finite S] [Nonempty S],
    [ IsLeftGroup S ∨ IsRightGroup S,
      ∀ (C : Type) [CommSemigroup C], SemigroupFG C → Countable (SP C S),
      ∀ (C : Type) [CommSemigroup C], SemigroupFG C → Countable (Classes C S),
      #(Classes (Multiplicative (ℕ × ℕ)) S) < 𝔠 ].TFAE

/-- Finitely generated abelian groups `G`, by torsion-free rank. -/
def TheoremA : Prop :=
  ∀ (S : Type v) [Semigroup S] [Finite S],
    (∀ (G : Type u) [CommGroup G] [Group.FG G],
      ((Module.finrank ℤ (Additive G) = 0 ∨ Simple S) → Finite (SP G S)) ∧
      (Module.finrank ℤ (Additive G) = 1 →
        (Countable (SP G S) ↔ Regular S) ∧ (Countable (Classes G S) ↔ Regular S) ∧
        (¬ Regular S → #(SP G S) = 𝔠 ∧ #(Classes G S) = 𝔠)) ∧
      (2 ≤ Module.finrank ℤ (Additive G) → ¬ Simple S →
        #(SP G S) = 𝔠 ∧ #(Classes G S) = 𝔠)) ∧
    ((∀ (G : Type) [CommGroup G] [Group.FG G], Countable (SP G S)) ↔ Simple S)

end CSUBDIR
