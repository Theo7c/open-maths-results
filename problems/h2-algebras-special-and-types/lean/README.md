# Lean check: a non-special H_2-algebra, and new types

**Status: complete for Theorems A and B, over every field of characteristic not 2.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statements

```lean
def TheoremA (F : Type u) [Field F] [NeZero (2 : F)] : Prop :=
  ∃ (J : Type u) (_ : NonAssocCommRing J) (_ : Module F J),
    IsH2Algebra F J ∧ Module.finrank F J = 15 ∧ ¬ IsSpecial.{u, u, w} F J ∧
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra F A) (σ : Involution F A),
      Module.finrank F A = 16 ∧
      ∃ π : Herm σ →ₗ[F] J, Function.Surjective π ∧ ∀ x y, π (x * y) = π x * π y

def TheoremB (F : Type u) [Field F] [NeZero (2 : F)] : Prop :=
  (∃ (J : Type u) (_ : NonAssocCommRing J) (_ : Module F J),
    IsH2Algebra F J ∧ Module.finrank F J = 15 ∧ ¬ IsSpecial.{u, u, w} F J ∧
    ¬ IsHermitianType.{u, u, w} F J ∧ ¬ IsBilinearFormType.{u, u, w} F J) ∧
  (∃ (J : Type u) (_ : NonAssocCommRing J) (_ : Module F J),
    IsH2Algebra F J ∧ IsSpecial.{u, u, u} F J ∧ IsPrimeAlgebra F J ∧
    ¬ IsHermitianType.{u, u, w} F J ∧ ¬ IsBilinearFormType.{u, u, w} F J)
```

The definitions are in [H2ALG/Defs.lean](H2ALG/Defs.lean) and the theorems `main_A` and `main_B` in [H2ALG/Main.lean](H2ALG/Main.lean). `[NeZero (2 : F)]` says that the characteristic is not 2. `IsSpecial` does not ask the embedding to keep 1, which makes "not special" the stronger claim. `IsHermitianType` and `IsBilinearFormType` say that the algebra is isomorphic to one of the two known types.

Some steps are argued differently from the [written proof](../proof.md): the obstruction is proved only for the five elements needed, and the example that is not of bilinear form uses a shorter choice of elements.

## Not covered by Lean

- Lemma 1 and Corollary 2 in general.
- That the 16-dimensional algebra is a quotient of a free algebra, with the dimension count. Lean gives it by its multiplication.
- That the 15-dimensional algebra of Theorem B is the one of Theorem A. The proof uses the same one, but the statement does not say so.
- The Remarks.
- That the statements are the ones asked for in the source paper. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 19 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
