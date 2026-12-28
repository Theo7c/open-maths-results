# Lean check: a Krull domain with class group ℤ in which every flat overring is a localization

**Status: complete for Theorem A of the [written proof](../proof.md), and so for Zafrullah's question.** Theorems B, C and D are not in Lean. The Lean code was written by Claude. The formal statement was compared with the source paper by other AI models, and not by a human.

## Statement

```lean
def FullStatement : Prop :=
  ∀ (k : Type u) [Field k], ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
    (_ : IsKrullDomain R), GloballyPerinormal R ∧ Nonempty (DivisorClassGroup R ≃+ ℤ) ∧
      (∀ S : Subalgebra R (FractionRing R), Module.Flat R S → ∃ W : Submonoid R, IsLocalization W S) ∧
      ¬ IsNoetherianRing R

theorem theoremA_full : FullStatement
```

In words: over every field k there is a Krull domain R with class group ℤ, not Noetherian, in which every flat overring is a localization. R is also globally perinormal: every overring satisfying going-down is a localization. The statement is in [KRULLGP/Full.lean](KRULLGP/Full.lean) and the definitions are in [KRULLGP/Defs.lean](KRULLGP/Defs.lean).

| Lean theorem | Content |
|---|---|
| `theoremA_full` | all of the written Theorem A |
| `theoremA` | the same without the flat and "not Noetherian" clauses |
| `converse_false` | "globally perinormal implies torsion class group" is false for Krull domains, so the converse of Theorem 6.4(1) of Epstein and Shapiro, [arXiv:1501.03411v4](https://arxiv.org/abs/1501.03411v4), fails |

## Points to check

- `IsKrullDomain`, `DivisorClassGroup` and `GloballyPerinormal` are defined here. The first and the last follow the source's own definitions. The source prints no definition of the class group, so the standard one is used: finitely supported integer functions on the height-one primes, modulo principal divisors.
- "Overring" means a ring between R and its fraction field, not only a local one.
- The formal statement was compared with Epstein and Shapiro's paper. Zafrullah's note, which asks the question in terms of flat overrings, was not part of that comparison. The flat clause is meant to be exactly its condition "f-qr".

## Not covered by Lean

- Theorems B, C and D, the partial results for Noetherian domains.
- The literal first question of Epstein and Shapiro, about k[X, Y, Z, W]/(XW − YZ), and the converse in dimension 3 or for Noetherian domains.
- The remark in the written proof on the class group of R localized at m.
- Whether the result is new.

**Differences from the written proof.** The Lean proof was made from an earlier version of the text; Theorem A is the same there apart from the way it cites Epstein and Shapiro's theorem. The ring is built in the same way, with slightly different degrees. The step from overrings to localizations (A4) uses going-down directly instead of flatness, so the cited results on flat overrings are not needed, and A4 as written is not checked. The proof that R is not Noetherian uses other primes than A5. So Lean confirms the statement, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 16 modules in Lean's kernel | passed |
| Axioms used by the theorems above | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the source | Claude Sonnet (Anthropic, same family as the author) read the arXiv text; Gemini Helium (Google) compared the full statement with the written theorem and with quotes from the paper. Both say it matches, with notes that were then dealt with |
