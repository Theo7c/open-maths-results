# Lean check: unions of two free semigroups of rank 2

**Status: complete for both parts of the question.** The Lean code was written by Claude. The formal statements were compared with the source paper by two other AI models, and not by a human.

## Statements

```lean
def PartA : Prop :=
  ∃ (S : Type) (_ : Semigroup S), IsUnionOfTwoFree S ∧ ¬ FinitelyPresented S

def PartB : Prop :=
  ¬ ∃ (S : Type u) (_ : Semigroup S), IsUnionOfTwoFree S ∧ ¬ ResiduallyFinite S

theorem partA : PartA
theorem partB : PartB
```

This is Question 5.2 of Abu-Ghazalh and Ruskuc, [arXiv:1205.6169v2](https://arxiv.org/abs/1205.6169v2): (a) yes, (b) no. The definitions are in [UNION2F/Defs.lean](UNION2F/Defs.lean) and the theorems in [UNION2F/Main.lean](UNION2F/Main.lean).

| Lean theorem | Content |
|---|---|
| `partA` | some disjoint union of two free semigroups of rank 2 is not finitely presented |
| `partB`, `residuallyFinite` | every such union is residually finite (Theorem 2 of the [written proof](../proof.md)) |
| `example_properties` | the explicit example is such a union, is not finitely presented and is residually finite (Theorem 1) |
| `Ex.ρ_ker` | the example in Lean is the quotient described in the written proof |
| `FinitelyPresented.change` | being finitely presented does not depend on the finite generating set |

## Points to check

- (a) and (b) are read as two separate questions. Read as asking for one semigroup that fails both, the answer is no, by (b).
- The two parts are subsemigroups. They need not be ideals, as in the source.
- The source does not define "finitely presented" separately. The standard meaning is used: some presentation has finitely many generators and finitely many relations.

## Not covered by Lean

- Free semigroups of other ranks, and three or more parts.
- The journal version of the source, which was not compared.
- Anything about novelty. For an earlier Lean proof, GitHub code was searched only for the arXiv number and one phrase, and 22 public proof collections for the number and a few phrases. None was found; this does not show that none exists.

**Differences from the written proof.** The statements are the same, but several steps are done differently, and these changes were not part of any review of the written proof.

- The example is defined by pairs (word, index), then shown to be the quotient in the written proof.
- "Not finitely presented" uses an invariant congruence instead of a chain of single steps.
- Lemma A does not use a free group, and its mixed case uses a different congruence. Lemma K counts prefixes instead of using an infinite word.
- That the example is residually finite comes from Theorem 2, not from a separate argument.

So Lean confirms the statements, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 6 modules in Lean's kernel | passed |
| Axioms used by the theorems above | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statements compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say they match |
