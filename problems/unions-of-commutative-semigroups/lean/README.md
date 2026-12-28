# Lean check: finite unions of finitely generated commutative semigroups

**Status: complete for Question 5.1, parts (a) and (b), and for Theorems 1 and 5 of the [written proof](../proof.md).** The Lean code was written by Claude. The formal statements were compared with the source paper by two other AI models, and not by a human.

## Statements

```lean
def Theorem1 : Prop := ∀ (S : Type u) [Semigroup S], IsFiniteUnion S → IsFinitelyPresented S

def Theorem5 : Prop := ∀ (S : Type u) [Semigroup S], IsFiniteUnion S → IsResiduallyFinite S

def Question51 : Prop :=
  ∀ (S : Type u) [Semigroup S], IsFiniteDisjointUnion S →
    IsFinitelyPresented S ∧ IsResiduallyFinite S

theorem theorem1 : Theorem1
theorem theorem5 : Theorem5
theorem question51 : Question51
```

The question is from Abu-Ghazalh and Ruškuc, [arXiv:1205.6169v2](https://arxiv.org/abs/1205.6169v2), Section 5. The definitions are in [UNIONSG/Defs.lean](UNIONSG/Defs.lean), and the theorems are in [UNIONSG/FinPres.lean](UNIONSG/FinPres.lean) and [UNIONSG/Main.lean](UNIONSG/Main.lean).

| Lean theorem | Content |
|---|---|
| `question51` | the published question, both parts, answered yes: a finite disjoint union of finitely generated commutative semigroups is finitely presented and residually finite |
| `theorem1` | finitely presented, also when the pieces overlap |
| `theorem5` | residually finite, also when the pieces overlap |

## Points to check

- "Finitely presented" is meant for semigroups, not for monoids: a quotient of a free semigroup by finitely many relations.
- Lean allows an empty piece and an empty semigroup. This only adds trivial cases.
- The comparison used arXiv version 2. The journal version was not read.

## Not covered by Lean

- Corollaries 2 and 3 of the written proof, and so Question 5.3 of the source.
- Question 5.2 of the source, which has its own [note](../../unions-of-two-free-semigroups-rank-two/README.md).
- Whether the result is new.

**Differences from the written proof.** The Lean proof adjoins an identity once at the start. In Theorem 1 it imposes fewer relations, and in Theorem 5 it takes shorter routes in Steps 3 to 5. So Lean confirms the statements, not each written step. Rédei's theorem and Dickson's lemma, which the written proof cites, are proved here; B. H. Neumann's theorem is taken from Mathlib, where it is proved.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 14 modules in Lean's kernel | passed |
| Axioms used by the theorems above | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statements compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both read the arXiv text and say they match, with notes on conventions and wording only |
