# Lean check: a minimal complement in no co-minimal pair

**Status: complete for the Theorem and for the question as worded in arXiv version 2.** The Lean code was written by Claude. The formal statements were compared with the source by two other AI models, and not by a human.

## Statements

```lean
def SourceQuestion : Prop :=
  ∃ S : Set ℤ, ArisesAsMinimalComplement S ∧ HasMinimalComplement S ∧ ¬ InCoMinimalPair S

theorem statement : Statement
theorem sourceQuestion : SourceQuestion
```

This is the third question in Section 6 of Burcroff and Luntzlara, [arXiv:2006.12481v2](https://arxiv.org/abs/2006.12481v2). The definitions are in [MINCOMP/Defs.lean](MINCOMP/Defs.lean) and the theorems in [MINCOMP/Main.lean](MINCOMP/Main.lean).

| Lean theorem | Content, for C = {0, 2, 4, ...} ∪ {-1, -5, -9, ...} |
|---|---|
| `part1` | {0, 1, 2, 3} is a minimal complement to C |
| `part2` | C is a minimal complement to {0, 1} ∪ {-2, -6, -10, ...} |
| `part3` | C is in no co-minimal pair, whatever the other set of integers is |
| `statement` | the three parts together: the Theorem of the [written proof](../proof.md) |
| `sourceQuestion` | the question, answered yes |

## Points to check

- "Minimal" means that no proper subset is a complement, as in the source. The written proof removes one element at a time; Lean proves that this is equivalent.
- Any sets of integers are allowed, including empty ones. An empty set is never a complement.

## Not covered by Lean

- The narrower question about eventually periodic sets, which stays open. In the source's sense those sets are bounded below, and C is not.
- The journal version of the question, which was not read.
- Earlier Lean work: a bounded search on 28 December 2026 found no Lean version of this result, which does not show that none exists. A program searched the .lean and .md files of seven public collections; "co-minimal pair" and the paper number occur in none. One of them, formal-papers, already defines minimal additive complements in Lean and has criteria for eventually periodic sets; its statements were listed, its proofs not read, and nothing was copied from it. GitHub code search for "co-minimal pair" in Lean files was not completed.

**Differences from the written proof.** Lean follows the same three cases for part 3, with two shorter arguments. In Case A it looks at two very negative integers that differ by 2. In Case C it proves only what is needed about the unbounded parity class. So Lean confirms the statements, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of both modules in Lean's kernel | passed |
| Axioms used by `statement` and `sourceQuestion` | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statements compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say they match |
