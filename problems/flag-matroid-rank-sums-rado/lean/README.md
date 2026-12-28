# Lean check: Rado valuations from flag matroid rank sums

**Status: complete for the conjecture.** The Lean code was written by Claude. The formal statement was compared with the source paper by two other AI models, and not by a human.

## Statement

```lean
def Statement : Prop :=
  ∀ (E : Type u) [Finite E] (k : ℕ) (M : Fin k → Matroid E), IsFlagMatroid M →
    ((∀ a : Fin k → ℝ, (∀ i, 0 < a i) → IsRadoValuation (weightedRank M a)) ↔
      ∃ a : Fin k → ℝ, (∀ i, 0 < a i) ∧ IsRadoValuation (weightedRank M a))

theorem rado_conjecture : Statement
```

This is Conjecture 3.18 of N. Vaduthala, [arXiv:2611.18989v1](https://arxiv.org/abs/2611.18989v1). The definitions are in [RADO/Defs.lean](RADO/Defs.lean) and the theorems in [RADO/Main.lean](RADO/Main.lean).

| Lean theorem | Content |
|---|---|
| `rado_conjecture` | the conjecture, for every flag matroid on a finite set |
| `rado_all_weights` | the Theorem of the [written proof](../proof.md): from a representation for one choice of positive weights, the same graph and the same matroid serve every choice of nonnegative weights. It says that suitable edge weights exist, without giving their formula |

[RADO/Sanity.lean](RADO/Sanity.lean) tests the definitions: for example, a positive multiple of one rank function is a Rado valuation, and the function of the source's Proposition 3.17 is not. That this function is the rank sum of the source's flag matroid is not shown in Lean.

## Points to check

- A quotient is defined as in the source: N = Q/X and M = Q\X for some finite matroid Q and some set X.
- Repeated matroids and matroids of rank 0 are allowed. So is the empty sequence, which is harmless.
- The bipartite graph is finite and has no parallel edges. Parallel edges would change nothing, since only the heaviest one matters.
- Edge weights are real numbers of any sign, and the empty matching is allowed.

## Not covered by Lean

- Part (iii) of the Corollary in the written proof, as a separate equivalence.
- The hand checks at the end of the written proof.
- Which flag matroids give Rado valuations.
- Anything about earlier work or novelty. A bounded [search](../PRIOR-ART.md) found no earlier Lean proof of this result, which does not show that none exists.

**Differences from the written proof.** Lean follows the same plan, but several steps are done differently, and these changes were not part of any review of the written proof.

- The written proof cites two textbook theorems, on matroid union and on matroids induced by bipartite graphs. Lean uses neither. It proves one theorem in their place: Rado's theorem for monotone submodular set functions, in [RADO/RankFn.lean](RADO/RankFn.lean). Several public libraries already have a Lean version of Rado's theorem on independent transversals, among them Peter Nelson's Matroid library, CSLib Frontier and Lean Pool. Nothing was copied from them.
- Lemmas 2 and 4 and Proposition 5 have different arguments.
- The original graph is kept, where the written proof passes to a smaller one.

So Lean confirms the statements, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed, with style warnings only |
| Replay of all 9 modules in Lean's kernel | passed |
| Axioms used by the two theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say it matches |
