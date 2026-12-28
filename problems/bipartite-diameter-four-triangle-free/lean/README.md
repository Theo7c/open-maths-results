# Lean check: bipartite graphs of diameter at most 4 in triangle-free graphs

**Status: complete for the conjecture.** The Lean code was written by Claude. The formal statements were compared with the journal paper by two other AI models, and not by a human.

## Statements

```lean
def Conjecture3 : Prop :=
  ∀ (W : Type u) [Fintype W] [Nonempty W] (H : SimpleGraph W),
    H.IsBipartite → H.ediam ≤ 4 → AsympBipartite H

theorem conjecture3 : Conjecture3
```

This is Conjecture 3 of Grzesik, Győri, Salia and Tompkins, [Electronic Journal of Combinatorics 30(1) (2023), P1.51](https://doi.org/10.37236/11329). The definitions are in [TFD4/Defs.lean](TFD4/Defs.lean) and the theorems in [TFD4/Main.lean](TFD4/Main.lean). `AsympBipartite H` says that some choice of complete bipartite graphs on n vertices has a number of copies of H whose ratio to the maximum over triangle-free graphs on n vertices tends to 1.

| Lean theorem | Content |
|---|---|
| `conjecture3` | the conjecture, for every finite nonempty bipartite graph of diameter at most 4 |
| `theorem3` | the largest number of copies, divided by n^m, tends to M(p,q)/\|Aut H\|: the limit in Theorem 3 of the [written proof](../proof.md) |
| `theorem1` | in every finite host graph, there are at most as many homomorphisms from H as from the double star with the same colour class sizes (Theorem 1 of the written proof) |

## Points to check

- Copies are subgraphs, not necessarily induced ones.
- The source does not define "asymptotically achieved". Here it means that the ratio tends to 1. Because the limit in `theorem3` is positive, "the difference is of lower order than n^m" says the same.
- The diameter of a disconnected graph is infinite, so H is connected. One vertex is allowed; the empty graph is not.

## Not covered by Lean

- As separate statements: the bound hom(H,G) ≤ M·n^m, and which part sizes attain the maximum.
- Exact values, larger cliques, and the failure for diameter 5, which the written proof only cites.
- Anything about earlier work or novelty. The search for an earlier Lean proof was brief: one web search, which found none.

**Differences from the written proof.** Lean follows the same plan, but some steps are done differently. It uses an explicit weight and one use of Gibbs' inequality instead of entropy, and it counts labelled copies exactly for the lower bound. So Lean confirms the statements, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed, with style warnings only |
| Replay of all 6 modules in Lean's kernel | passed |
| Axioms used by the three theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statements compared with the journal paper | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say they match |
