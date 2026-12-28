# Lean check: forbidding one backedge graph gives infinitely many minimal tournaments

**Status: the theorem is checked for every ordered graph B on at least three vertices.** The Lean code was written by Claude. Gemini and a separate Claude reviewer compared the formal statement with the published conjecture; no human has.

## Statement proved

```lean
def FullStatement : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B : SimpleGraph (Fin k), InfinitelyManyObstructions B

theorem full : FullStatement
```

The definitions are in [BACK/Defs.lean](BACK/Defs.lean) and the theorem `full` in [BACK/Complete.lean](BACK/Complete.lean). B is a graph on 0, …, k − 1 in its natural order. `InfinitelyManyObstructions B` says that, up to isomorphism, there are infinitely many finite tournaments that cannot be ordered to avoid B while every proper subtournament can. The first remark of [the paper proof](../proof.md) is proved too (`remark_proved`).

Two parts make up the proof:

- `main` in [BACK/Main.lean](BACK/Main.lean): every B that is neither complete nor empty.
- `complete_case` in [BACK/Complete.lean](BACK/Complete.lean), added later on 28 December 2026: complete B. Empty B follows by reversing the order.

## The complete case

This case is not new. It is a consequence of the first theorem of [arXiv:2609.08658v4](https://arxiv.org/abs/2609.08658v4), which the paper proof cites. Lean proves the consequence, not that theorem, by a variant of its construction:

- As there, the vertices lie around a circle, short arcs go forward, and the vertices pointing to any given vertex contain a copy of the previous tournament. The first vertex of any order then extends a backedge clique by one.
- That paper perturbs rational positions so that the copies do not conflict. Here each vertex also carries a label, and two copies never share a pair of vertices.
- That paper's tournaments are themselves critical. Here a set of few vertices leaves a gap on the circle, so it splits into few transitive sets, and minimal obstructions must be arbitrarily large (`gap_top`).

## Not covered by Lean

- The theorem of [arXiv:2609.08658v4](https://arxiv.org/abs/2609.08658v4) itself, which says more (regular, vertex-transitive critical tournaments).
- The other two remarks.
- That the statement is the one conjectured in the source paper. That is a matter of reading the source.
- Anything about earlier work.

In `main`, two steps are argued differently from the paper: the random construction (Lemma 3) uses random transversals of blocks and an exponential moment, and Lemma 5 removes leaf hyperedges one at a time.

`BACK/ErdosSzekeres.lean` is copied from Mathlib's Archive (Bhavik Mehta, Apache 2.0); only its imports and module keywords were changed.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 7 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google) and a separate Claude reviewer: matches for every B. Neither ran Lean |
