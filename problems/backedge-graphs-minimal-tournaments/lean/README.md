# Partial Lean check: forbidding one backedge graph gives infinitely many minimal tournaments

**Status: partial. The theorem is checked for every ordered graph B that is neither complete nor empty.** The complete and empty cases rest on a cited theorem that is not proved here. The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement proved

```lean
def MainStatement : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ B : SimpleGraph (Fin k), B ≠ ⊤ → B ≠ ⊥ → InfinitelyManyObstructions B
```

The definitions are in [BACK/Defs.lean](BACK/Defs.lean) and the theorem `main` in [BACK/Main.lean](BACK/Main.lean). B is a graph on 0, …, k − 1 in its natural order. `InfinitelyManyObstructions B` says that, up to isomorphism, there are infinitely many finite tournaments that cannot be ordered to avoid B while every proper subtournament can. The first remark of [the paper proof](../proof.md) is proved too (`remark_proved`).

`full_of_cited` proves the whole theorem **from the assumption** `CitedCompleteCase`, that the complete case holds. That assumption is a cited result, not something Lean has checked.

## Not covered by Lean

- The complete and empty cases outright: the theorem of [arXiv:2609.08658v4](https://arxiv.org/abs/2609.08658v4), and that its critical tournaments are the minimal obstructions for complete B.
- The other two remarks.
- That the statement is the one conjectured in the source paper. That is a matter of reading the source.
- Anything about earlier work.

Two steps are argued differently from the paper: the random construction (Lemma 3) uses random transversals of blocks and an exponential moment, and Lemma 5 removes leaf hyperedges one at a time.

`BACK/ErdosSzekeres.lean` is copied from Mathlib's Archive (Bhavik Mehta, Apache 2.0); only its imports and module keywords were changed.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 5 files with proofs in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
