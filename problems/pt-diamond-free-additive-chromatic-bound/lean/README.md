# Lean check: an additive chromatic bound for {P_t, diamond}-free graphs

**Status: complete for the theorem and its corollary for linear forests.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement

```lean
def MainTheorem : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∃ c : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    IndFree (pathGraph t) G → IndFree diamond G →
      G.chromaticNumber ≤ ((G.cliqueNum + c : ℕ) : ℕ∞)

theorem mainTheorem : MainTheorem
```

The definitions are in [PTD/Defs.lean](PTD/Defs.lean) and the theorems in [PTD/Main.lean](PTD/Main.lean). `IndFree H G` says that G has no induced subgraph isomorphic to H. The constant c depends only on t. `mainCorollary` is the same statement with any linear forest in place of the path.

Gyárfás's theorem, which the paper cites, is proved here with a weaker bound that is enough for this proof.

## Not covered by Lean

- The remarks in Section 6 of the paper proof, on the size of the constant.
- The stronger bound χ ≤ max{c, ω}, which is a separate question and is not claimed.
- Anything about earlier work.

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
| Statement compared with the paper | Gemini Helium (Google): matches |
