# Lean check: uniform witness families, d = 2s − 1

**Status: complete for the theorem and for the exact maximum.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement

```lean
def Exact : Prop := ∀ s : ℕ, 2 ≤ s → ∃ N : ℕ, ∀ n ≥ N,
  IsGreatest {k | ∃ F : Finset (Finset (Fin n)), Uniform (2 * s) F ∧ Witnessed s F ∧ F.card = k}
    ((n - 1).choose (2 * s - 1))

theorem exact : Exact
```

The definitions are in [WIT32/Defs.lean](WIT32/Defs.lean) and the theorem in [WIT32/Main.lean](WIT32/Main.lean). `Uniform (2 * s) F` says that every member of F has 2s elements. `Witnessed s F` says that every member A has an s-element subset B with A ∩ A′ ≠ B for every member A′. The lower bound (all sets through one point), which the paper proof cites, is proved here too.

## Not covered by Lean

- The paper's own argument for Lemma 4. Lean proves the lemma, up to constants, by a different and shorter argument.
- The remarks after the proof, including the bound on near-extremal families and the example at n = 7.
- An explicit N. Neither the paper proof nor Lean gives one.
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
