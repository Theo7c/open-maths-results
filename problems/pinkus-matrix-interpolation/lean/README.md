# Partial Lean check: Pinkus's P-matrix interpolation conjecture is false

**Status: partial. Only the P-matrix counterexample is checked.** The case of two vectors, and everything about strictly totally positive matrices, are not. The Lean code was written by Claude. The formal statement was compared with the written one by another AI model, and not by a human.

## Statements proved

```lean
theorem explicit_counterexample : ExplicitStatement
theorem sufficiency_fails_range : RangeStatement
theorem conjecture_fails_for {n k : ℕ} (hk : 3 ≤ k) (hn : k < n) : ¬ PinkusConjectureFor n k
theorem pinkus_conjecture_false : NegationStatement
```

The definitions are in [PINKUS/Defs.lean](PINKUS/Defs.lean) and the theorems in [PINKUS/Main.lean](PINKUS/Main.lean). `PinkusConjectureFor n k` says that, for k linearly independent vectors x and any k vectors y in ℝⁿ, a P-matrix taking each x to its y exists if and only if Pinkus's condition holds. `ExplicitStatement` is about the exact 4 × 3 example in [the paper proof](../p-matrices-counterexample.md). `RangeStatement` says that the condition is not sufficient for any n ≥ 4 and 3 ≤ k ≤ n − 1.

## Not covered by Lean

- **The cases where the conjecture is true**: k = 1 and k = n (earlier results of others) and k = 2 ([proof](../p-matrices-two-vectors.md)).
- **Strictly totally positive matrices**, the paper's other conjecture.
- That the statement is the one conjectured in the source paper. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 5 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, for the part covered |
