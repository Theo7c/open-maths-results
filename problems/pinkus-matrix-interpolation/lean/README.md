# Lean check: the P-matrix library

**Status: both conjectures are disproved in Lean.** This page describes the P-matrix library `PINKUS`; the strictly totally positive library `PINKUSSTP`, the current statements, limits and build command are in [REPORT.md](REPORT.md). The Lean code was written by Claude.

## Statements proved

```lean
theorem explicit_counterexample : ExplicitStatement
theorem sufficiency_fails_range : RangeStatement
theorem conjecture_fails_for {n k : ℕ} (hk : 3 ≤ k) (hn : k < n) : ¬ PinkusConjectureFor n k
theorem pinkus_conjecture_false : NegationStatement
```

The definitions are in [PINKUS/Defs.lean](PINKUS/Defs.lean) and the theorems in [PINKUS/Main.lean](PINKUS/Main.lean). `PinkusConjectureFor n k` says that, for k linearly independent vectors x and any k vectors y in ℝⁿ, a P-matrix taking each x to its y exists if and only if Pinkus's condition holds. `ExplicitStatement` is about the exact 4 × 3 example in [the paper proof](../p-matrices-counterexample.md). `RangeStatement` says that the condition is not sufficient for any n ≥ 4 and 3 ≤ k ≤ n − 1.

## Not covered by Lean

See [REPORT.md](REPORT.md).
