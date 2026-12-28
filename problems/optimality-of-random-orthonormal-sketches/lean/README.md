# Partial Lean check: optimality of sketch-and-solve and randomised low-rank approximation

**Status: partial. Parts (a) and (b) are checked in full. For part (c), this folder has one counterexample, over the complex numbers with q = 0; [another folder](../lean-c-q1/README.md) has one with q = 1. When exactly (c) holds, and everything about generalised Nyström approximation, are not checked.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statements proved

```lean
theorem partA : SketchAndSolveOptimal ℝ ∧ SketchAndSolveOptimal ℂ
theorem partB : RandomizedSVDOptimal ℝ ∧ RandomizedSVDOptimal ℂ
theorem partC : ¬ NystromOptimal.{0} ℂ
```

The definitions are in [SKETCH/Defs.lean](SKETCH/Defs.lean) and the theorems in [SKETCH/Main.lean](SKETCH/Main.lean). `SketchAndSolveOptimal`, `RandomizedSVDOptimal` and `NystromOptimal` state parts (a), (b) and (c) of the source's Conjecture 7.1: for every random embedding of full rank and every algorithm using the same data, the worst-case ratio of expected error to best possible error is at least the source's constant.

- In (a) and (b) the algorithm may use extra randomness. This makes the lower bounds stronger.
- `partC` uses one example, with n = r = 2, ℓ = 1, q = 0, and an embedding with four values. The source writes q ∈ ℕ and does not say whether that includes 0. If its ranks start at 1, this example does not refute (c) as the source means it, but the [example with q = 1](../lean-c-q1/README.md) does.
- `lsq_pos` and `tailSq_pos` show that the errors divided by in (a) and (b) are never zero.

The Lean proof of (a) and (b) does not use the results that [the paper proof](../proof.md) cites from the source.

## Not covered by Lean

- **When exactly (c) holds.** Neither the true cases nor the other false ones are checked. In particular, Lean has no counterexample over the reals, and with q ≥ 1 only the [one example](../lean-c-q1/README.md) in the other folder.
- **Part (d)**, on generalised Nyström approximation.
- That the standard algorithms reach the constants in (a) and (b). The conjecture states only the lower bounds.
- Algorithms that are not measurable. Lean, like the paper proof, assumes measurability; the source does not mention it.
- That the statements answer the published conjecture. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 17 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, for the parts covered |
