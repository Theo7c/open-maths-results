# Lean check: the tilted CHSH operator inequality

**Status: the operator inequality is checked for every α ∈ [0, 2) and all angles. The step from it to Conjecture 1 is not in Lean.** The Lean code was written by Claude.

## Statement proved

```lean
def OperatorInequality : Prop :=
  ∀ α a b : ℝ, 0 ≤ α → α < 2 → a ∈ Set.Icc 0 (π / 2) → b ∈ Set.Icc 0 (π / 2) →
    (K α a b - (s α : ℂ) • W α a b - (μ α : ℂ) • (1 : M4)).PosSemidef

theorem operatorInequality : OperatorInequality
```

The definitions are in [TCHSH/Defs.lean](TCHSH/Defs.lean) and the theorem in [TCHSH/Final.lean](TCHSH/Final.lean). They follow the appendix of [arXiv:1902.00870v4](https://arxiv.org/abs/1902.00870v4): `W` is the tilted CHSH operator, `Φ` the target state, `K` the result of applying the two dephasing channels to it, and `s`, `μ` the paper's constants. `ΛB` takes Bob's effective angle, which `K` supplies as `h α b`. [TCHSH/Sanity.lean](TCHSH/Sanity.lean) proves simple facts about the definitions, for example that `Φ` is a projection with trace 1.

## How the proof goes

It follows [the paper proof](../proof.md), with a different computation:

- Lean proves that a small checker is right: it bounds functions of three variables by polynomials of degree 6 with an error term. Lean's kernel then runs the checker on 279 boxes, in place of about 1.3 million interval boxes. No outside program is trusted.
- 152 boxes show that the determinant is positive away from the points where it vanishes, using second derivatives near the two curves of zeros.
- 127 boxes treat the neighbourhoods of the double zeros at α = 0, where a Schur complement is shown to be positive definite.
- An eigenvalue cannot change sign on a connected set where the determinant is not zero. Taking limits gives the remaining points, and the symmetry a ↦ π/2 − a the other half of the angles.

## Not covered by Lean

- Section III of the source, which turns the operator inequality into the bound on extractability (Conjecture 1). It is cited. It reduces general measurements to pairs of qubits, builds the extraction channels from the blocks, and passes from the inequality to the fidelity. The source works in finite dimensions.
- That the statement is the one in the source. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 and 29 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log). `lake build` was run only as a trial of two parts (`TCHSH.Sanity` and `TCHSH.Funcs3`), and passed; the whole package was compiled file by file.

| Check | Result |
|---|---|
| All 157 files compiled from an empty folder, one by one with `lean` | passed |
| Replay of all 157 files in Lean's kernel (`leanchecker`) | passed |
| Axioms used by the theorem | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the source | GPT 6.3 Astra (OpenAI) and Claude (the author of the Lean code): every definition, the constants and the ranges match the operator inequality in the source. GPT did not run Lean or check the proof |
