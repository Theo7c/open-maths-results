# Lean check: tilted CHSH, operator inequality and Conjecture 1

**Status: Conjecture 1 of the source is proved in Lean for every α ∈ [0, 2).** This page describes the operator inequality; [REPORT.md](REPORT.md) describes the step from it to the conjecture, which was added on 30 December 2026. The Lean code was written by Claude.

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

- That the statements are the ones in the source. That is a matter of reading the source; [REPORT.md](REPORT.md) lists the reading choices.
- Anything about earlier work.

## Check it

    MATHLIB_PACKAGES=<packages folder of a built Mathlib at commit d13f23b723> RECHECK=1 ./build.sh

Lean 4.34.1. The output of the last clean run, with the checksum of each file, is [replay-log.txt](replay-log.txt). The operator inequality alone was compared with the source on 29 December 2026 by GPT 6.3 Astra (OpenAI), which did not run Lean, and by Claude, the author of the Lean code. The statement of the conjecture was compared with the source on 30 December 2026 by GPT 6.2 Sol (OpenAI), which also rebuilt and replayed all 162 modules.
