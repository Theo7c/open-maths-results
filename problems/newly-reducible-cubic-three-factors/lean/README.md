# Lean check: a cubic whose second iterate is a product of three cubics

**Status: complete for the example and for Question 1.9.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement

```lean
theorem question_1_9 : ∃ f : ℚ[X], f.natDegree = 3 ∧ Irreducible f ∧
    ∃ g₁ g₂ g₃ : ℚ[X], f.comp f = g₁ * g₂ * g₃ ∧
      (g₁.natDegree = 3 ∧ g₂.natDegree = 3 ∧ g₃.natDegree = 3) ∧
      (Irreducible g₁ ∧ Irreducible g₂ ∧ Irreducible g₃) ∧
      (¬ Associated g₁ g₂ ∧ ¬ Associated g₁ g₃ ∧ ¬ Associated g₂ g₃)
```

It is in [CUBIT16/Main.lean](CUBIT16/Main.lean), with `main`, which states the same for the explicit f and factors of [the paper proof](../proof.md). "Distinct" is proved in a stronger form: no two factors are equal even up to a constant.

## Not covered by Lean

- How the example was found (steps 1 to 4 of the paper proof). The theorem does not need it.
- The closing remarks of the paper proof, such as that no rescaling of f has integer coefficients.
- Anything about earlier work.

The irreducibility proof differs from the paper: it shows there is no root modulo 5, instead of using Eisenstein's criterion at 7.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of the module in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits listed above |
