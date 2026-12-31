# Lean check: the disc is not the minimiser for α < 0 and 0 < α < α\*

**Status: partial.** Section 1.1 and Theorems 1 and 2 of the [note](../disproof.md) are proved in Lean, with C¹ trial functions. Theorem 3 and Corollary 4 are not. The Lean code was written by Claude. The formal statement was compared with the note by another AI model, and not by a human.

This package extends the earlier one for α = 1 alone, which is still in [lean-alpha1/](../lean-alpha1/README.md); its Lean file is included here unchanged as `ROBIN/Alpha1.lean`.

## Statements

The definitions are in [ROBIN/Defs.lean](ROBIN/Defs.lean) and the final theorems in [ROBIN/Main.lean](ROBIN/Main.lean). `FE Ω α` is area times the first Robin eigenvalue with parameter α/perimeter, and `m α` is its infimum over open, convex, bounded, nonempty plane sets. α\* = 2πj'², where j' is the first positive zero of J₁'.

| Lean theorem | Content |
|---|---|
| `robin_section11` | for every 0 < α < 4π/3, some thin triangle beats the disc |
| `robin_theorem1` | for every α < 0, m(α) = −∞, and an explicit triangle beats the disc |
| `robin_theorem2` | for every α > 0, m(α) ≤ α/2; the disc's value is above α/2 exactly when α < α\*; the disc is not a minimiser for 0 < α < α\* |
| `alphaStar_bounds` | 21.28 < α\* < 21.32 |
| `conjecture_false_below` | the disc is not a minimiser at any nonzero α < α\* |

**Credit.** The case α < 0 is not claimed as new. It follows quickly from known thin-domain estimates, among them those in D. Kielty's thesis (2022) and in Krejčiřík, Lotoreichik and Vu (arXiv:2204.03235): see [related work](../RELATED-WORK.md).

## Not covered by Lean

- **Theorem 3** (the infimum is exactly α/2 for 0 < α ≤ 1/25, and is not attained) and **Corollary 4**.
- **C¹ functions instead of H¹.** The infimum is over C¹ functions on the whole plane; the note uses H¹(Ω). For bounded convex domains the two give the same value by a standard density theorem, which is **not proved in Lean**.
- The strict inequality D(α) < α/2 for α > α\*, a remark in the note.
- Anything about earlier work.

## Points to check

- The infima are extended real numbers, so −∞ is a real answer and not a default value.
- Perimeter and boundary integrals use one-dimensional Hausdorff measure of the boundary.
- J₁ is defined by its power series, because this version of Mathlib has no J₀ or J₁.
- Some steps differ from the written proof (for example another cut-off function in Theorem 1). Lean confirms the statements, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 10 modules in Lean's kernel | passed |
| Axioms used by the final theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
