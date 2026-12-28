# Lean check: three lemmas and the rectangle example

**Status: partial. The main result, the disproof of Conjecture 1, is not proved in Lean.** Lean covers parts of Lemmas 1 to 3 of the [note](../proof.md) and the rectangle example of section 7, with C¹ functions. The Lean code was written by Claude. The formal statement was compared with the note by another AI model, and not by a human.

## Statements

The definitions are in [NEUMANN/Defs.lean](NEUMANN/Defs.lean) and the last theorems in [NEUMANN/Main.lean](NEUMANN/Main.lean). The notation is that of the note.

| Lean theorem | Content |
|---|---|
| `lemma1` | formula (1) of Lemma 1: for 0 < c < m, a C¹ weak solution u, if there is one, has c · (boundary integral of u) = P²/A + c g(c) |
| `lemma2` | if mu_2 < m, then kappa_1 = mu_2 exactly when F(mu_2) ≥ 0 |
| `lemma3` | the upper bound for F(c) from an even eigenfunction, if there is a C¹ one |
| `rectangle` | for the 2 × 1 rectangle, mu_2 = kappa_1 = π²/4, F(mu_2) = 8 + 2π, sin(πx/2) is a mode, and every C¹ mode is even in y |
| `not_conjecture2` | Conjecture 2 of the source, read literally for convex domains and with C¹ modes, is false |

**The rectangle example is not our finding.** It follows from the source's own result on rectangles, so the authors probably meant something narrower. The version for domains with exactly one mirror line is Theorem 4 of the note, which is not in Lean.

## Not covered by Lean

- **Theorems 1 to 4, the Corollary, and Lemmas 4 and 5.** These include every counterexample to Conjecture 1.
- **The rest of Lemma 1:** that u_c exists, is unique and is even, and that F is continuous, strictly decreasing and has the stated limit at mu_2. In Lean, F(c) is *defined* as P²/A + c g(c).
- **C¹ functions instead of H¹.** The note uses H¹. On bounded Lipschitz domains the infima are the same by a standard density theorem, which is **not proved in Lean**.
- mu_2 and m are infima of the Rayleigh quotient. That they are eigenvalues is not proved in general.
- Anything about earlier work.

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
