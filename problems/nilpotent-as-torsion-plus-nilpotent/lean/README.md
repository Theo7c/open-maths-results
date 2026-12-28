# Lean check: a nilpotent matrix is torsion plus N with N^k = 0 exactly when its rank is at least n/k

**Status: complete for the published question.** The Lean code was written by Claude. The formal statement was compared with the source paper by other AI models, and not by a human.

## Statement

```lean
def IsTorsionMatrix (T : Matrix ι ι F) : Prop := ∃ s : ℕ, 0 < s ∧ T ^ s = 1

def Decomposes (k : ℕ) (A : Matrix ι ι F) : Prop :=
  ∃ T N : Matrix ι ι F, A = T + N ∧ IsTorsionMatrix T ∧ N ^ k = 0

def Statement : Prop :=
  ∀ (F : Type u) [Field F] (k : ℕ), 2 ≤ k → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    IsNilpotent A → (Decomposes k A ↔ (n : ℚ) / k ≤ A.rank)

theorem main : Statement
```

This is Open Question 2 of Danchev, García and Gómez Lozano, [arXiv:2301.06106v2](https://arxiv.org/abs/2301.06106v2), with the answer yes. The full definitions, with all type-class arguments, are in [TORNIL/Defs.lean](TORNIL/Defs.lean); the theorems are in [TORNIL/Main.lean](TORNIL/Main.lean).

| Lean theorem | Content |
|---|---|
| `main` | the answer, for every field, every k ≥ 2 and every n. Nothing is cited: the cases k = 2 and positive characteristic, which the [written proof](../proof.md) takes from the source, are proved here too |
| `main_rational` | over a field of characteristic 0, a nilpotent matrix with rational entries and rank at least n/k has a decomposition with rational entries |

## Points to check

- The question is read matrix by matrix: for each nilpotent A, a decomposition exists if and only if the rank condition holds. The source proves its own case k = 2 in this form.
- "Index at most k" is N^k = 0, as in the source, so N = 0 is allowed.
- n/k is a fraction, not rounded.
- n = 0 is allowed; both sides then hold.

## Not covered by Lean

- Open Question 1 of the source, matrices that are not nilpotent, and the remark on division rings (section 6 of the written proof).
- Section 2(c) of the written proof, on the characteristic polynomial, and the use of coprime factors in section 4: see below.
- The journal version of the source, which was not compared.
- Whether the result is new: see [prior art](../PRIOR-ART.md).

**Differences from the written proof.** Lean uses no determinants or characteristic polynomials. It combines the relations between the generators directly to show that a divisor of some X^s − 1 kills T, and it does not need the factors to be coprime. For k = 2 it uses an extra version of block B′. In positive characteristic it works over the prime field, where every invertible matrix has finite order.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 12 modules in Lean's kernel | passed |
| Axioms used by both theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google) each read the arXiv version and say the statements match, with notes only. The notes are included above |
