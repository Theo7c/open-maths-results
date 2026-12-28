# Lean check: Theorem A, with the constant max(1, N − 1)

**Status: complete for Theorem A of the [written proof](../proof.md), which answers Question 4.7 for nonzero proper graded ideals over a perfect field, with one constant for all of them, and for the answer yes to Question 4.6 when N ≤ 2.** The Lean code was written by Claude. The formal statement was compared with the paper by two AI models, one of them from another company, and not by a human.

## Statement proved

```lean
def TheoremA : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) k)),
    IsGraded I → I ≠ ⊥ → I ≠ ⊤ → ∀ n : ℕ, 1 ≤ n →
      alpha (symbolicPower I (n - max 1 (N - 1))) < alpha (symbolicPower I n)
```

The definitions are in [SYMB47A/Defs.lean](SYMB47A/Defs.lean) and the theorems in [SYMB47A/Main.lean](SYMB47A/Main.lean). They use the same definitions of `symbolicPower`, `alpha` and `IsGraded` as the [first folder](../lean/README.md). The main theorem, `fullStatement`, also proves that the minimum in `alpha` is reached and that the answer to Question 4.6 is yes for N ≤ 2. Question 4.7 as worded (some A > 0, all large n) follows at once from `theoremA`. No cited theorem is assumed.

## Limits

- **The constant is best possible only for N ≥ 3 in characteristic p > 0** (proved in the [first folder](../lean/README.md)), and trivially for N ≤ 2. In characteristic 0 the source had already shown that A = 1 works.
- **The Lean proof is not a line-by-line check of the written proof.** It uses two parameters and suitable derivations in place of p-bases, avoids Q-th roots of ring elements, and proves by a length count the reduction to D generators that the written proof cites. It also proves the case of characteristic 0.
- Not in Lean: Theorem 1 as worded (Lean has it for the local rings of S and the partial derivatives, which is what Theorem A needs), the corollary in section 4, and the computed checks in section 5.
- `n - A` stops at 0 in Lean, where the symbolic power is the whole ring, as in the paper.
- That the statement is the one asked in the source paper is a matter of reading the source.
- Lean says nothing about earlier work.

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
| Statement compared with the paper | Claude Sonnet and Gemini Helium (Google): matches |
