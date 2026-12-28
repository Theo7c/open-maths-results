# Lean check: Question 4.7, with a weaker constant

**Status: complete for Question 4.7 as asked. Superseded by a [later Lean proof](../lean-theorem-a/README.md) of Theorem A, with the constant max(1, N − 1) for all nonzero proper graded ideals.** This one is shorter. The Lean code was written by Claude. The formal statement was compared with the paper by two AI models, one of them from another company, and not by a human.

## Statement proved

```lean
def Question47 : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) k)),
    IsGraded I → I ≠ ⊥ → I ≠ ⊤ →
      ∃ A : ℕ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        alpha (symbolicPower I (n - A)) < alpha (symbolicPower I n)
```

The definitions are in [SYMB47X/Defs.lean](SYMB47X/Defs.lean) and the theorems in [SYMB47X/Main.lean](SYMB47X/Main.lean). They use the same definitions of `symbolicPower`, `alpha` and `IsGraded` as the [first folder](../lean/README.md). No cited theorem is assumed.

**Which constant.** In characteristic 0, A = 1 works for every n ≥ 1 (`lt_charZero`); the source had already settled that case. In characteristic p, A = μ + 1 works for every n ≥ 1 when μ elements generate I (`lt_charP`).

## Limits

- **The constant may depend on the ideal I.** It does not depend on n, which is what the question asks. One constant for all nonzero proper graded ideals, namely max(1, N − 1), is proved in the [later folder](../lean-theorem-a/README.md).
- The Lean proof takes a shorter route than the written proof, so it does not check the written proof.
- `n - A` stops at 0 in Lean. This makes no difference for large n.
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
| Replay of all 9 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Claude Sonnet and Gemini Helium (Google): matches, with the constant allowed to depend on the ideal |
