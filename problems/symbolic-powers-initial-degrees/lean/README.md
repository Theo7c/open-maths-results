# Lean check: symbolic powers whose initial degree does not grow

**Status: complete for the counterexamples (Theorem B). Theorem A, with its constant max(1, N − 1), is checked in [another folder](../lean-theorem-a/README.md).** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement proved

```lean
def TheoremB : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] (r a e : ℕ),
    2 ≤ r → r ≤ p ^ a → p ^ a ≤ e →
      IsGraded (I k r (p ^ a) e) ∧ I k r (p ^ a) e ≠ ⊥ ∧ I k r (p ^ a) e ≠ ⊤ ∧
      (I k r (p ^ a) e).IsPrimary ∧ (I k r (p ^ a) e).radical = P k r ∧
      ∀ n : ℕ, 1 ≤ n → alpha (symbolicPower (I k r (p ^ a) e) n) = p ^ a * ⌈(n / r : ℚ)⌉₊
```

The definitions are in [SYMB47/Defs.lean](SYMB47/Defs.lean) and the theorems in [SYMB47/Main.lean](SYMB47/Main.lean). `alpha I` is the least degree of a nonzero form in I, and `symbolicPower I n` is defined with all associated primes, as in the source. Here N = r + 1.

Two consequences are proved too. `question46Fails`: the answer to Question 4.6 is no for every N ≥ 3 and every field of characteristic p > 0. `noSmallerConstant`: for the same N and fields, no constant smaller than N − 1 works in Question 4.7.

## Not covered here

- **Theorem A** and the positive answer to Question 4.6 for N ≤ 2. Both are proved in [another folder](../lean-theorem-a/README.md).
- The remarks and corollaries in the other sections.
- That the statements are the ones asked for in the source paper. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 6 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, for Theorem B only |
