# Lean check: quasi-n-factorial atomic domains that are not unique factorisation domains

**Status: complete for the Theorem.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement

```lean
def MainStatement : Prop :=
  ∀ (N : ℕ) (_ : 2 ≤ N) (k : Type u) [Field k] [Countable k],
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S),
      BoundedFactorization S ∧
      (∀ s : S, IsUnit s ↔ ∃ c : k, c ≠ 0 ∧ algebraMap k S c = s) ∧
      IsIntegrallyClosed S ∧
      (∀ n, 2 ≤ n → n ≤ N → QuasiFactorial n S) ∧
      ¬ UniqueFactorizationMonoid S
```

The definitions are in [UFDN/Defs.lean](UFDN/Defs.lean) and the theorem `main` in [UFDN/Main.lean](UFDN/Main.lean). `QuasiFactorial n S` says that two equal products of n atoms agree up to order and associates. `BoundedFactorization` says that S is atomic and that each nonzero nonunit has a bound on the length of its factorisations. `quasiTwo` is the case N = 2. `noFiniteSet` says that uniqueness at any finite set of lengths does not give unique factorisation.

The argument is that of the [written proof](../proof.md), with different bookkeeping. Nagata's theorem, which the written proof cites, is proved here in the form needed.

## Not covered by Lean

- That the starting ring is k[s², st, t²]. Lean builds a copy of it in another way and does not prove that the two agree.
- The remarks, except the one on finite sets of lengths.
- That the statement answers the published questions. That is a matter of reading the sources.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 10 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
