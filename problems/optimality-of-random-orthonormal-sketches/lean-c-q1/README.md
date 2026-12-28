# Partial Lean check: part (c) also fails for q = 1

**Status: one counterexample to part (c), over the complex numbers with n = r = 3, ℓ = 2 and q = 1.** The [first folder](../lean/README.md) has parts (a) and (b), and a counterexample to (c) with q = 0. The source writes q ∈ ℕ and does not say whether that includes 0; with this second example, (c) is refuted over the complex numbers under both readings. The Lean code was written by Claude. The formal statement was compared with the paper by two AI models, one of them from another company, and not by a human.

## Statement proved

```lean
def NystromOptimalPos (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ n l r q : ℕ, 1 ≤ q → q + alpha 𝕜 < l → l ≤ r → r ≤ n → NystromOptimalAt.{u} 𝕜 n l r q

theorem fullStatement : ¬ NystromOptimalPos.{0} ℂ
```

The definitions are in [SKETCHC/Defs.lean](SKETCHC/Defs.lean) and the theorem in [SKETCHC/Main.lean](SKETCHC/Main.lean) (there stated through the name `FullStatement`). `NystromOptimalAt` is part (c) of the source's Conjecture 7.1 for one choice of ranks, with the same definitions as the first folder. In the example the conjectured constant is 1, and Lean proves that a particular algorithm has a worst-case ratio of at most 1 − κ²/64, where 0 < κ ≤ 1/4.

## Limits

- **This is not a check of the [written proof](../proof.md) for q ≥ 1.** That proof treats all such cases, over the real and complex numbers, by a different argument. Lean neither confirms nor contradicts it.
- The random embedding in the example has full rank almost surely (it fails on a set of probability 0), as a Gaussian embedding does. It is not orthonormal; the conjecture allows any full-rank random embedding.
- Algorithms are assumed measurable, which the source does not mention. The algorithm in the example is measurable.
- Not in Lean: (c) over the reals, other parameters, when exactly (c) holds, and part (d).
- That the statement is the one conjectured in the source paper is a matter of reading the source.
- Lean says nothing about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 11 modules under `SKETCHC/` in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Claude Sonnet and Gemini Helium (Google): matches, with the limits above |
