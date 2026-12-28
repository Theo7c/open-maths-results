# Lean check: minimal degrees of supercharacter constituents of UT_n(q)

**Status: complete for Conjecture 2.16 and for the bound on the number of constituents.** The Lean code was written by Claude. The formal statements were compared with the source by two other AI models, and not by a human.

## Statements

```lean
def Conjecture216 : Prop :=
  ∀ (n : ℕ) (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (Λ : SetPartition n) (a : Labelling Λ F) (e : ℕ),
      (e : ℚ) < (d Λ : ℚ) - (((Cr Λ).card : ℚ) + (m Λ : ℚ)) / 2 → numConst ψ a e = 0

def ConstituentBound : Prop :=
  ∀ (n : ℕ) (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (Λ : SetPartition n) (a : Labelling Λ F),
      (constituents ψ a).encard ≤ ((Fintype.card F ^ m Λ : ℕ) : ℕ∞)

theorem conjecture_2_16 : Conjecture216
theorem constituent_bound : ConstituentBound
```

The source is M. Y. Lim, [arXiv:2612.35750v1](https://arxiv.org/abs/2612.35750v1). The definitions are in [UTC/Defs.lean](UTC/Defs.lean) and the theorems in [UTC/Main.lean](UTC/Main.lean).

| Lean theorem | Content |
|---|---|
| `conjecture_2_16` | Conjecture 2.16, for every n, every finite field, every nontrivial ψ, every set partition Λ and every labelling of its arcs |
| `constituent_bound` | the supercharacter has at most q^m(Λ) irreducible constituents, for every q: the source's Theorem 2.15 without the condition p ≥ n, and the Corollary of the [written proof](../proof.md). This bound is not new |

## Points to check

- The source defines N_{Λ,e}(q) through any supercharacter of shape Λ, because the labels do not matter. Lean proves the result for every labelling and every ψ, so it does not need that fact.
- A chain is "maximal" if it is not a contiguous part of a chain that is one step longer.
- The supercharacter is given by the usual formula for an induced character. An irreducible constituent is an irreducible character whose inner product with the supercharacter is not zero.
- The number of constituents is counted so that 0 can only mean "none", never "infinitely many".
- [UTC/Tests.lean](UTC/Tests.lean) prints the arcs, crossings and chains of three of the source's examples (2.1, 2.14 and 5.4). It proves nothing. The printed values are in the log, and an AI compared them with the source.

## Not covered by Lean

- The last section of the written proof, on the source's Conjecture 1.3 (the small-degree asymptotic). It rests on further published results.
- André's bijection, which the written proof cites as input C1. Lean neither proves nor assumes it.
- Whether the result is new. The search for earlier Lean versions was not finished. GitHub shows no Lean version of this conjecture under the paper's arXiv number, going by the names of the files found, and one web search found none. Large public collections of Lean proofs were not searched for it.

**Related Lean work by the source's author.** M. Y. Lim's public repository [mlyean/lean-nc-max](https://github.com/mlyean/lean-nc-max) (commit `3f4bd09`, 4 December 2026) formalises a companion paper, [arXiv:2612.04923](https://arxiv.org/abs/2612.04923). Its Theorem 1.2 bounds the number of arcs plus the number of maximal chains of a 3-noncrossing set partition of [n] by ⌊n(n+6)/12⌋. Its Theorem 1.3 counts the 3-noncrossing partitions where arcs plus odd-length maximal chains reach that bound. It already defines the arcs and maximal chains of a set partition in Lean, and it is earlier than the code here. Its two theorems are about set partitions only: they do not mention groups or characters, and they are not Conjecture 2.16. We read its README and the two theorem statements, not its proofs. The code here was written without opening it.

**Differences from the written proof.** The main idea is the same, but Lean works with the space V on which N acts by λ inside an irreducible constituent. It proves directly that the constituent has degree at least [UT_n(q) : S] · dim V, which replaces André's bijection. It adds one 2-chain at a time, and it proves only the direction of the chain count that is needed. The bound on the number of constituents uses Bessel's inequality. So Lean confirms the two theorems, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 11 modules in Lean's kernel | passed |
| Axioms used by `conjecture_2_16` and `constituent_bound` | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statements compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say they match. They had notes on wording, since fixed; after that only one comment in the Lean files changed |
