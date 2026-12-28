# Lean check: subdirect products C × S with S finite

**Status: complete for Theorems A and B of the [written proof](../proof.md), and so for the first two of the source's three closing questions.** The Lean code was written by Claude. The formal statements were compared with the source paper by two other AI models, and not by a human.

## Statements

```lean
def Question1No : Prop :=
  ¬ Question1 ∧ ¬ Question1Iso ∧ Regular (Fin 2) ∧
    #(SP (Multiplicative (ℤ × ℤ)) (Fin 2)) = 𝔠 ∧
    #(Classes (Multiplicative (ℤ × ℤ)) (Fin 2)) = 𝔠

def TheoremB : Prop :=
  ∀ (S : Type v) [Semigroup S] [Finite S] [Nonempty S],
    [ IsLeftGroup S ∨ IsRightGroup S,
      ∀ (C : Type) [CommSemigroup C], SemigroupFG C → Countable (SP C S),
      ∀ (C : Type) [CommSemigroup C], SemigroupFG C → Countable (Classes C S),
      #(Classes (Multiplicative (ℕ × ℕ)) S) < 𝔠 ].TFAE

theorem question1No : Question1No
theorem theoremB : TheoremB
theorem theoremA : TheoremA
```

The questions are from Clayton, Reilly and Ruškuc, [arXiv:2404.18122v1](https://arxiv.org/abs/2404.18122v1), Section 5. `SP C S` is the set of subdirect products in C × S, and `Classes C S` is the same set up to isomorphism. `Question1` and `Question1Iso` are the first question, counted in these two ways. The definitions, and the full statement of `TheoremA`, are in [CSUBDIR/Defs.lean](CSUBDIR/Defs.lean); the theorems are in [CSUBDIR/Main.lean](CSUBDIR/Main.lean).

| Lean theorem | Content |
|---|---|
| `question1No` | the first question has the answer no: for S = {0, 1} under multiplication and G = ℤ² there are exactly continuum many subdirect products, as sets and up to isomorphism |
| `theoremB` | the second question: for finite non-empty S, the count is countable for every finitely generated commutative semigroup C exactly when S is a left group or a right group; ℕ₀² alone decides it |
| `theoremA` | the count for G × S, for every finitely generated abelian group G, by torsion-free rank |

## Points to check

- The source does not say whether subdirect products are counted as sets or up to isomorphism. Both readings are covered.
- C and G are written multiplicatively in Lean. "Countable" includes finite.
- In `theoremB`, C ranges over Lean's lowest universe. This loses nothing, because a finitely generated C is countable, but that remark is not itself a Lean theorem. `countable_of_group` proves that left and right groups give countable counts for C in any universe.
- The second question asks for "a characterisation". That ours is the kind wanted is a judgement.

## Not covered by Lean

- The third closing question (bicyclic monoid, free monogenic inverse monoid).
- The remark in the written proof that ℤ² × {0, 1} is the smallest example.
- The journal version of the source, which was not compared for the Lean statements.
- Whether the result is new. DeepMind's [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2404.18122) has a Lean version of the source's own Main Theorem; its README says the three closing questions are left unformalized. Only that README and the file names were read, and nothing was copied from it.

**Differences from the written proof.** The case of rank 1 with S regular is proved here directly, while the written proof cites the source's Main Theorem. Lemma 1 is replaced by a weaker statement that is enough. The uncountable families are built from any proper ideal and from subsets of ℕ, not from half-planes. So Lean confirms the statements, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 11 modules in Lean's kernel | passed |
| Axioms used by the theorems above | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statements compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say they match, with notes that were then dealt with |
