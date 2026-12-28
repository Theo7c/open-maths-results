# Lean check: treewidth of strong and Cartesian products

**Status: complete for Theorems 1 and 2 of the [written proof](../proof.md), and so for the published question.** The Lean code was written by Claude. The formal statements were compared with the source paper by two other AI models, and not by a human.

## Statements

```lean
def Question : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W), (treewidth (G ⊠ H) : ℝ) ≤ c * treewidth (G □ H)

def Theorem1 : Prop :=
  ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    treewidth (G ⊠ H) ≤ 8 * treewidth (G □ H) + 8 ∧ treewidth (G ⊠ H) ≤ 16 * treewidth (G □ H)

def Theorem2 : Prop :=
  ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W), pathwidth (G ⊠ H) ≤ 4 * pathwidth (G □ H)

theorem question : Question
theorem theorem1 : Theorem1
theorem theorem2 : Theorem2
```

`Question` is the open question of Hickingbotham and Wood, [arXiv:2110.00721v1](https://arxiv.org/abs/2110.00721v1); the proof takes c = 16. The definitions are in [TWCS/Defs.lean](TWCS/Defs.lean) and the theorems in [TWCS/Main.lean](TWCS/Main.lean).

## Points to check

- **Graphs are finite and have at least one vertex.** The source does not say either. A graph without vertices has treewidth −1 under the source's definition, and then the inequality fails for every c > 1 (last example of `Main.lean`). So the answer is "yes" only for non-empty graphs, which is how we read the question. The comment above `question` in `Main.lean` leaves these words out.
- □ is Mathlib's Cartesian product. The strong product, tree-decompositions, treewidth and pathwidth are defined here, following the source.
- Treewidth and pathwidth are integers, defined as a least value. The proof shows that the least value is reached.

## Not covered by Lean

- Corollary 3 of the written proof, which rests on a theorem in the preprint [arXiv:2607.16778v1](https://arxiv.org/abs/2607.16778v1).
- The remarks at the end of the written proof, and anything about the best constants.
- Any journal version of the source, which was not compared.
- Whether the result is new. No earlier Lean version was found in a limited search. An Isabelle formalisation of tree-decompositions by Dittmann exists; nothing was copied from it.

**Differences from the written proof.** Lemmas 1 and 2 use weights of total mass m instead of probability laws. König's theorem is derived from Mathlib's version of Hall's theorem. The balanced bag in Theorem 1 is proved in full. Theorem 2 does not quote Kinnersley's theorem: the separations come directly from a path-decomposition. So Lean confirms the statements, not each written step.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 10 modules in Lean's kernel | passed |
| Axioms used by the theorems above | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statements compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say they match, for finite non-empty graphs |
