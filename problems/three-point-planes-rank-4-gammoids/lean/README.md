# Lean check: three-point planes in rank-4 gammoids

**Status: complete for the theorem of the [written proof](../proof.md), which is Conjecture 3.2 of the source, for finite graphs.** The Lean code was written by Claude. The formal statement was compared with the source paper by two other AI runs, and not by a human.

## Statement

```lean
def HasThreePointPlane (M : Matroid V) : Prop := ∃ P, IsFlatOfRank M 3 P ∧ numPoints M P = 3

def IsLongLine (M : Matroid V) (L : Set V) : Prop := IsFlatOfRank M 2 L ∧ 3 ≤ numPoints M L

def IsUnionOfTwoSkewLongLines (M : Matroid V) : Prop :=
  ∃ L₁ L₂, IsLongLine M L₁ ∧ IsLongLine M L₂ ∧ M.eRk (L₁ ∪ L₂) = 4 ∧ M.E = L₁ ∪ L₂

def Statement : Prop :=
  ∀ (V : Type w) [Finite V] (M : Matroid V), IsGammoid M → M.eRank = 4 →
    HasThreePointPlane M ∨ IsUnionOfTwoSkewLongLines M

theorem gam_full : Statement
```

The conjecture is from Geelen, Gerards and Whittle, [arXiv:2611.20960v2](https://arxiv.org/abs/2611.20960v2), Section 3. All the definitions, including `IsGammoid`, `IsFlatOfRank` and `numPoints`, are in [GAM/Defs.lean](GAM/Defs.lean), and the theorem is in [GAM/Main.lean](GAM/Main.lean).

## Points to check

- The graph is finite. The source says later (Section 7) that its matroids are finite.
- "Disjoint" paths share no vertex. "Three-point plane" means a plane with exactly three points.
- Parallel elements count as one point, and loops do not count.
- "Either ... or" is proved as an inclusive "or".
- `IsGammoid` and `numPoints` are meant for finite vertex sets only, which `Statement` assumes.

## Not covered by Lean

- The written arguments for Lemma 1, Lemma 2 and Step 4.2(ii), and the written uses of the Sylvester-Gallai theorem. Lean proves the theorem by another route there.
- The remarks after the written proof: that the two outcomes exclude each other, and the more general result.
- Whether the result is new.

**Differences from the written proof.** Lean works with vectors that represent the gammoid, built with generic real weights and Hall's theorem, instead of paths and Menger's theorem. It proves the inequality of Lemma 1 by linear algebra. One counting lemma, from that inequality and the de Bruijn-Erdős theorem, replaces Lemma 2 and Sylvester-Gallai. So Lean confirms the statement, not each written step. Hall's theorem and the de Bruijn-Erdős theorem are taken from Mathlib, where they are proved.

**Credit.** The inequality of Lemma 1 is Proposition 1.3 of Zhen Chen and Zhuo Li, *Excluding a line from gammoids*, [arXiv:2609.21315](https://arxiv.org/abs/2609.21315).

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 13 modules in Lean's kernel | passed |
| Axioms used by `gam_full` | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| The hypotheses can hold | one example is proved in Lean: the free matroid on four elements |
| Statement compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both read the arXiv text and say it matches, with notes on conventions and wording only |
