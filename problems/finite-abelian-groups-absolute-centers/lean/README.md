# Lean check: every finite abelian group is completely L-realisable

**Status: complete for the published conjecture, by a different construction from the [written proof](../proof.md).** Lean confirms the theorem. It does not check the written proof. The Lean code was written by Claude. The formal statement was compared with the source paper by other AI models, and not by a human.

## Statement

```lean
def absoluteCenter (H : Type*) [Group H] : Subgroup H   -- the h with α h = h for every α : H ≃* H

def IsCompletelyLRealisable (G : Type) [Group G] : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H),
    Nonempty (G ≃* absoluteCenter H) ∧
    (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* absoluteCenter H₁)) ∧
    (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (absoluteCenter H₁ ≃* G₁))

def Statement : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G], IsCompletelyLRealisable G

theorem completely_realisable : Statement
```

This is the conjecture at the end of Section 1 of Fasola and Tarnauceanu, [arXiv:2310.12372v1](https://arxiv.org/abs/2310.12372v1): "All finite abelian groups are completely L-realisable." The definitions are in [ABSCEN/Defs.lean](ABSCEN/Defs.lean) and the theorem is in [ABSCEN/Main.lean](ABSCEN/Main.lean).

## Points to check

- H is finite, because the source says it "deals only with finite groups". This is the stronger reading.
- One H serves all three conditions, as in the source.
- The isomorphisms are abstract: nothing is said about compatibility with an embedding of G in H.
- L(H₁) uses all automorphisms of H₁, not only those that come from H.
- G and H live in Lean's lowest universe `Type`, which contains a copy of every finite group.

## The construction in Lean

Write G as a product of cyclic groups of prime power order. H is a semidirect product of finite fields E_i by an abelian group A = B × K that acts on them by multiplication with scalars. B carries a copy of G as the kernel of the action, and K links the fields in a cycle, with one twisted sign.

An automorphism of H acts on each E_i through a power of the Frobenius map. Going once round the cycle, the twisted sign forces these powers to be even, so the automorphism fixes the kernel, which gives L(H) ≅ G. In a subgroup that misses one of the fields the cycle is broken, a further automorphism appears, and the absolute center stays small enough to embed in G.

**Differences from the written proof.** H is a different group. In Lean, K is abelian and each block is a single field. No characters, induced representations or reduction to groups of prime power order are used. So the group K and Lemmas 1 to 3 of the written proof are not checked by Lean.

## Not covered by Lean

- The written proof, as explained above.
- The journal version of the source, which was not compared.
- Whether the result is new: see [prior art](../PRIOR-ART.md).

A Lean project by Google DeepMind ([formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder arxiv/2310.12372) had already stated the conjecture, as open, and proved the cyclic case. It was read; nothing was copied from it.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 15 modules in Lean's kernel | passed |
| Axioms used by the theorem | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the source | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google) each read the arXiv version and say the statements match, with notes only. The notes are included above |
