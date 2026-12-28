# Lean check: isomorphic graded algebras have isomorphic Gabriel quivers of truncations

**Status: complete for the Theorem.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement

```lean
def MainTheorem : Prop :=
  ∀ (k : Type v) [Field k] [IsAlgClosed k]
    (A B : Type u) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (𝒜 : ℕ → Submodule k A) (ℬ : ℕ → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ],
    LocallyFinite 𝒜 → Standard 𝒜 → LocallyFinite ℬ → Standard ℬ →
    Nonempty (A ≃ₐ[k] B) →
    QuiversIsomorphic (GabrielQuiver k (Trunc 𝒜)) (GabrielQuiver k (Trunc ℬ))
```

The definitions are in [GQ65/Defs.lean](GQ65/Defs.lean) and the theorem `main` in [GQ65/Main.lean](GQ65/Main.lean). `Trunc 𝒜` is A/A₊². The vertices of `GabrielQuiver k R` are the simple left R-modules up to isomorphism, and the number of arrows from S to T is the dimension of Ext¹(S, T), with Mathlib's own `Ext`.

`main_field` proves the same over any field, with this definition of the quiver. The written proof does not claim that, and we did not check whether it was known.

Two lemmas are argued differently from the [written proof](../proof.md): Lean degenerates derivations directly and does not use a limit argument.

## Not covered by Lean

- The Corollary and the remarks, including the ones on Questions 6.2 and 6.6 and on weaker hypotheses.
- Lemmas 1 and 2 in general.
- That the statement is the one asked for in the source paper, which does not define Gabriel quivers. Lean uses the standard definition.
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
