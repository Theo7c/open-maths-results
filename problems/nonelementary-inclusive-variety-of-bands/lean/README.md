# Lean check: a nonelementary inclusive variety of bands

**Status: complete for the theorem.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statement

```lean
def MainStatement : Prop :=
  ∃ (u : Word) (V : Set Word), V.Countable ∧ V.Infinite ∧
    ¬ IsElementary.{w} (bandIncl u V) ∧
    ∃ (T : Type) (_ : Semigroup T), Countable T ∧ IsBand T ∧ ¬ InVariety (bandIncl u V) T ∧
      ∀ S : Subsemigroup T, Finite S → InVariety (bandIncl u V) S

theorem main : MainStatement.{w}
```

The definitions are in [BAND67/Defs.lean](BAND67/Defs.lean) and the theorems in [BAND67/Main.lean](BAND67/Main.lean). `Word` is a nonempty word over the alphabet ℕ. `bandIncl u V` is the pair of inclusions x ∈̂ {x²} and u ∈̂ V. `InVariety` says that a semigroup satisfies them. `IsElementary` says that some set of first-order sentences has exactly the members of the class as its nonempty models.

`not_axiomatizable_among_magmas` is the same result among all sets with a multiplication, not only semigroups.

The band T, the word u and the set V are those of the written proof. The last step uses an ultraproduct in place of the compactness theorem.

## Not covered by Lean

- The remarks in Section 5 of the written proof.
- That the statement is the one asked for in Problem 6.7. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 8 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches |
