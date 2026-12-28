# Lean check: is the image of a continuous bilinear map closed?

**Status: complete for the answer to Question 21, the explicit example, and Theorems A and B. Theorem C is not checked.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statements

```lean
/-- The Corollary: yes for finite fields, no for infinite fields. -/
def Corollary21 : Prop :=
  ∀ (k : Type u) [Field k], (Question21 k ↔ Finite k) ∧ (Question21Sep k ↔ Finite k)

/-- Section 1: the explicit map is a continuous bilinear map of linearly compact spaces, and for
infinite `k` the all-ones vector is in the closure of the image but not in the image. -/
def ExplicitCounterexample : Prop :=
  ∀ (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k] [Infinite k],
    IsLinearlyCompact k (Fin 2 → k) ∧ IsLinearlyCompact k (Option k → k) ∧
    JointlyCont (explicitMap k) ∧
    (fun _ => 1) ∈ closure (image (explicitMap k)) ∧ (fun _ => 1) ∉ image (explicitMap k)
```

All definitions and statements are in [BERG21/Defs.lean](BERG21/Defs.lean) and the final proofs in [BERG21/Main.lean](BERG21/Main.lean). `Question21 k` says that every jointly continuous bilinear map of linearly compact spaces over k has closed image; `Question21Sep` says the same for separately continuous maps. Lemma 1, Theorem A and all four parts of Theorem B are proved too. So is the description of linearly compact spaces as products of copies of k, which the written proof cites.

## Not covered by Lean

- **Theorem C and Section 5**: sets of products in pro-nilpotent algebras, the question that motivated Bergman.
- The remarks in Section 4.
- That the statement is the one asked for in the source paper. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 9 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
