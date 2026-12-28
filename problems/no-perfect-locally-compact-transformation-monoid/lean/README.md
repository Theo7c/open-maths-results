# Lean check: no perfect locally compact T1 semigroup topology on the full transformation monoid

**Status: complete for the Theorem and the finite-rank Corollary.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statements

```lean
def NotPerfect : Prop := ∀ (Ω : Type*) [Infinite Ω] (T : TopologicalSpace (Ω → Ω)), @T1Space _ T →
  Semitopological Ω T → LocCompact T → ¬ Perfect' T

def FiniteRank : Prop := ∀ (Ω : Type*) [Infinite Ω] (T : TopologicalSpace (Ω → Ω)), @T1Space _ T →
  Semitopological Ω T → LocCompact T → ∀ g : Ω → Ω, (Set.range g).Finite → IsOpen[T] {g}
```

The definitions are in [LCPERF/Defs.lean](LCPERF/Defs.lean) and the theorems `mainTheorem`, `notPerfect` and `finiteRank` in [LCPERF/Main.lean](LCPERF/Main.lean). `mainTheorem` is the sharper first sentence of the Theorem: a constant map with an open neighbourhood inside a compact set is isolated. `Semitopological` says that composing with a fixed map, on either side, is continuous. `Perfect'` says that there are no isolated points.

The argument is shorter than the [written proof](../proof.md): it does not split Ω by size and uses no cofinality. The Corollary is proved in full, where the written proof cites a result of the source.

## Not covered by Lean

- The Hausdorff case and the topological semigroup case are not stated separately. They follow because each is a stronger hypothesis.
- The written proof's cofinality argument and its Lemma 2 in general.
- The remarks on why the hypotheses are needed.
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
| Replay of both modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
