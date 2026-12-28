# Lean check: property (B) implies Lipschitzian

**Status: complete for the Theorem, which is the 1998 conjecture for every n; property (B*) in the Corollary is not covered.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statements

```lean
def BImpliesB0 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), PropertyB A → B0 A

def MainTheorem : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), B0 A → Lipschitzian A

def Equivalences : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
  [Lipschitzian A, Nondegenerate A ∧ INS A, PropertyB A, B0 A].TFAE
```

The definitions are in [BLOCK/Defs.lean](BLOCK/Defs.lean) and the theorems `bImpliesB0`, `mainTheorem` and `equivalences` in [BLOCK/Main.lean](BLOCK/Main.lean). (B0) is the weaker hypothesis used in [the paper proof](../proof.md). `equivalences` includes the 1998 conjecture and Stone's conjecture that nondegenerate INS-matrices are Lipschitzian. It assumes no published theorem: the directions that the paper proof cites are proved here. `example35` settles Example 3.5 of the 1998 paper, and `not_lipschitzian_example` shows that the conditions can fail.

## Not covered by Lean

- **Property (B*)** of Murthy, Neogy and Thuijsman, so the Corollary in Section 4 of the paper proof is only partly checked.
- The remark that the property can be decided by checking signs in at most 2^n principal pivot transforms.
- Two passages of the written proof: the cube argument in Step 2 and the argument with segments that avoid codimension 2. Lean proves the same conclusions in another way.
- That the definitions are the ones in the published papers. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 13 modules under `BLOCK/` in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, with the limits above |
