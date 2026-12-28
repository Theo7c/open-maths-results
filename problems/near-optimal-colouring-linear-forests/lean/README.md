# Partial Lean check: near optimal colouring and linear forests

**Status: partial. Only the counterexamples (one half of the classification) are checked.** The Lean code was written by Claude. The formal statements were compared with the paper by another AI model, and not by a human.

## Statements proved

```lean
def Theorem1 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    IndFree (pathGraph 9) G ∧ IndFree diamond G ∧
      G.cliqueNum = q ∧ G.chromaticNumber = ((q + 1 : ℕ) : ℕ∞)

def Corollary2Forest : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (W : Type) (H : SimpleGraph W) (k : ℕ) (m : Fin k → ℕ),
    Nonempty (H ≃g pathUnion m) → (∃ i, 9 ≤ m i) →
      ¬ NearOptimalColourable fun _ G => IndFree H G ∧ IndFree (cliqueMinusEdge n) G
```

These are Theorem 1 and the linear-forest part of Corollary 2 of [counterexamples-p9.md](../counterexamples-p9.md). The rest of Corollary 2 is proved too. The definitions and statements are in [PTDMAX/Defs.lean](PTDMAX/Defs.lean) and the proofs in [PTDMAX/Main.lean](PTDMAX/Main.lean).

## Not covered by Lean

- **The positive half**: Theorem 6 of [linear-forests.md](../linear-forests.md), and so the "if" direction of the classification (Corollary 7). This is the longer half.
- The two other negative cases of Corollary 7: H with a cycle, and H with a claw.
- The remarks in the written proofs.
- That the statements match the published question. That is a matter of reading the source.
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
| Statement compared with the paper | Gemini Helium (Google): matches, for this half only |
