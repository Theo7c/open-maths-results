# Partial Lean check: closed, openly Eulerian sets of density zero

**Status: partial. The integers and all number fields are checked. Global function fields are not.** The Lean code was written by Claude. The formal statement was compared with the paper by another AI model, and not by a human.

## Statements proved

```lean
/-- Theorem 1(b) for `D = Z`. The same `X` works for every bounded `B`. -/
def Theorem1bZ (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ X : Set (Fin n → ℤ),
    IsClosedIn Zp X ∧ OpenlyEulerian Zp X ∧ ENNReal.ofReal (1 - ε) ≤ haar Zp (hat Zp X) ∧
    ∀ B : Set (Fin n → ℝ), Bornology.IsBounded B →
      (∃ C : ℝ, ∀ r : ℚ, 1 ≤ |r| → (inBox X B r).Finite ∧
        ((inBox X B r).ncard : ℝ) ≤ C * (1 + Real.log |(r : ℝ)|)) ∧
      (B1 B → HasDensity X B 0)
```

This is in [DENSQ2/Defs.lean](DENSQ2/Defs.lean). The version for the S-integers of every number field is in [DENSQ2/SDefs.lean](DENSQ2/SDefs.lean), and the final theorems are in [DENSQ2/Main.lean](DENSQ2/Main.lean) and [DENSQ2/SMain.lean](DENSQ2/SMain.lean). `hat G X` is the closure of X in the profinite completion, `haar` is Haar measure of total mass 1, and `B1` is the source's condition on the shape B.

- `main_Z`: Theorem 1(a) and (b) over the integers in every dimension, and Theorem 2.
- `main_a`: Theorem 1(a) for every countable Dedekind domain with finite quotients and infinitely many primes.
- `main_b`: Theorem 1(b) for the S-integers of every number field.

## Not covered by Lean

- **Theorem 1(b) for global function fields.** So "every global Dedekind domain" is checked for number fields only.
- The remarks and the comparisons with the source and with Araújo's example.
- That the statements answer (Q2) of the source paper. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` | passed |
| Replay of all 13 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | Gemini Helium (Google): matches, for the parts covered |
