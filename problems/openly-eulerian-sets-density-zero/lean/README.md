# Lean check: closed, openly Eulerian sets of density zero

**Status: Theorems 1 and 2 are checked, over number fields and function fields.** The Lean code was written by Claude. The formal statements were compared with the paper by other AI models (function fields: GPT 6.2 Sol, 31 December 2026, arXiv v6). No human has checked them. Details are in [REPORT.md](REPORT.md).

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
- `main_b_ff`: Theorem 1(b) for the S-integers of every global function field, S any finite nonempty set of places. The definitions are in [DENSQ2/FDefs.lean](DENSQ2/FDefs.lean).
- `places_complete`: the places used there are all the valuation rings of the field except the field itself.
- `answer_line`: an example over k[X] where every hypothesis is met.

## Not covered by Lean

- The remarks and the comparisons with the source and with Araújo's example.
- That the statements answer (Q2) of the source paper. That is a matter of reading the source.
- Anything about earlier work.

## Check it

With Lean 4.34.1 and a built Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`:

    MATHLIB_PACKAGES=<packages folder> RECHECK=1 ./build.sh

**Results, 31 December 2026.** The log, with the checksum of each file, is [replay-log.txt](replay-log.txt).

| Check | Result |
|---|---|
| Clean build of all 19 modules | passed |
| Replay of all 19 modules in Lean's kernel | passed |
| Axioms used by the main theorems | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the paper | integers and number fields: Gemini Helium (Google), matches. Function fields: GPT 6.2 Sol (OpenAI), pass with text fixes |
