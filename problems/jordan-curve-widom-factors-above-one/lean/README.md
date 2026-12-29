# Partial Lean check: the answer to Problem 5.5

**Status: the answer "yes" to the published question is checked in full. The more general theorems and the explicit numbers of the [written proof](../proof.md) are not.** The Lean code was written by Claude. The formal statement was compared with the source by two AI models, one of them from another company, and not by a human.

## Statement proved

```lean
def Problem55 : Prop :=
  ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
    cap (range γ) ≠ 0 ∧ cap (range γ) ≠ ⊤ ∧
    1 < liminf (fun n => widom n (range γ)) atTop

theorem problem55 : Problem55
```

In words: some Jordan curve E, with capacity positive and finite, has liminf W_n(E) > 1. The definitions of the capacity `cap`, the least sup norm `chebNorm` of a monic polynomial of degree n, and the Widom factor `widom` are in [RUBIN55/Final.lean](RUBIN55/Final.lean). The theorem is at the end of [RUBIN55/Main.lean](RUBIN55/Main.lean).

**An out-of-date comment:** `Final.lean` still opens with "Statement only, not proved", written before the proof. It was kept so that the file is exactly the one that was reviewed. Comments that mention `PROBE.md` refer to working notes that are not published, and "Not Problem 5.5" marks a file that proves only one step.

## Limits

- **Not in Lean:** Theorem 1 of the written proof (every continuum), the explicit constant and the range of c in Theorem 2, and Theorem 3 with its corollary (hyperbolic Julia sets).
- **One curve, no numbers.** The theorem says that a curve exists. It does not name the curve or say how far above 1 the Widom factors stay.
- **The curve is not identified as a Julia set.** Lean builds it from a map ψ with ψ(w²) = ψ(w)² + c for one small c, as the image of the unit circle. That this is the Julia set of z² + c is not proved in Lean.
- **A different argument.** The Lean proof uses the same family of curves as the written proof, but replaces the Grunsky inequality and the λ-lemma by other steps, which are proved in Lean. It does not check the written proof.
- **Capacity.** Lean cuts off the logarithm in the energy at e^(−M) and takes the infimum over M. The two AI models argued on paper that this equals the usual capacity for compact sets; that is not proved in Lean.
- That the statement is the question asked in the source is a matter of reading the source.
- Lean says nothing about earlier work.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

Our own check called Lean directly on each file, in order, in a fresh folder; `lake build` itself has not been run for this package.

**Results, 29 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| Compiling all 23 files | passed |
| Replay of all 22 modules under `RUBIN55/` in Lean's kernel | passed |
| Axioms used by the main theorem | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the source | Claude Sonnet and Gemini Helium (Google): matches, with the limits above |
