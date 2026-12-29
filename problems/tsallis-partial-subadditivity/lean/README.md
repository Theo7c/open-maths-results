# Lean check: partial subadditivity of quantum Tsallis entropy

**Status: the whole claim is checked, for every real q > 1.** The Lean code was written by Claude. The formal statement was compared with inequality (8) of Besenyei and Petz by two AI models, one of them from another company, and not by a human.

## Statement proved

```lean
def PartialSubadditivity : Prop :=
  ∀ (n m : ℕ) (q : ℝ), 1 < q →
    ∀ ρ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ, ρ.PosSemidef → ρ.trace = 1 →
    ∀ T : Matrix (Fin n) (Fin n) ℂ, T.PosSemidef →
      0 ≤ ((T ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ *
        (logq q ρ - logq q (ptr2 ρ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
          - (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ logq q (ptr1 ρ))).trace

theorem main : PartialSubadditivity
```

In words: inequality (8) holds for every real q > 1, all finite dimensions, every density matrix ρ (singular ones included) and every T ≥ 0 on the first factor. `ptr2 ρ` is ρ1, `ptr1 ρ` is ρ2, and `logq q A` is (A^(q−1) − 1)/(q − 1). `0 ≤` for a complex number means real and nonnegative. The statement is in [TSALLIS/Defs.lean](TSALLIS/Defs.lean) and the theorem is at the end of [TSALLIS/Main.lean](TSALLIS/Main.lean). Nothing from the literature is assumed.

## Limits

- **The range q > 1 is our reading.** The journal prints no range of q beside (8); see the [main page](../README.md).
- **The journal article was not opened for this check.** The author of the Lean code and both checkers worked from our record of its wording, made earlier from the journal edition.
- **It proves the theorem partly by another route, and does not check the steps of the written proof.** The pinching lemma is proved by Cauchy-Schwarz, without inverses. For q > 2 the power estimates use other integrals and bounds than [proof2.md](../proof2.md). Comments that say "the paper" mean our written proof, not the journal article.
- **Not covered:** q ≤ 1, infinite dimensions, equality cases, and the related inequality (9) of the journal article.
- Lean says nothing about earlier work.

The comment above `block` in `Core.lean` is unfinished. It was left so that the file is exactly the one that was built.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 29 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each Lean file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all nine modules in Lean's kernel | passed (the root file `TSALLIS.lean` only imports them) |
| Axioms used by `main` | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with the question | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say it matches, with notes on wording only |
