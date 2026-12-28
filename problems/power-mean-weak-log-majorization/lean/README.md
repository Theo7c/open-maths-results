# Lean check: power means of negative order under weak log-majorization

**Status: complete for the theorem, by a different argument from the written proof.** Lean verifies the statement. It does not check the steps of [proof.md](../proof.md). The Lean code was written by Claude. The formal statement was compared with the published question by two other AI models, and not by a human.

## Statement

```lean
def Statement : Prop :=
  ∀ (m n : ℕ) (w : Fin n → ℝ) (A : Fin n → Mat m),
    (∀ j, 0 < w j) → ∑ j, w j = 1 → (∀ j, (A j).PosDef) →
    (∀ s : ℝ, 0 < s → s ≤ 1 → ∃! X, IsMean s w A X) ∧
    (∀ t p q : ℝ, -1 ≤ t → t < 0 → 0 < p → p ≤ q →
      (powerMean t w fun j => A j ^ p).PosDef ∧
      WeakLogMaj ((powerMean t w fun j => A j ^ q) ^ (1 / q))
        ((powerMean t w fun j => A j ^ p) ^ (1 / p)))

theorem main : Statement
```

The definitions are in [LPMEAN/Defs.lean](LPMEAN/Defs.lean) and the theorem in [LPMEAN/Main.lean](LPMEAN/Main.lean). `Mat m` is the complex m × m matrices. `IsMean s w A X` says that X is positive definite and X = Σ w_j (X #_s A_j). `powerMean t` is the Lim–Pálfia mean: that solution for t in (0, 1], and P_{−t}(w; A⁻¹)⁻¹ for t in [−1, 0). `WeakLogMaj X Y` says that, for k = 1, ..., m, the product of the k largest eigenvalues of X is at most that of Y.

The first part of the statement, that the mean exists and is unique, is a known theorem of Lim and Pálfia; it is proved here so that nothing is assumed. The second part is the inequality of Remark 3.11 of Jeong and Kim, [arXiv:2307.15315v1](https://arxiv.org/abs/2307.15315v1).

## How the Lean argument goes

A sketch for orientation only; the Lean files are the proof. Write s = −t and B = (A^p)⁻¹.

1. A subsolution of the mean equation lies below every supersolution. This gives uniqueness, and a compactness argument gives existence.
2. The Araki–Lieb–Thirring inequality is proved as a log-majorization, by truncating eigenvalues and comparing determinants.
3. For 1 ≤ r ≤ 2, the mean of the B_j^r is compared with the mean of the B_j, using steps 1 and 2 and a determinant bound.
4. Repeating step 3 covers every r ≥ 1; r = q/p gives the theorem.

It uses no derivatives, and not the Hiai–Petz inequality, Danskin's theorem or the Russo–Dye theorem, on which the written proof relies.

## Not covered by Lean

- **The written proof itself.** Its Steps 0 to 4 have been read by AI models only.
- The limit p → 0, and so the convergence to the log-Euclidean mean.
- Orders t > 0, and infinite dimensions.
- Anything about earlier work or novelty.

One comment is too broad: above `check_const` in Main.lean it says "for every order", but the lemma is for orders 0 < s ≤ 1. The file is left as it was checked.

## Third-party code

Two lemmas, `eig_unique` in [LPMEAN/Eig.lean](LPMEAN/Eig.lean) and `smul_rpow` in [LPMEAN/Pow.lean](LPMEAN/Pow.lean), follow lemmas by Marco Tomamichel in [Negative-Power-Means](https://github.com/marcotom/Negative-Power-Means), used under the MIT licence. The [licence notice](THIRD-PARTY-NOTICES.md) must stay with every copy. The rest is under Apache 2.0.

## Check it

With elan installed and about 8 GB of disk for Mathlib:

    lake exe cache get
    lake build

**Results, 28 December 2026** (Lean 4.34.1, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`). The log, with the checksum of each file, is [check.log](check.log).

| Check | Result |
|---|---|
| `lake build` in a fresh folder | passed |
| Replay of all 7 modules in Lean's kernel | passed |
| Axioms used by `main` | only `propext`, `Classical.choice` and `Quot.sound` |
| `sorry`, `native_decide` or added axioms | none |
| Statement compared with arXiv:2307.15315v1 | Claude Sonnet (Anthropic, same family as the author) and Gemini Helium (Google): both say it matches. The journal version was not compared |
