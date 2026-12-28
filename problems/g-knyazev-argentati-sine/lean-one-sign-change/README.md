# Lean verification: Ritz-value sine bound, full sum, at most one sign change

**Which spread.** Lean uses the spread of the whole matrix A, as the catalogue statement does. Knyazev and Argentati state the conjecture with the sharper spread of A compressed to X + Y. The two forms are equivalent when taken over all data, by a [written argument](../one-sign-change.md) that is not checked in Lean.

**Partial result.** For every ambient dimension `d` and every subspace dimension `k`, but only:

1. the full sum, `m = k` (the registry asks for every `m <= k`), and
2. changes in the Ritz values that, in index order, change sign at most once. The registry has no such condition.

## Statement

```lean
theorem full_sum_one_sign_change (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ) (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian)
    (hY : (Yᴴ * A * Y).IsHermitian) (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian)
    (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1) (q : ℕ) (hq : q ≤ k) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hfirst : ∀ i : Fin k, (i : ℕ) < q →
      0 ≤ s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0))
    (hrest : ∀ i : Fin k, q ≤ (i : ℕ) →
      s * ((eigs _ hX).getD i 0 - (eigs _ hY).getD i 0) ≤ 0) :
    topSum ((List.finRange k).map fun i =>
        |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) k ≤
      ∑ j ∈ Finset.range k, spread A hA (j + 1) * (sines X Y hM).getD j 0
```

## What this is not

- Not a proof of the registry problem and not a reduction of it. The namespace `OMA.R_g_knyazev_argentati_sine_R1` is left over from a dropped draft and is kept so that the file is exactly the one that was checked. No such registry reduction exists.
- The [paper note](../one-sign-change.md) also covers selected partial sums. **This Lean proof does not.**

## AI assistance

Paper proof: Claude; see its [provenance](../ONE-SIGN-CHANGE-PROVENANCE.md). Lean statement study: GPT 6.2 Sol. Lean proofs: Claude Opus 5.6 and Claude Sonnet 5.6. Edi, an OpenAI assistant, separately compared the statement file with the registry byte for byte and the claims here with the Lean statements. That is a check of statement and scope, not a review of the proof. Lean's kernel checks the proofs. No human mathematician has checked this. **No novelty or priority is claimed.**

## Match with the registry

- `OMAStatements/S_g_knyazev_argentati_sine.lean` is the [registry's statement file](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/g-knyazev-argentati-sine.lean), byte for byte, as of commit `3013c014e8c3` (26 December 2026). Statement contributed by @nlhoahiep, Apache-2.0.
- The definitions are imported from that file, not copied. The registry's own theorem there is a `sorry` placeholder. The proof does not use it; the axiom lists show this.

## Check it

From this folder, with elan installed and enough disk for Mathlib:

    lake exe cache get
    lake build
    lake env lean Verify.lean

**Result, 26 December 2026:** Lean v4.33.1 with the Mathlib revision pinned in the lockfile. `lake build` completed 8,708 jobs, reusing pinned Mathlib artifacts and freshly building the local files; `Verify.lean` then passed. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, not `sorryAx`. See the [build log](build.log). Peak memory was about 7.4 GB.

| File | SHA-256 |
|---|---|
| `OMAStatements/S_g_knyazev_argentati_sine.lean` | `b56a35ced29217c6057cf8cdb9ba10f6ce72060d45a0108645e12975ab550367` |
| `RitzOneSignChange.lean` | `2c8dd139a3255989b3553ffefe4af7267e17ab14c4945aeb32dabf9326b52be1` |
| `Verify.lean` | `59f029f0f4f04bb0ee4e6de6134a618ca334e24a5da4c3277287d0199a0adb91` |
| `lake-manifest.json` | `aa1632dc11af4e67f7aeee914bb859d3fb94156d19dcec6f28e7189ead96cf84` |
| `lakefile.toml` | `90b122ad62e52fcd80ae9e60b86495ec9b8608168dd24362770fc54133e38a77` |
| `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` |

AI-assisted code here is under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md).
