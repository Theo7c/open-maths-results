# Ritz-value sine bound, the two largest changes: Lean proof

**Which spread.** Lean uses the spread of the whole matrix A, as the catalogue statement does. Knyazev and Argentati state the conjecture with the sharper spread of A compressed to X + Y. The two forms are equivalent when taken over all data, by a [written argument](../one-sign-change.md) that is not checked in Lean.

**Partial result.** Every `d` and every `k`, but only `m ≤ 2`. The registry asks for every `m ≤ k`. This is **not** a solution of the registry problem.

## Statement

```lean
theorem registry_le_two (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) (hm2 : m ≤ 2) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0
```

It is `OMA.S_g_knyazev_argentati_sine.Endpoint.Three.registry_le_two` in `RitzTopTwo.lean`. In words: the sum of the `m` largest changes in Ritz values is at most `s₁ sin θ₁ + … + s_m sin θ_m`, for `m` at most 2.

## Match with the registry

- `OMAStatements/S_g_knyazev_argentati_sine.lean` is the registry's statement file, byte for byte (SHA-256 `b56a35ced292...`), read from [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/g-knyazev-argentati-sine.lean) main at `3013c014e8c3`, 26 December 2026. Statement contributed by @nlhoahiep, Apache-2.0.
- `eigs`, `sines`, `topSum` and `spread` are imported from it, not copied.
- `Verify.lean` restates the theorem in the registry's text with the one extra hypothesis `m ≤ 2`. It also proves that the registry statement is equivalent to all its truncations `RegistryUpTo n` (the same statement with `m ≤ n`), and that `RegistryUpTo 2` holds.
- The registry's own theorem is a `sorry` placeholder. The proof does not use it.

## What is covered and what is not

- Covered: `m = 0, 1, 2`, every `k` with `m ≤ k`, every `d`.
- **Not covered:** `m = 3` for `k ≥ 4`, and every `m ≥ 4`. For `k = 3`, `m = 3` is not part of this theorem either; see the `k = 3` package below.
- A [paper proof](../three-changes.md) for three changes, every `k`, is separate. It is **paper only** and is not part of this package.
- This is not new as mathematics here: the [paper note](../one-sign-change.md) on selections with at most one sign change already covers `m = 1` and `m = 2`. This package is a Lean check of that range.

## The two earlier Ritz packages

- [`k = 3` package](../lean/README.md): every `m ≤ 3`, subspace dimension fixed at 3.
- [One-sign-change package](../lean-one-sign-change/README.md): every `k`, but the full sum only (`m = k`) and only under a condition on the signs.
- This package: every `k`, `m ≤ 2`, no condition on the signs. It reuses modules from the earlier developments. It does not contain the `m = 3` result of the first, nor replace the second for `m > 2`.

## AI assistance and review

- Lean proof of the new modules: Claude Opus 5.6. The reused earlier modules: Claude Opus 5.6 and Claude Sonnet 5.6, with a Lean statement study by GPT 6.2 Sol.
- Packaging (joining the modules into one file, `Verify.lean`, this text): Claude Sonnet 5.6.
- Paper proof behind the Lean proof: Claude. It is an elementary argument, not the one in the one-sign-change note. Gemini 4 Neon reviewed it independently, both for two changes of one sign and for two of opposite sign, and found no gap. Those working notes are not published. The published note proves the same range in a different way and has its own [provenance](../ONE-SIGN-CHANGE-PROVENANCE.md).
- The Lean statement has had no independent review beyond the comparison with the registry statement described above.
- Lean's kernel checks the proofs. **No human has checked them. No novelty claim.**

## Prior work

The conjecture is due to Knyazev and Argentati [2]. The case `m = 1` is contained in their weak majorisation with the scalar spread `a_1 - a_d` ([1], Theorem 4.2; also [2], Theorem 2.1). Massey, Stojanoff and Zárate proved the bound for all `m` with the angles in place of their sines ([3], Theorem 3.4). When one of the two subspaces is A-invariant, Knyazev and Argentati conjectured a stronger bound with squared sines ((2.4) of [2]) and proved it when that subspace belongs to the largest eigenvalues ([2], Theorem 2.2). A preprint of Fang states it for every case where one subspace is invariant, which implies the sine bound there ([4], Theorem 1); its proof was not checked. For arbitrary subspaces, the selections whose changes all have one sign also follow from Lemma 2 of [4] and the trace inequality, although [4] does not state this.

1. A. V. Knyazev and M. E. Argentati, Majorization for changes in angles between subspaces, Ritz values, and graph Laplacian spectra, SIAM J. Matrix Anal. Appl. 29(1), 15-32, 2006/07, doi:10.1137/060649070. arXiv:math/0508591. Theorem number from arXiv version 3.
2. A. V. Knyazev and M. E. Argentati, Rayleigh-Ritz majorization error bounds with applications to FEM, SIAM J. Matrix Anal. Appl. 31(3), 1521-1537, 2010, doi:10.1137/08072574X. arXiv:math/0701784. Statement numbers from arXiv version 6.
3. P. Massey, D. Stojanoff and S. Zárate, Absolute variation of Ritz values, principal angles and spectral spread, SIAM J. Matrix Anal. Appl. 42(4), 1506-1527, 2021, doi:10.1137/20M1386906. arXiv:2012.09018. Theorem number from arXiv version 2.
4. Y. Fang, Sharp spectral-spread bounds for changes in Ritz values, preprint, 27 November 2026, doi:10.5281/zenodo.24591352. Also hexagon:2612.00737v1.

## Check it

From this folder, with elan installed and enough disk for Mathlib:

    lake exe cache get
    lake build
    lake env lean Verify.lean

Lean v4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, pinned in `lean-toolchain` and `lake-manifest.json`. `RitzTopTwo.lean` was joined by a script from separately compiled module files, with comments removed.

**Result, 26 December 2026:** `lake build` completed 8,708 jobs, reusing pinned Mathlib artifacts and freshly building the local files; `Verify.lean` then passed. Both ran under a 9 GB memory limit. The theorem and the three statements in `Verify.lean` depend only on `propext`, `Classical.choice` and `Quot.sound`, not `sorryAx`. The one `sorry` warning comes from the registry's own statement file, for its open theorem; the proof does not use it. See the [build log](build.log).

| File | SHA-256 |
|---|---|
| `OMAStatements/S_g_knyazev_argentati_sine.lean` | `b56a35ced29217c6057cf8cdb9ba10f6ce72060d45a0108645e12975ab550367` |
| `RitzTopTwo.lean` | `d05e31c0c20f21f99888825e79f6c3aa5eb2f24208f82cad353e7298ed2082aa` |
| `Verify.lean` | `f3fafdb413bb1ce1c1ecf4d5c2c3676ca88ad998b7cba0337708a413667e7bc6` |
| `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` |
| `lakefile.toml` | `f7abda7ed115ac4e33f07f6dc4d859f2bfe4e3ed6a96690318f8369e2d79ae53` |
| `lake-manifest.json` | `aeaee8e06eea9c314829633e8bf1ee8c87ad2162a6f2a1fb7e080bb60815e6d9` |

AI-assisted code here is under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md).
