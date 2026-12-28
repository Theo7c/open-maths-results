# Ritz-value sine bound, up to three changes in every dimension: Lean proof

**Which spread.** Lean uses the spread of the whole matrix A, as the catalogue statement does. Knyazev and Argentati state the conjecture with the sharper spread of A compressed to X + Y. The two forms are equivalent when taken over all data, by a [written argument](../one-sign-change.md) that is not checked in Lean.

**Partial result.** Every `d` and every `k`, but only `m ≤ 3` (with `m ≤ k`). The registry asks for every `m ≤ k`. This is **not** a solution of the registry problem.

**The bound is not new here.** The [paper note](../three-changes.md) already covers `m ≤ 3` for every `k`. This package is a Lean proof of the same bound.

## Statement

```lean
theorem registry_le_three (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Xᴴ * X = 1) (hYY : Yᴴ * Y = 1)
    (m : ℕ) (hm : m ≤ k) (hm3 : m ≤ 3) :
    topSum ((List.finRange k).map fun i =>
      |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
      ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0
```

It is `OMA.S_g_knyazev_argentati_sine.Endpoint.Three.registry_le_three` in [`src/RitzThree/RegistryThree.lean`](src/RitzThree/RegistryThree.lean). In words: for two subspaces of the same dimension `k`, the sum of the `m` largest changes in Ritz values is at most `s₁ sin θ₁ + … + s_m sin θ_m`, for `m` at most 3.

## Match with the registry

- `eigs`, `sines`, `topSum` and `spread` are **copied** into `src/RitzK3/Statement.lean`, not imported. A script compared them, as text, with the [registry's statement file](../lean-top-two/OMAStatements/S_g_knyazev_argentati_sine.lean) (`main` at `3013c014e8c3`, 26 December 2026; statement contributed by @nlhoahiep, Apache-2.0): they are identical. So is the conclusion of the theorem.
- The only added hypothesis is `m ≤ 3`.
- `RegistryStatement` in that file is the registry's full statement, written down for comparison only. It is not proved.

## What is covered and what is not

- Covered: `m ≤ 3`, `m ≤ k`, every `k` and every `d`. The case that the earlier packages did not contain is `m = 3` for `k ≥ 5`.
- **Not covered:** every `m ≥ 4` (so also `m = 4`, `k = 4`).

Earlier packages: [`k = 3`](../lean/README.md); [every `k`, at most one sign change, `m = k`](../lean-one-sign-change/README.md); [every `k`, `m ≤ 2`](../lean-top-two/README.md); [`m ≤ 3`, `k ≤ 4`](../lean-three-changes-k4/README.md). The first 51 of the 56 files here are the same files as in the `k ≤ 4` package. They are repeated so that this folder can be checked on its own.

## AI assistance and review

- Lean proof of the five new modules: Claude Opus 5.6. The reused earlier modules: Claude Opus 5.6 and Claude Sonnet 5.6, with a Lean statement study by GPT 6.2 Sol.
- This checks the theorem stated above, not every sentence of the paper note.
- Independent pre-publication review (Gemini 4 Neon): compared the theorem with `RegistryStatement` and found `m ≤ 3` to be the only added hypothesis; checked the hashes of the five new files, looked for forbidden constructs in them and for redefined registry terms in all 56 files, and read the five new files in outline. It found no problem. It did not run Lean, check the build logs or this page, or check the proofs in the other 51 files; those rest on Lean's kernel and the logged build.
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
    bash check.sh

**Result, 26 December 2026:** Lean v4.33.1 with the pinned Mathlib. All 56 files compiled from source into an empty folder, one at a time, in 617 seconds, under a 9 GB memory limit with no swap. All 52 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`; no file uses `sorry`. See the [build log](build.log) and the [log of each file](logs/LOGS-SHA256.txt), all unedited. `check.sh` runs the same compile command as that build, but the script itself was written afterwards for this package and has not been run.

The source files are exactly the ones that were compiled, so some comments refer to working steps that are not published. File hashes, in compile order: [COMPILE-ORDER.sha256](COMPILE-ORDER.sha256).

AI-assisted code here is under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md).
