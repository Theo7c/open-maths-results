# Lean verification: the exact order 1/d for random projection products

**An addition to the registry problem, not a proof submitted to it.** The registry problem `mo-485413-large-power` asks only that the limit is 0. Independent proofs of that by other authors were merged into the registry on 26 December 2026: @pankajarm ([PR 375137](https://github.com/lefttosolve2/open-math-agents/pull/375137)) and @mjkang-estrella ([PR 373732](https://github.com/lefttosolve2/open-math-agents/pull/373732)). We claim no registry credit.

## Statement

```lean
theorem B301Sharp.sharp_limit :
    Tendsto (fun d : ℕ => (d : ℝ) * (limsup (fun s : ℕ => failProb d s) atTop).toReal) atTop
      (𝓝 (1 / 4 - 2 / 9 * √(Real.pi * Real.exp 1 / 2) * erfc (1 / √2)))

theorem B301Sharp.two_sided :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ d : ℕ, 3 ≤ d →
      c / d ≤ (limsup (fun s : ℕ => failProb d s) atTop).toReal ∧
        (limsup (fun s : ℕ => failProb d s) atTop).toReal ≤ C / d
```

There are no other hypotheses. `failProb` is the registry's own definition. `erfc x` is defined in `src/B301Sharp/OneDim.lean` as `2 / √π * ∫ t in Ioi x, exp (-t ^ 2)`. The constant is about 0.1043. These are the last formula of Theorem 1 and the Corollary of the [sharp rate note](../sharp-rate.md). `B301Sharp.theorem_one` gives the three limits of Theorem 1, with the constant written as an integral; `src/B301Sharp/ConstantIntegral.lean` proves the closed form.

## Limits

- `sharp_limit` gives no numerical bound at any particular `d`. `two_sided` gives no values for `c` and `C`. The decimal value 0.1043 was computed separately and is not proved in Lean.
- `s → ∞` is taken first, for fixed `d`.
- The Lean proof does not follow the note step by step. It checks the theorems, not every sentence of the note.

## AI assistance and review

Paper argument: Claude, reviewed by Gemini 4 Neon; see its [provenance](../SHARP-RATE-PROVENANCE.md). Lean proofs: Claude Opus 5.6 and Claude Sonnet 5.6; one base module (`ProbMoments`) by GPT 6.2 Sol. Some modules are shared with the [explicit rate package](../lean-rate/README.md). Lean's kernel checks the proofs. No human mathematician has checked this. **No novelty or priority is claimed.**

Independent check of the statement and definitions: Gemini 4 Neon compared all three theorems, and every definition they use, with the paper argument: all three match, with no hidden hypothesis. It also confirmed the hashes and logs of all 78 files and recomputed the constant numerically. It did not review the internal proofs of most intermediate files; those rest on Lean's kernel.

## Match with the registry

`src/OMAStatements/S_mo_485413_large_power.lean` is the [registry's statement file](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-485413-large-power.lean), byte for byte, as of commit `3013c014e8c3` (26 December 2026). Statement contributed by @cenyejinxi, Apache-2.0. The definitions are imported from it. Its own theorem is a `sorry` placeholder, which the proof does not use; the axiom lists show this.

## Check it

From this folder, with elan installed and enough disk for Mathlib:

    lake exe cache get
    bash check.sh

**Result, 26 December 2026:** Lean v4.33.1 with the pinned Mathlib. All 78 files compiled from source into an empty folder, in 484 seconds, at a peak of about 7 GB of memory. The three theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, not `sorryAx`. See the [build log](build.log). `check.sh` runs the same compile command as that build, but the script itself was written afterwards for this package.

The files are exactly the ones that were checked, so some comments name working notes that are not published. File hashes are in [COMPILE-ORDER.sha256](COMPILE-ORDER.sha256).

AI-assisted code here is under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md).
