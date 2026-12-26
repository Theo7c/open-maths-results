# Lean verification: explicit rates for random projection products

**An addition to the registry problem, not a proof submitted to it.** The registry problem `mo-485413-large-power` asks only that the limit is 0. An independent proof of that by another author, @pankajarm, was merged into the registry on 26 December 2026 ([PR 375137](https://github.com/lefttosolve2/open-math-agents/pull/375137)). We claim no registry credit. This package gives a rate, using the registry's own definition of `failProb`.

## Statement

```lean
theorem B301Rate.failProb_limsup_rate_half (d : ℕ) (hd : 1 ≤ d) :
    limsup (fun s : ℕ => failProb d s) atTop ≤
      ENNReal.ofReal (4700000 * (1 + Real.log d) * (d : ℝ) ^ (-(1/2) : ℝ))
```

The package also proves `B301Rate.failProb_limsup_rate_third`: 4200 (1 + log d)^(2/3) d^(-1/3). These are bounds C3 and C2 of the [rate note](../rate.md).

## Limits

- The constants are far from sharp. A probability is at most 1 anyway, so the 1/2 bound says something only from about d = 10^16.5.
- The exact order 1/d in the [sharp rate note](../sharp-rate.md) is not proved in this package; it has [its own](../lean-sharp-rate/README.md).

## AI assistance

Lean proofs: Claude Opus 5.6 and Claude Sonnet 5.6; one base module (`ProbMoments`) by GPT 6.2 Sol. Paper argument: Claude, reviewed by Gemini 4 Neon; see its [provenance](../RATE-PROVENANCE.md). Edi, an OpenAI assistant, separately compared the statement file with the registry byte for byte and the claims here with the Lean statements. That is a check of statement and scope, not a review of the proof. Lean's kernel checks the proofs. No human mathematician has checked this. **No novelty or priority is claimed.**

## Match with the registry

- `OMAStatements/S_mo_485413_large_power.lean` is the [registry's statement file](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-485413-large-power.lean), byte for byte, as of commit `3013c014e8c3` (26 December 2026). Statement contributed by @cenyejinxi, Apache-2.0.
- The definitions are imported from that file, not copied. The registry's own theorem there is a `sorry` placeholder. The proof does not use it; the axiom lists show this.

## Check it

From this folder, with elan installed and enough disk for Mathlib:

    lake exe cache get
    lake build
    lake env lean Verify.lean

**Result, 26 December 2026:** Lean v4.33.1 with the Mathlib revision pinned in the lockfile. `lake build` completed 8,709 jobs, reusing pinned Mathlib artifacts and freshly building the local files; `Verify.lean` then passed. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, not `sorryAx`. See the [build log](build.log). Peak memory was about 7.9 GB.

| File | SHA-256 |
|---|---|
| `B301RateHalf.lean` | `cacef5420feb6b1884f4466ecb880f0b86e4eb569f853a089e1f92d4846e2dc3` |
| `B301RateSolution.lean` | `a2a2a95a224bace573070d1ff5f484ae8cc40ab9bbf33015d19fe512f816e40a` |
| `OMAStatements/S_mo_485413_large_power.lean` | `c046e4022f628bf4a85ebb30d939f3cb7a6767ad36bde40e869df5844f8890e5` |
| `Verify.lean` | `b783f9ec9ae07081fb2d0be5bc97fb65423ae86b7bc7ab7c36f2d66f0ac1fb4c` |
| `lake-manifest.json` | `52ca66df4f1077578ffbd93e4d686b8434886916cafcdc6d664a0fff4c922630` |
| `lakefile.toml` | `79b39d28400315bfa2b610f7ab2cfdb7251b1de0b34080074473fd74c0cf4f9e` |
| `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` |

AI-assisted code here is under Apache-2.0; see [licence](../../../LICENSE.md) and [notice](../../../NOTICE.md).
