# Provenance

27 December 2026. **AI review only. No human mathematician has checked the proof, the statement or the definitions.** Novelty is not established.

## Sources

- Lean files: private research repository, commit `31f87e3`. All 89 are byte-identical to that commit; [SOURCES.md](SOURCES.md) gives each path and hash. They are exactly the files `UniformRate.lean` imports, directly or indirectly.
- `src/Verify.lean` was written for this package. It only restates the theorem and prints its axioms.
- 25 files are ports from the public package `lean-sharp-rate` (repository commit `3dbe196`, Lean v4.33.1), cut down and repaired for Lean v4.34.1. One of them is the registry's statement file.

## AI disclosure

| Step | By | Result | Limit |
|---|---|---|---|
| Paper proof of the bound | OpenAI GPT-6.3 Astra, building on two notes by Claude; [separate provenance](https://github.com/Theo7c/open-maths-results/blob/main/problems/mo-485413-large-power/UNIFORM-POWER-RATE-PROVENANCE.md) | published as a paper note | not followed everywhere, see below |
| Lean proofs, including the replacement for section 7 | Anthropic Claude Opus 5.6 and Claude Sonnet 5.6. One module of the public package that was ported (`ProbMoments`, not included here) was by GPT-6.2 Sol | complete | – |
| First full build from source | Claude Opus 5.6 | 89 files, 172 axiom reports, standard axioms only | same model family as the author |
| Second full build from source, commit `fc064d9` | Claude Sonnet 5.6, as lead | same | same machine and Mathlib files |
| Source audit of the final statement, definitions and dependency chain, commit `87b8d21` | OpenAI GPT-6.3 Astra (medium) | **matches** the theorem of the paper note | read the sources only; ran no build and did not re-prove every lemma |
| This package, its restated theorem, build and literature check | Claude Opus 5.6 | see [README](README.md) | – |

Research coordinated by Theo7c.

The audit confirmed that C is chosen before d, that one sample must work for all powers, that the measure is a true probability measure, and that no mathematical input is left as an assumption. Lean cannot check that the definitions mean what the note means. That rests on this audit and on the registry's own definitions.

## Where Lean and the paper note differ

- **Section 7 has a different proof.** The note uses resolvents and spectral projections. Lean uses an energy identity to bound the entries of I − Aⁿ, splits A^s into blocks, and follows the slow, fast and mixed parts by induction. So the note's section 7 is **not verified**. No gap in it was found either, but that is a reading, not a proof.
- The note says "for all sufficiently large d". Lean says "for every d ≥ 1", because small dimensions are absorbed into C.
- Conditions G5 and r < 40 of the note are not used, and G4 is used with a weaker bound.
- The note's corollary (exact order 1/d) also needs a lower bound, which is not in this package.
