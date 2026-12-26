# Provenance of the two-solutions note

26 December 2026. This page covers [two-solutions.md](two-solutions.md) only.

**Status: paper-reviewed by AI, not Lean-verified.** No human mathematician has checked it. Novelty is not established. It is a related partial result and does not settle the catalogue entry.

| Step | By | Result | Limit |
|---|---|---|---|
| Original proof, as one section of a longer working manuscript (25 December) | Claude Opus 5.6 (Anthropic), coordinated by Theo7c | - | - |
| First independent review of Theorem 3 | GPT 6.2 Sol (OpenAI) | step 3d false as stated, with a counterexample; clarifications asked in 3a, 3e and 3g | Theorem 3 survived because only late terms of the sequence are used |
| Repairs of 3a, 3d, 3e and 3g | Claude | - | - |
| Second independent review, of the repairs | GPT 6.2 Sol (OpenAI) | 3a, 3e and 3g hold; 3d holds with the explicit restriction q_k <= p_c, which was then added; asked that the multiplicity step cite [GN, Theorem 1.1(2), eq. (4)], which was done | other sections of the working manuscript were not reviewed and are not published |
| Standalone text of the theorem and corollary | Claude | - | - |
| Independent review of the standalone text, steps 3a to 3g and the references | Gemini 4 Neon (Google) | no mathematical gap; four required exposition and citation fixes | the cited results of [GN] and [HJ] were taken as correct |
| Search for earlier work | Claude | existence near p_c and step 3a are known and credited; the multiplicity statement was not found | bounded search; see [PRIOR-ART.md](PRIOR-ART.md) |
| Release check of the files and the diff | an OpenAI assistant acting as release coordinator | exact files and diff confirmed | a file check, not a mathematical review |

**Changes after the last review.** The four Gemini fixes were applied after that review and were not re-reviewed: a remark on why the Fritz John multiplier rule applies on the Hilbert space D and the constant c > 0 in 3e; the bound -Lap w_j <= 2d w_j and the subsequence in 3f; the Fatou bound in 3g; bibliography titles and the remark on the discrete Hardy–Littlewood–Sobolev inequality. Two optional polish items (the grid in 3a, the exponent remark in 3d) were not applied. For release, internal file names were replaced by the status lines at the top and the sentence before the references, and an internal revision note was removed. No step of the proof was changed.

**What it depends on.** The corollary uses the small-amplitude family of Garay and Novoa [GN, Theorem 1.1(2), eq. (4)]. Step 3a is He and Ji's [HJ, Theorem 1.8]; the note sketches an argument but relies on their theorem. Both are recent arXiv preprints. The other inputs are classical: the sharp Sobolev inequality, the Brezis–Lieb lemma, the Fritz John multiplier rule, discrete Hardy–Littlewood–Sobolev and Green function asymptotics.

**Third-party material.** No third-party paper is reproduced. Earlier results are cited and summarised in our own words.
