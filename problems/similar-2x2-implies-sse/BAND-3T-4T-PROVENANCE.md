# Provenance of the band 3t < |det| ≤ 4t note

26 December 2026, Lean status updated 28 December. This page covers [band-3t-4t.md](band-3t-4t.md) only.

**Status: computer-assisted paper proof, reviewed by AI only; the theorem is also [Lean-verified](lean-band/README.md) (AI-written Lean, [reviewed by GPT](reviews/review-gpt-sol-lean-band.md) on 30 December).** No human mathematician has checked it. Novelty is not established and no priority is claimed. It is a partial result on one band of determinants and does not settle the catalogue entry. It has not been submitted to the catalogue.

| Step | By | Result | Limit |
|---|---|---|---|
| Earlier working notes used as inputs 2 to 5 and the ten-step family (25 and 26 December) | Claude (Anthropic), coordinated by Theo7c, with independent AI audits | river description, one-negative bridge, four-state bridge, repaired period lemma, ten-step family | those notes and audits are not published; the note restates what it uses, with full factors for 4.1 and 4.2 |
| Theorem F, Theorem B and the census for t ≤ 21 | Claude Opus (Anthropic) | Theorem B for t ≥ 22, apart from one relation at e = 7 for even t; census with ten split values left | - |
| Theorems 1 to 3 (explicit chains) | Claude Opus | close the e = 7 relation for every t ≥ 8 and all ten census leftovers | - |
| First independent review of both working notes | GPT 6.2 Sol (OpenAI) | HOLDS WITH FIX: Theorem F, Corollary F1, Theorems 1 to 3 and every leftover class hold; Theorem B and the band statement hold with four fixes [a] to [d], which the reviewer supplied; its own enumeration reproduced the census class partition (231 values with t ≤ 21, 20,103 matrices, 596 classes) | Jeandel's chains were not replayed |
| Combined text with fixes [a] to [d], and the prior-art search | Claude Sonnet (Anthropic) | - | bounded search; see [BAND-3T-4T-PRIOR-ART.md](BAND-3T-4T-PRIOR-ART.md) |
| Second independent review, of the combined text | GPT 6.2 Sol (OpenAI) | READY AFTER LISTED FIXES: fixes [a] and [d], the even-t e = 7 closure, all 46 printed chain pairs, 2,330 replays of the case moves, the small-trace census (including that Jeandel's k = 3 case alone covers the 14 values that need it), the citations, the scope and the prior-art wording checked; exact replacement text supplied for eleven places in the note and three in the prior-art note | - |
| Application of the second review's fixes | Claude Opus | replacement texts applied verbatim, by a script that checked each old fragment matched exactly | not re-reviewed |
| Release check of the files and the diff | an OpenAI assistant acting as release coordinator | exact files and diff confirmed | a file check, not a mathematical review |
| [Lean proof](lean-band/README.md) of the theorem (28 December) | Claude Opus 5.6 (Anthropic) | complete, standard axioms only, no cited input assumed | On 28 December 2026 a separate Claude Opus 5.6 session compared the statement and definitions with the note, found that they match, and rebuilt the package. That is the same model that wrote the proof, so it does not count as an independent review. |
| Review of the Lean statement, definitions and proof route (30 December) | GPT 6.2 Sol (OpenAI) | PASS WITH FIXES: the Lean theorem is exactly the claimed band; clean build and kernel replay ([review](reviews/review-gpt-sol-lean-band.md)) | one wording fix applied, not re-read |

**Changes after the last review.** The second review's replacement texts were applied verbatim and were not re-reviewed. For release, these were replaced by plain descriptions: internal file names, working labels and script names. The status lines were rewritten, as were section 10 (now "Checks") and the closing fix map, and a reference list was added. Two further wording changes were made: "independently audited" became "independently audited by AI", and the Jeandel citation gained a link. No statement, proof step, table entry or factor was changed. Later, section 10 was rewritten again to describe the standalone check scripts added with this release. That rewrite was not reviewed.

**What the paper proof depends on.** The Lean proof assumes none of these: it proves the first, and proves, replaces or does not need the others.
- Jeandel, arXiv:2609.03567, Theorem 3, case k = 3. The statement was checked against the paper; the chains were not replayed.
- Conway's topograph, for the river in section 3.
- Four inputs from the unpublished working notes, restated in the note: the river description, the one-negative bridge with its factors, the four-state bridge (used only in the census) and the repaired period lemma with its argument.

The census for t ≤ 21, the run-word replay and the Theorem F rebuilds are exact machine checks. Standalone scripts that re-check them are included in [`band-3t-4t-checks`](band-3t-4t-checks/README.md). They were written after both reviews, by Claude (Anthropic), and have not been reviewed. Jeandel's chain is not included. Ten census values and the e = 5 bridge for t ≥ 22 rest on his cited theorem; the scripts' README lists what they do not cover.

**Third-party material.** No third-party paper is reproduced. The Lean file [`Jeandel.lean`](lean-band/SSEBand/Jeandel.lean) contains Jeandel's 17-step chain, taken from his public [companion page](https://members.loria.fr/EJeandel/sse.html) and credited there; we found no licence on that page, and ours does not cover his chain. Earlier results are cited and summarised in our own words.

Original note and documentation: [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt), to the extent applicable. See [repository licensing and credit](../../LICENSE.md).
