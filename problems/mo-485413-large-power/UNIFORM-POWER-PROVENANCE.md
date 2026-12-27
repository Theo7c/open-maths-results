# Provenance of the uniform-in-the-power note

**Later note (27 December 2026).** The [simultaneous power rate note](uniform-power-rate.md) gives a bound of order 1/d for all powers s >= 2 at once, and does not use C4 or C6. It also points out that one sentence in the proof of Lemma 1 in [the earlier note](uniform-power.md), about deleting columns, is worded the wrong way round; the inequality displayed after it is correct. The earlier proof text is unchanged.

26 December 2026. This page covers [uniform-power.md](uniform-power.md) only.

**Status: paper-reviewed by AI, not Lean-verified.** No human mathematician has checked it. Novelty is not established.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof, text and simulations | Claude Opus 5.6, an AI model made by Anthropic, coordinated by Theo7c | – | – |
| Desk check | A second Claude session | No gap found | Same model family as the author, so not independent. The convergence argument and the solution of the evolution equation in section 2 were only partly checked |
| Independent review of the whole argument | Gemini 4 Neon, an AI model made by Google | Holds. No mathematical defect; three clarifications asked for | AI review, not peer review. The cited theorems C1 to C5 were checked from memory, and the scripts were not read |
| Search for earlier work | Claude | no proof or refutation found | short search of public sources; no journal database |

**Changes after the review.** The three clarifications were added (centring before Kolmogorov's inequality and the bound on c₁; d² ≥ 2K; M ≥ 1). For this public version the introduction and section 10 were written, internal labels were removed and links were added. The reviewer has not seen those last changes.

**Edi release check.** C1 to C5 were compared against the cited source statements (including the Davidson-Szarek corrigendum); C6 was checked against the compiled `gap_bound` and the eigenvalue min-max implication. The public introduction and limitations were inspected. The numerical observation at s = 1 is not asserted as a theorem. The proof steps are unchanged from the reviewed, clarified version. No human review or new Lean proof.
