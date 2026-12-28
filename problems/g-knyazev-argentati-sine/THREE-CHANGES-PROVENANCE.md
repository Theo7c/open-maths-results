# Provenance of the three-changes note

26 December 2026. This page covers [three-changes.md](three-changes.md) only.

**Status: paper-reviewed by AI. The bound for m <= 3 and every k is Lean-verified.** No human mathematician has checked it. Novelty is not established. It is a partial result: the full conjecture is not proved.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof | Claude Opus 5.6 (Anthropic), coordinated by Theo7c; text prepared by Claude Sonnet 5.6 | - | - |
| Independent review of the proof note | Gemini 4 Neon (Google) | pass, no repair | took the k = 3 theorem and the one-sign-change theorem as given |
| Independent review of this text, sections 1 to 8 | Gemini 4 Neon | pass, no required repair | same; sections 9 and 10 were not audited |
| Search for earlier work | Claude | no earlier proof found in the sources checked; related results are credited in section 10 of the note | public sources only |

**Lean update (26 December 2026).** The conjectured bound for m <= 3 was afterwards verified in Lean, first [for k <= 4](lean-three-changes-k4/README.md) and then [for every k](lean-three-changes/README.md). That checks the bound, not every sentence of the note. The note itself is unchanged, so its status line predates this.

**Lean update (28 December 2026).** The same bound is now also verified with the spread of A compressed to X + Y, the form Knyazev and Argentati use ([details](lean-three-changes/README.md#the-sharper-spread)). Lean proof: Claude Opus 5.6. Statement compared with the conjecture by Gemini Helium (Google), which could not open the paper, and with the paper's source by Claude.

**What it depends on.** The theorem uses the k = 3 case, which is [verified in Lean](lean/README.md). The corollary also uses Theorem 1 of the [one-sign-change note](one-sign-change.md), which is Lean-verified only for full sums (m = k).

**Changes after the last review.** Status wording, links, "one or both may be empty" in section 1.1, and "fix unit vectors in the lines x and y" in section 6. No step of the proof was changed.
