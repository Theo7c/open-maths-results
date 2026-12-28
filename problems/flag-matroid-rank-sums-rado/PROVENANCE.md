# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | no computation |
| Early review | Gemini 4 Neon (Google), medium effort | holds; hand checks only; not counted as the final review |
| First review | Claude Opus 5.6 (Anthropic), same family as the author | holds; a random test of 87,598 small representations (57,884 of flag type) found no failure of Propositions 5 and 6; the test script was not saved |
| Final review | GPT 6.2 Sol (OpenAI), medium effort, 28 December 2026, of the statement and proof given here | holds (full resolution); two optional wording points not applied (matching left ends in X in the Corollary; discarded edges could be kept with weight zero); earlier work unverified |
| Lean proof | Claude Opus 5.6 (Anthropic), 28 December 2026 | complete for the conjecture and the Theorem; built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)) |
| Formal statement compared with the source | Claude Sonnet 5.6 (Anthropic, same family as the author) and Gemini Helium (Google), medium effort | both: matches. No human has compared them |
| Search for earlier work | Claude (several runs) | see [prior art](PRIOR-ART.md) |

**Text changes after the final review.** The statement and proof are unchanged; only the title and status lines of proof.md differ. Both earlier reviews read the same statement and proof. Optional wording notes from the reviews are not applied. The Lean proof was finished after these reviews, and they did not cover it.

**The written proof relies on (cited, not proved there).** The matroid union theorem and the Rado-Perfect theorem on matroids induced by bipartite graphs.

**Lean.** The conjecture and the Theorem are proved in Lean, with several steps done differently and without the two cited theorems. Part (iii) of the Corollary is not a separate Lean statement. See [what is and is not covered](lean/README.md).
