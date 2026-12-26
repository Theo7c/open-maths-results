# Provenance of the one-sign-change note

26 December 2026. This page covers [one-sign-change.md](one-sign-change.md) only.

**Status: paper-reviewed by AI, not Lean-verified.** No human mathematician has checked it. Novelty is not established. It is a partial result: the full conjecture is not proved.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof and text | Claude, an AI model made by Anthropic, coordinated by Theo7c | – | – |
| Independent review of an earlier version | Gemini, an AI model made by Google | The main theorem and its corollaries hold. One repair was required in a side result that this note does not contain | AI review of the earlier version, not of this text |
| Independent review of the full manuscript | Edi, an OpenAI assistant | Pass, no gap found in the main theorem, given the cited textbook facts from topology and Schubert calculus | AI review, not peer review |
| Citation check of the conjecture and of reference 3 | Edi | Statements quoted accurately | the title of reference 3 was wrong and was corrected afterwards |
| Search for earlier work | Claude | No full proof, counterexample or earlier source for the case with both signs found. Known or closely related cases are cited in the note | public sources only |

**Lean update (26 December 2026).** The full-sum case (m = k) of Theorem 1 was afterwards [verified in Lean](lean-one-sign-change/README.md). Selected partial sums (m < k), which the note also covers, were not, except that Corollary 1 (m = 1 and m = 2) now has its own [Lean proof](lean-top-two/README.md), by a different argument. The note itself is unchanged, so its status line predates this.

**Changes after the review of the full manuscript.** The pairing in fact (F5)(b) is spelled out. A remark explains why spreads beyond half the dimension do not matter. Textbook references were added, reference 3 was corrected, and a paragraph on earlier work for invariant subspaces and for selections of one sign was added. The text now says that the case k = 3 is covered by a separate proof. The status line was rewritten and private working notes were removed. These edits were not part of the review of the full manuscript. No step of the proof was changed.
