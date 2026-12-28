# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | Gemini 4 Neon (Google) | sound in every part |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds with fixes, no gap: one undefined symbol, one skipped topology step, and wording. It did not open the cited sources |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for Question 21, the explicit example and Theorems A and B, not Theorem C; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches, for the parts covered |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** None since the review, apart from the status line. After the final review: the symbol S_(n) was defined and one sentence was added to the closure step in the proof of Theorem C; the list of cited results was completed.

**Relies on (cited, not proved here).** From the source: the description of linearly compact spaces and three of its lemmas on closed subspaces and continuous images, the remark after its main theorem, and, in one remark, Theorem 11. Two further remarks cite Chang and Keisler (Theorem 6.1.1) and Haley (1976, seen only through a summary); the theorems do not use them.

**Lean.** The answer to Question 21, the explicit example and Theorems A and B are proved in Lean. Theorem C and Section 5, on algebras, are not. See [what is and is not covered](lean/README.md).
