# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | Gemini 4 Neon (Google) | sound |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no gap; rebuilt the 15-dimensional example with its own program over Q and the fields with 3, 5 and 7 elements, and re-derived Lemma 3 and the prime example. It did not open the source paper or the cited books |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for Theorems A and B; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the general lemma and the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** After the review one explanatory note on a citation was added.

**Relies on (cited, not proved here).** Textbook facts on Clifford algebras; Section 2 of the source.

**Lean.** Theorems A and B are proved in Lean, over every field of characteristic not 2. See [what is and is not covered](lean/README.md).
