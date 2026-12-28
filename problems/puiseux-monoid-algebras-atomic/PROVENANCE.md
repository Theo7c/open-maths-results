# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review 1 | GPT 6.3 Astra (OpenAI) | sound; three wording fixes, re-checked |
| Independent review 2 | Gemini 4 Neon (Google) | sound; 525 further cases computed without exception |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no gap; checked the root count in every characteristic, the chain condition including the note on finite subsets, and Lemmas 1 and 2 on small examples. It did not run the program or check the quotations from other papers |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for Theorem A and Corollaries B, C and D; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; Lemma 1(d) and the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Since the reviews only citations, headings, the status line, one internal pointer and the wording of the title changed. Later a note was added in Step 4 on the definition of the almost ACCP (finite subsets). Half a sentence was added in the notation section: the degree facts hold for every rational r > 0. After the final review: one sentence in README.md on r = 1/q was made more precise.

**Relies on (cited, not proved here).** Nothing; the statements answered are quoted.

**Lean.** Theorem A and Corollaries B, C and D are proved in Lean, with a different argument for the key step. See [what is and is not covered](lean/README.md).
