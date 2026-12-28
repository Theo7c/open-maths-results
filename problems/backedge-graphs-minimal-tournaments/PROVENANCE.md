# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review 1 | Gemini (Google) | holds |
| Independent review 2 | GPT (OpenAI) | holds |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no gap; recomputed the probabilistic lemma and the block argument and ran the check program. It did not open the cited papers |
| Lean proof | Claude (Anthropic), 28 December 2026 | every B that is neither complete nor empty; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches for the part covered; the complete and empty cases are not proved in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** None since the reviews, apart from the status line. After the final review: the meaning of "clique number of a tournament" was written out in Section 1 and one remark was made more precise; no proof step changed.

**Relies on (cited, not proved here).** The theorem of arXiv:2609.08658v4 for complete and empty B.

**Lean.** Partial. Every B that is neither complete nor empty is proved in Lean; the complete and empty cases are cited, not checked. See [what is and is not covered](lean/README.md).
