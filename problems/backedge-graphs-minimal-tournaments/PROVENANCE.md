# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review 1 | Gemini (Google) | holds |
| Independent review 2 | GPT (OpenAI) | holds |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no gap; recomputed the probabilistic lemma and the block argument and ran the check program. It did not open the cited papers |
| Lean proof | Claude (Anthropic), 28 December 2026 | every B that is neither complete nor empty; built, and replayed in Lean's kernel |
| Lean proof, complete and empty B | Claude Opus 5.6 (Anthropic), 28 December 2026 | added later; a variant of the construction in arXiv:2609.08658v4, whose proof was read; whole package rebuilt and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches for the part then covered (B neither complete nor empty). |
| Full statement (every B) and credit compared with both papers' sources | Gemini Helium (Google) and a separate Claude Opus 5.6 reviewer (Anthropic, same family as the author), 28 December 2026 | the statement matches the conjecture for every B; the known cases are credited. Neither ran Lean or rechecked every line of the earlier proof files. Wording was corrected after the Claude review; Gemini saw the corrected text |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** None since the reviews, apart from the status line. After the final review: the meaning of "clique number of a tournament" was written out in Section 1 and one remark was made more precise; no proof step changed.

**Relies on (cited, not proved here).** The written proof cites the theorem of arXiv:2609.08658v4 for complete and empty B. The Lean proof does not rely on it.

**Lean.** Every case is proved in Lean. See [what is and is not covered](lean/README.md).
