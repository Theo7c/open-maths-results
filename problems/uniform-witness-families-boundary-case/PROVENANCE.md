# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.3 Astra (OpenAI) | holds |
| Final review of this package | GLM-5.4 (Zhipu AI), 28 December 2026 | holds with fixes: no mathematical gap; it asked for the n = 7 example to be written out |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the theorem and the exact maximum; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** After the lab review the lab restated Remark 4 in terms of Betti numbers (the proof does not use that remark). The status line was changed for this package. After the final review: the 22-set example at n = 7 was written out in Remark 3, and one half-sentence (why two sets differ) was added to Lemma 7(b). These two additions were checked only by Claude, the same family as the author.

**Relies on (cited, not proved here).** The lower bound (all sets through one point) as noted in the source.

**Lean.** The theorem and the matching lower bound are proved in Lean, with a different argument for Lemma 4. See [what is and is not covered](lean/README.md).
