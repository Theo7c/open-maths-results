# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.3 Astra (OpenAI) | sound, no gap |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no fixes; re-derived the height bound, the flatness step, the valuation and the limit argument by hand. It did not open the source paper or the theorem of Eftekhari and Khorsandi |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the Theorem and the consequence for polynomial rings; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the ring is a variant of the written one |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line and internal bookkeeping words were changed; no statement or proof step was. An unproved remark on longer tuples, which the reviewer did not cover, was left out.

**Relies on (cited, not proved here).** Only the corollary on polynomial rings: Eftekhari and Khorsandi, Theorem 2.1.

**Lean.** The Theorem and its consequence for polynomial rings are proved in Lean, with a close variant of the ring, so the written construction itself is not checked. See [what is and is not covered](lean/README.md).
