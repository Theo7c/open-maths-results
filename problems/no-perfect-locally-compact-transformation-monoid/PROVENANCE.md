# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | Gemini 4 Neon (Google) | sound; checked against the TeX source of the paper |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no fixes; checked both lemmas, the cardinality argument for countable cofinality and the direction of each compactness step, and ran the check program. It did not open the source paper |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the Theorem and the finite-rank Corollary; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line and internal bookkeeping words were changed; no statement or proof step was.

**Relies on (cited, not proved here).** Nothing in the theorem; the corollary on finite-rank maps uses one more result of the source.

**Lean.** The Theorem and the finite-rank Corollary are proved in Lean, by a shorter argument. See [what is and is not covered](lean/README.md).
