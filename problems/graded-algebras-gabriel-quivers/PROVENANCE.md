# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.3 Astra (OpenAI) | sound |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no fixes; re-derived the extension step for non-semisimple degree 0, the rank and dimension bounds, and the matching of simple modules, and ran the supplied check. It did not open the source paper |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the Theorem; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the Corollary and the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line and internal bookkeeping words were changed; no statement or proof step was.

**Relies on (cited, not proved here).** Standard facts (semicontinuity, the noncommutative Zariski-open argument is written out).

**Lean.** The Theorem is proved in Lean; the Corollary and the remarks are not. See [what is and is not covered](lean/README.md).
