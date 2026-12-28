# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.3 Astra (OpenAI) | holds |
| Final review of this package | Kimi K3.1 Pro (Moonshot AI), 28 December 2026 | holds with fixes: no mathematical gap; one pointer to an unpublished note, removed in this version |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the theorem and the corollary, including the theorem of Gyárfás; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Since the review only citations, the status line and a remark changed. After the final review: a pointer to an unpublished companion note was removed; no proof step changed.

**Relies on (cited, not proved here).** Gyárfás's theorem that P_t-free graphs of bounded clique number have bounded chromatic number.

**Lean.** The theorem and its corollary are proved in Lean. See [what is and is not covered](lean/README.md).
