# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review 1 | GPT 6.2 Sol (OpenAI) | holds |
| Independent review 2 | Gemini Helium (Google) | holds |
| Numerical illustration | re-run 28 December 2026 | no contradiction; weak evidence only |
| Final review of this package | Kimi K3.1 Pro (Moonshot AI), 28 December 2026 | holds, no fixes; recomputed every constant and tested two numerical examples |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for both theorems, including the Kreiss matrix theorem; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; Steps 2 and 3 of the written proof are replaced by another argument |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** The proof text is unchanged since both reviews; only the status and origin lines were replaced.

**Relies on (cited, not proved here).** Kreiss matrix theorem.

**Lean.** Both theorems are proved in Lean, with a different argument for Steps 2 and 3. See [what is and is not covered](lean/README.md).
