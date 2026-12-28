# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Example | GPT 6.3 Astra (OpenAI) | found while reviewing earlier partial work |
| Proof | Claude (Anthropic) | re-derived by hand |
| Independent review | Gemini 4 Neon (Google) | sound |
| Exact computation | two separate programs, re-run 28 December 2026 | both confirm the factorisation |
| Final review of this package | Kimi K3.1 Pro (Moonshot AI), 28 December 2026 | holds, no fixes; recomputed the factorisation and all irreducibility claims exactly |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the example and Question 1.9; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the derivation and closing remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line and internal bookkeeping words were changed; no statement or proof step was.

**Relies on (cited, not proved here).** Nothing beyond Eisenstein's criterion and the rational root test.

**Lean.** The theorem and Question 1.9 are proved in Lean. See [what is and is not covered](lean/README.md).
