# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review 1 | GPT 6.3 Astra (OpenAI) | sound; two editorial fixes |
| Independent review 2 | Gemini 4 Neon (Google) | sound |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no fixes; re-derived the regularity of the ring, the Pierce stalks and Lemma 3, ran the check program and an extra exhaustive check over the field with two elements. It did not open Bergman's paper |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for Theorems 1 and 2; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the ring in Theorem 1 is not the one in the written proof |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Two editorial fixes after the first review; the second review read the fixed text. Here the status section was removed. After the final review the note was rewritten to lead with Question 12 and to credit the earlier answer to Question 11; no proof step changed.

**Relies on (cited, not proved here).** Bergman's Lemma 1 (the part used is re-derived).

**Lean.** Theorems 1 and 2 are proved in Lean. For Theorem 1 Lean uses a different ring with the same properties, so the written construction itself is not checked. See [what is and is not covered](lean/README.md).
