# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.3 Astra (OpenAI) | sound with fixes, no mathematical gap; its own computation for n = 1 to 4 passed |
| Final review of this package | Gemini Helium (Google), 28 December 2026 | holds, no gap; recomputed claims (1) to (4) and the listed words with its own program on a finite part of T, tested Step 2 on 6,233 cases, ran `check.py 1`; did not check the citations |
| Second full read of the proof | Claude (Anthropic), 28 December 2026 | no gap; same model family as the author, so not independent |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the theorem; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** The reviewer's citation and wording fixes were applied; the proof did not change. The limits on the front page were spelled out for this package. After the final review: two small wording notes from that review were adopted (Sections 1 and 4); no proof step changed.

**Relies on (cited, not proved here).** Compactness of first-order logic.

**Lean.** The theorem is proved in Lean, with an ultraproduct in place of the compactness theorem. See [what is and is not covered](lean/README.md).
