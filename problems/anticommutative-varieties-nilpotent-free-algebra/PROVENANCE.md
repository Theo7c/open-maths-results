# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | Gemini 4 Neon (Google) | holds, for Question 4.3 |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no fix; re-derived the uniform bound for every bracketing, the step to the free algebra over any field and the characteristic 2 case, and ran its own exact check in small cases. It did not check the citations |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for Theorem A; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; the algebra is a variant of the written one, and the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Section A of a longer research note, with no proof step changed; headings, the status line and the conventions were reworded, and the field is no longer assumed infinite, which the proof does not need. The other sections concern Question 4.2 and are not included.

**Relies on (cited, not proved here).** Nothing.

**Lean.** Theorem A is proved in Lean, over every field and for every n ≥ 2, with a variant of the algebra, so the written construction itself is not checked. See [what is and is not covered](lean/README.md).
