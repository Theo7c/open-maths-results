# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| P-matrices, counterexample (k ≥ 3) | found by Gemini Helium (Google) | checked by Claude (Anthropic) with its own exact program; reviewed by GPT 6.2 Sol (OpenAI), 28 December 2026: the statement matches the paper, and the example and its extension to larger n and k hold |
| P-matrices, two vectors (k = 2) | proved by GPT 6.2 Sol (OpenAI) | read line by line by Claude (Anthropic); reviewed by Gemini Helium (Google), 28 December 2026: holds. That reviewer had not opened Pinkus's paper; Claude then compared both conjectures with it, and they match |
| STP matrices, list of cases | proved by Claude (Anthropic), after a first counterexample by GPT 6.2 Sol (OpenAI) | reviewed by a Gemini model (Google): holds |
| Exact computation | P-matrix example and two-vector construction | confirmed in the original work |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds with fixes, no gap; recomputed the P-matrix example and its certificate, the two-vector construction and the base examples for STP matrices. It did not open the source or the cited papers |
| Lean proof | Claude (Anthropic), 28 December 2026 | the P-matrix counterexample only; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches, for the part covered |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** After review a wrong historical remark was removed from the STP file. Here status lines were replaced and one numerical cross-check was dropped. After the review of the counterexample one sentence was reworded ("full column rank"). After the final review: a convention for the zero vector was written out in the STP file, and the list of cited results was completed.

**Relies on (cited, not proved here).** The Fiedler–Pták characterisation of P-matrices; Johnson and Smith (2001) for one vector and P-matrices; the variation-diminishing theorem of Gantmakher and Krein, with its case k = n as given by Pinkus (Theorem VD); Stiemke's theorem; and the standard duality between a totally nonnegative plane and its orthogonal complement with alternating signs.

**Lean.** Partial. Only the P-matrix counterexample is proved in Lean, for every n ≥ 4 and 3 ≤ k ≤ n − 1. The case k = 2 and everything on strictly totally positive matrices are not. See [what is and is not covered](lean/README.md).
