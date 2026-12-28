# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.2 Sol (OpenAI) | holds after repairs; the repaired text was re-checked twice and holds |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds with fixes, no gap; re-derived the pairing argument in (a), the edge cases of (b), the false and true cases of (c), and both theorems in (d). It took the source's cited results as stated and did not run the programs |
| Lean proof | Claude (Anthropic), 28 December 2026 | partial: (a), (b) and one complex counterexample to (c) with q = 0; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches, for the parts covered |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Since the last re-check only the status line changed. After the final review: the size conditions were written out, a wrong remark about equality in (d) was replaced, the 2 × 2 example in (c) was restated correctly, and the list of cited results was completed.

**Relies on (cited, not proved here).** Lemma 6.2 and Theorems 2.1 and 4.2 of the source, and the Gauss–Markov theorem. Section 5.1 of arXiv:1609.00048 is cited for background only.

**Lean.** Partial. Parts (a) and (b) are proved in Lean over the reals and the complex numbers, and one complex example shows that (c) fails for q = 0. Counterexamples with q ≥ 1, when exactly (c) holds, and part (d), are not in Lean. See [what is and is not covered](lean/README.md).
