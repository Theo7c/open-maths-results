# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.2 Sol (OpenAI) | holds after repairs; the repaired text was re-checked twice and holds |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds with fixes, no gap; re-derived the pairing argument in (a), the edge cases of (b), the false and true cases of (c), and both theorems in (d). It took the source's cited results as stated and did not run the programs |
| Lean proof | Claude (Anthropic), 28 December 2026 | partial: (a), (b) and one complex counterexample to (c) with q = 0; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches, for the parts covered |
| Second Lean proof, for (c) with q = 1 | Claude (Anthropic), 28 December 2026 | one complex counterexample, n = r = 3, ℓ = 2; built, and replayed in Lean's kernel |
| Its formal statement compared with the paper | Claude Sonnet and Gemini Helium (Google), 28 December 2026 | matches, with notes |
| Lean proof of the exact list for (c) and of fixed-size (d) | Claude Opus 5.6 (Anthropic), 30 December 2026 | real and complex; in [lean-c-d/](lean-c-d/REPORT.md) |
| Review of that proof and these claims | GPT 6.2 Sol (OpenAI), 30 December 2026 | pass with fixes, since made to the texts; all 31 modules of lean-c-d compiled from scratch and replayed in Lean's kernel; audited theorems use only Lean's three standard axioms. The earlier packages were compared at source and log level, not rebuilt |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Since the last re-check only the status line changed. After the final review: the size conditions were written out, a wrong remark about equality in (d) was replaced, the 2 × 2 example in (c) was restated correctly, and the list of cited results was completed.

**Relies on (cited, not proved here).** Lemma 6.2 and Theorems 2.1 and 4.2 of the source, and the Gauss–Markov theorem. Section 5.1 of arXiv:1609.00048 is cited for background only.

**Lean.** Parts (a) and (b) are proved in [lean/](lean/README.md); the exact list for (c) and the fixed-size statement (d) in [lean-c-d/](lean-c-d/REPORT.md). The dimension-free version of (d) and the separate error formulas in the written proof are not in Lean. The conjecture and the cited bounds are due to Epperly and Webber.
