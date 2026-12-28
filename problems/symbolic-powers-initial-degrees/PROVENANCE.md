# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.3 Astra (OpenAI) | sound with fixes; counterexample checked independently; the fixes were re-checked |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds, no mathematical fix; re-derived the trace formula, the exponent count and the lower bound, and reran two of the supplied checks. It did not open the source paper |
| Lean proof | Claude (Anthropic), 28 December 2026 | partial: Theorem B only; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches, for Theorem B only |
| Second Lean proof, for Question 4.7 | Claude (Anthropic), 28 December 2026 | the answer yes, with a weaker constant than Theorem A; built, and replayed in Lean's kernel |
| Its formal statement compared with the paper | Claude Sonnet and Gemini Helium (Google), 28 December 2026 | matches; the constant may depend on the ideal |
| Third Lean proof, for Theorem A | Claude (Anthropic), 28 December 2026 | complete, with the constant max(1, N−1); built, and replayed in Lean's kernel |
| Its formal statement compared with the paper | Claude Sonnet and Gemini Helium (Google), 28 December 2026 | matches |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** None in the mathematics since the re-check. After the final review: the list of cited results was corrected: the Briançon–Skoda theorem is not used. No statement or proof step changed.

**Relies on (cited, not proved here).** Standard facts on p-bases (Matsumura) and on reductions of ideals with D generators (Huneke and Swanson); in characteristic 0, the last appendix of the source; for the corollary, Theorem 4.8 of the source.

**Lean.** [Theorem A](lean-theorem-a/README.md), including the case N ≤ 2 of Question 4.6, and [Theorem B](lean/README.md) are proved in Lean. The Lean proof of Theorem A differs from the written one in several places. Theorem 1 as worded, the corollary in section 4 and the computed checks are not in Lean. An [earlier Lean proof](lean-question-4-7/README.md) gives Question 4.7 with a weaker constant that may depend on the ideal.
