# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review 1 | GPT 6.3 Astra (OpenAI) | sound with fixes; independent numerical tests passed |
| Independent review 2 | Gemini 4 Neon (Google) | sound with fixes; independent runs passed |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds with fixes, no gap: the list of cited results, the wording of the credit to Araújo, and one short count. It did not open the cited sources |
| Lean proof | Claude (Anthropic), 28 December 2026 | partial: the integers and number fields, not function fields; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches, for the integers and number fields |
| Lean proof for function fields | Claude (Anthropic), 31 December 2026 | Theorem 1(b) for every global function field; built, and replayed in Lean's kernel. The formal statement was compared in the review below |
| Review of the full package and comparison with arXiv v6 | GPT 6.2 Sol (OpenAI), 31 December 2026 | pass with fixes, since made to the texts; all 19 modules rebuilt from scratch and replayed in Lean's kernel. The journal full text was unavailable; the reading of (Q2) and the choice of admissible shapes use the paper |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** The reviewers' wording fixes were applied. A sketch about Araújo's example, never separately checked, has been left out here. After the final review: the count in Theorem 2 was written out for small T, the credit to Araújo was worded more carefully, and the list of cited results was completed. After a last check, the credit to Araújo in the proof file was made more cautious; no proof step changed.

**Relies on (cited, not proved here).** The product formula for Haar measure (Corollary 4.2 of the source); the standard fact that the ring of S-integers of a global field is a cocompact lattice; standard facts on Dedekind domains and their profinite completions.

**Lean.** Theorem 1(a) is proved in Lean for every Dedekind domain in the setting of the proof, Theorem 1(b) for the S-integers of all number fields and all global function fields, and Theorem 2 for the integers in dimension one. For function fields the Lean proof does not use the cited lattice fact. See [what is and is not covered](lean/README.md).
