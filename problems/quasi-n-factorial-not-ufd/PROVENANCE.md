# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | GPT 6.3 Astra (OpenAI) | sound, no gap; scripts re-run |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds with fixes: no gap in the proof; it asked for the exact wording of Question 5.1, the definition, the citation of Nagata's theorem and two spelled-out half-sentences. It did not open the source papers |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the Theorem; built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; most of the remarks are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line and internal bookkeeping words were changed; no statement or proof step was. After the final review: the question and definition were quoted, Nagata's theorem was listed as cited, and two short justifications were added (integral closure of the union; products of two y terms in Lemma 2).

**Relies on (cited, not proved here).** Nagata's theorem on unique factorisation after localising at a prime element, and standard facts on unique factorisation domains and integral closure. One consistency remark cites Coykendall and Smith.

**Lean.** The Theorem is proved in Lean, including the case of Nagata's theorem that it uses. See [what is and is not covered](lean/README.md).
