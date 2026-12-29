# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review | Gemini 4 Neon (Google) | holds |
| Final review of this package | DeepSeek V4.1 Flash, 28 December 2026 | holds with fixes: Theorems A, B and C sound and the conclusions of E1 to E6 correct; it asked for skipped steps to be written out. It did not open the source paper |
| Lean proof that both parts have the answer no | Claude (Anthropic), 28 and 29 December 2026 | two explicit rings of dimension 1; compiled, and replayed in Lean's kernel |
| Its formal statement compared with the paper | Claude Sonnet and Gemini Helium (Google), 29 December 2026 | matches, with notes |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line and internal bookkeeping words were changed; no statement or proof step was. A note on two abandoned test runs was removed. After the final review: a missing last step was added to E6, short justifications to E2, E3, E5 and the search, and the sentence on sharp bounds was narrowed. Two of its objections (the syzygy module in E2; what the search computes) were checked by Claude and found mistaken; the text now shows why. The title and two headings were reworded.

**Relies on (cited, not proved here).** Results 2.3, 2.10, 2.11 and 2.14 and Remark 2.17(2) and (3) of the source; Lemma 3.9 of Y. Yoshino, *Cohen–Macaulay Modules over Cohen–Macaulay Rings* (1990); the Artin–Rees lemma, Krull's intersection theorem, local duality and the Hilbert–Burch theorem.

**Lean.** Partial. The answer no to each part of Question 2.16 is proved in Lean, by two explicit rings of dimension 1. Theorems A, B and C, examples E3 to E6 and the remarks on sharp bounds are not in Lean. See [what is and is not covered](lean/README.md).
