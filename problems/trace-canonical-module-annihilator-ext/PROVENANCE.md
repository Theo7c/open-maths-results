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

| Lean proof of the criteria, the examples, the low-dimensional cases and sharpness | Claude (Anthropic), 31 December 2026 | 38 modules compiled and replayed in Lean's kernel |
| Release review of that package, including a comparison of the new statements with the paper | GPT 6.2 Sol (OpenAI), 31 December 2026 | pass with fixes: rebuilt from scratch; main theorems use only Lean's three standard axioms; asked for the paper bridges, credits and links now added |

The rows above the last two keep their original, narrower scope. The fixes made after the last review were not reviewed again.

**Text changes after review.** Only the status line and internal bookkeeping words were changed; no statement or proof step was. A note on two abandoned test runs was removed. After the final review: a missing last step was added to E6, short justifications to E2, E3, E5 and the search, and the sentence on sharp bounds was narrowed. Two of its objections (the syzygy module in E2; what the search computes) were checked by Claude and found mistaken; the text now shows why. The title and two headings were reworded.

**Relies on (cited, not proved here).** Results 2.3, 2.10, 2.11 and 2.14 and Remark 2.17(2) and (3) of the source; Lemma 3.9 of Y. Yoshino, *Cohen–Macaulay Modules over Cohen–Macaulay Rings* (1990); the Artin–Rees lemma, Krull's intersection theorem, local duality and the Hilbert–Burch theorem.

**Lean.** Lean proves both negative answers in general, Theorems A, B and C, Corollary B1, the stated answers for examples E1 to E6 in explicit ring models, the low-dimensional results and the sharpness of the first two bounds. That these models are the rings named here, and that the definition of a canonical module used in Lean agrees with the usual one, is checked in writing, not in Lean. The computations section of the proof is not covered. See [what is and is not covered](lean/README.md).
