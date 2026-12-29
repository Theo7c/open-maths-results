# Provenance

Every step below was done by AI models. No human mathematician has checked this work.

| Step | By | Text | Result and limits |
|---|---|---|---|
| Proof | Claude (Anthropic) | first version | - |
| Review | Gemini (Google, gemini-4-neon, medium effort), different model family | an EARLIER, longer file that contained this proof (Theorem A) together with other results | sound for Theorem A; cited theorems F1-F8 checked as statements in the arXiv sources, not re-proved. **Not the text of this package** |
| Final review | GPT Sol (OpenAI, `gpt-6.2-sol`), medium effort, read-only | the question-1 text with SHA256 `85ae4f1a2e394009a73f53c8614bd5978b0fe06fc61042dd02b767d7bfe2b3ff` | HOLDS. Checked the statement against the quoted question, A1-A3, A4 and both quotient steps, the limit, and the credit; F1-F8 support their stated uses. Novelty not assessed |

**Text change after the final review.** One line, the attribution of (F2): it now cites AMO Lemma 3.5 for the exact arbitrary-z statement and Osin Lemma 4.4 as relative length one only. Wording only; **it was not re-reviewed.** The text in this package has SHA256 of its `proof.md` as in [SHA256SUMS.txt](SHA256SUMS.txt) (that file also has status lines added at the top, and the source question is paraphrased rather than quoted; nothing else differs).

**Lean.** None. The problem has not been formalised, and a formalisation would only be partial because the proof rests on eight cited theorems on relatively hyperbolic groups.

**Computation.** None; none is part of the proof.

**Relies on (cited, not proved here).** F1-F8, see the README.

Not peer reviewed; AI review is not peer review.
