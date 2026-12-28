# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proofs | Claude (Anthropic) | - |
| Review of the counterexamples | GPT 6.3 Astra (OpenAI) and Gemini 4 Neon (Google) | holds |
| Review of the classification | GPT 6.3 Astra (OpenAI) | holds after repairs; one sentence of Lemma 3 was then reworded as the reviewer asked and has since been read by the final reviewer below |
| Final review of this package | Gemini Helium (Google), 28 December 2026 | holds with fixes: one wording fix in the README, no gap, including the added reasons in Lemma 3 and step (H); ran `check_tree.py` for q = 2 and 3; did not check the cited papers |
| Lean proof | Claude (Anthropic), 28 December 2026 | Theorem 6, Corollary 7 for all forests, and the counterexamples; built, and replayed in Lean's kernel. An earlier version of this page had only the counterexamples |
| Formal statement compared with the arXiv paper | Claude Sonnet (Anthropic) and Gemini Helium (Google), 28 December 2026 | both: matches, with notes; neither checked the proofs or the journal version |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** After the last review one sentence in Lemma 3 of linear-forests.md (no loops in an auxiliary digraph) was reworded. Here the status lines, file names and two remarks about earlier drafts were also changed. A later check by Claude added short reasons in Lemma 3 and in step (H) of linear-forests.md, and clarified a remark in counterexamples-p9.md. After the final review: the README now says q ≥ 2, as the proof does; no proof file changed. Credits for earlier special cases were added after that review. After Ju and Huang's 2025 paper was read in full, the credits, the statement of the open cases and one credit line in linear-forests.md were updated; no proof step changed.

**Relies on (cited, not proved here).** Gyárfás's theorem on P_t-free graphs; Erdős's theorem on graphs of large girth and chromatic number.

**Lean.** The answer for every forest H is proved in Lean, including Gyárfás's theorem. Some steps are done differently from the written proof. The case where H has a cycle is not in Lean. See [what is and is not covered](lean/README.md).
