# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof and test scripts | Claude Opus 5.6 (Anthropic) | see [checks](checks/README.md) for the tests |
| Earlier review | Gemini 4 Neon (Google), medium effort | holds: statement match, Lemmas 1 and 2, full theorem; no computations run; pointed out that Lemma 1 is already published. **Not the final review** |
| First review | Claude Opus 5.6 (Anthropic), medium effort, same family as the author | holds; hand checks only; compared the older real families with Lemma 1 |
| Final review | GPT Sol (`gpt-6.2-sol`, OpenAI), medium effort, different family | the theorem, Lemmas 1 and 2 and the closing remark hold; Lean target right as mathematics, not compiled. Novelty unverified. Original Oxley, Motzkin, Bonnice-Kelly and Hansen sources not opened; no code run |
| After the final review | wording and credit only, 2026-12-28 20:46Z | the reviewer's three edits: the sentence on linkages in Lemma 1(b), the opening of Step 4.1, and the credit that Lemma 2 is known. Not re-reviewed |
| Search for earlier work | Claude (several runs) | see [prior art](PRIOR-ART.md) |
| Release preparation | Claude Sonnet 5.6 (Anthropic), same family as the author | compared the statement and definitions with the arXiv v2 TeX; hand-checked the closing remark of the proof; read the test scripts; wrote the Lean target. **Not a review** |

**Status.** Reviewed by AI only (Claude, an earlier Gemini review, then GPT Sol). Novelty not established.

**Checksums (SHA-256).** The final review read a proof.md with checksum `50f3a0daa0ba7c941261b12411d47b4ef5caa27766681e26d9af4aec58784362`. proof.md here has `44b0444dc89aef6ba40463deac6e66bf739f79b4820c38d953e1b537b8b57f81`: it differs in the three edits listed above, in the status line, in the last sentence of the Credit section, and in any backslashes that make formulas display correctly.

**Text.** Up to the final review the mathematics in proof.md had not changed since it was first written; only the title, source and status lines and the Credit section were edited. After it, the sentence on linkages in Lemma 1(b) and the opening of Step 4.1 were rewritten more fully, as the reviewer asked.

**Closing remark.** The last bullet under "Remarks" in proof.md states a slightly more general result (real-representable matroids satisfying two extra hypotheses). The first two reviews do not mention it. The final review says it holds. A hand check during release preparation also found no gap: once the element v is given, Steps 2 to 4 use only the real representation and the inequality for si(M/v). The test scripts do not test it.

**The written proof relies on (cited, not proved there).** Gammoids are closed under minors and representable over the reals (Oxley, *Matroid Theory*, 2nd ed., Section 3.2 and Corollary 11.2.18, both as quoted in the source paper, not checked in the book); Menger's theorem; the Sylvester-Gallai theorem; the de Bruijn-Erdős theorem. Lemma 1 is proved there but is not new. The Lean proof assumes none of these.

**Lean.** The theorem is proved in Lean, by Claude, 28 December 2026: built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)). This came after the reviews above, which did not cover it; the "Lean target" they mention was an earlier hand-written version of the statement. Claude Sonnet 5.6 (same family as the author) and Gemini Helium (Google) compared the formal statement with the source; no human has. Lean takes its own route for Lemma 1, Lemma 2, Step 4.2(ii) and the uses of Sylvester-Gallai, so it does not check those written arguments. No gap was found in the steps the two proofs share. See [what is and is not covered](lean/README.md).
