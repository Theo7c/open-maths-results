# Provenance

Every step below was done by AI models. No human mathematician has checked this work.

| Step | By | Version | Result and limits |
|---|---|---|---|
| Proof and check programs | Claude Opus 5.6 (Anthropic) | reviewed text (below), 28 December 2026 | candidate proof |
| First review | Claude Opus 5.6 (Anthropic), separate session, medium effort; same family as the writer | reviewed text, 28 December 2026 | no gap found; definition checked against arXiv v1; both programs rerun and passed, plus its own rule test and negative control; five optional wording points |
| Final review | GPT Sol, gpt-6.2-sol (OpenAI), medium effort; different family | reviewed text, 28 December 2026 | PASS, no mathematical gap found; theorem matches the conjecture in arXiv v1 and in the journal text; confirms that the ZM-group formulas with known errors are not used; both programs passed, plus its own examples. Not covered: the whole group H, Lean, GitHub code search |
| Search for earlier work | Claude Opus 5.6; the final reviewer also looked | 28 December 2026 | see [prior art](PRIOR-ART.md); public sources only |
| Wording fixes and this note | Claude Opus 5.6 | text in this note (below), 28 December 2026 | checked in the next step |
| Wording check of the changes and this note | GPT Sol, gpt-6.2-sol (OpenAI), medium effort | changes from the reviewed text to the text in this note, 28 December 2026 | the changed proof sentences are supported and the claim is unchanged; edits asked for in README.md and in this file; the one about this file (a supposed sign change in Lemma 2) was a misreading of a diff marker |
| Edits after the wording check | Claude Opus 5.6 | 28 December 2026 | README.md, PROVENANCE.md and PRIOR-ART.md; proof.md untouched. A separate Claude session (same family as the writer) read the first round of these edits and asked for two corrections about the errors in the source paper; those corrections and the final tidying were not re-read by another model |

**Which text was reviewed.** Both reviews read the proof as it stood on 28 December 2026. The proof in this note is not the identical file. SHA256, taken with LF line endings:

| File | SHA256 |
|---|---|
| Reviewed proof, 28 December 2026 (not included here) | `6b1afe28a47ef3c191bea8be61bf1fc9f5055c8d19be19a0df195c316f4adfcb` |
| Proof after the wording changes | `896d364222fdfc44fa2ee7d29d239fee663db2a795b5efae5802f7d5139f2fc1` |
| Proof in this note, [proof.md](proof.md) | `b3f08fbb5e850b61e7fdf25c7ae349285a71cde8e7c63f8135e7f61fdf593a69` |

The first two differ only in the wording changes 1 to 4 and the presentation changes 6 to 8 below. The last two differ only in the status lines at the top, which now mention the Lean proof, and in backslashes that make formulas display correctly.

**Text changes after review (no claim, hypothesis or proof step changed).** The first five answer the reviewers' optional points:

1. Section 1, automorphisms of K0 and Lemma 1: says why kappa may be adjusted by an inner automorphism.
2. Lemma 2: says why the numbers u_{w,i} exist (they are 0 or 1). The equation x_i + u_{w,i} = t itself did not change: it reads the same, with the same sign, in the reviewed text and in this note.
3. Section 3, Case 2: says that J may be empty, which character is missed, and that constituents are counted with multiplicity.
4. Section 4, step (2): says that H1 contains all of M, so M_1 is present even if 1 is not in I.
5. check_K.py: only the description at the top changed (automorphisms are listed up to inner ones; the program tests Lemmas 1 and 2).
6. The status lines at the top of the proof were rewritten: they now mention the AI reviews, the missing peer review and Lean proof, and that Section 2 of the source paper is not used.
7. Section 5: the simpler construction is called "The simpler H" instead of by an internal working label.
8. Section 6: the two programs are given with their path, `checks/`.

**Checks.** Both programs were rerun after the wording fixes, on 28 December 2026: check_K.py passes (348 proper cases, and the full cycle obstructed for all four choices of primes); check_B.py passes (71 cases).

**The written proof relies on (standard facts, not proved there).** Schur-Zassenhaus and Hall theorems, Mackey's formula, Clifford-type facts on induced characters, Dirichlet's theorem on primes in progressions, realisation of representations over finite fields. Nothing from the source paper beyond its definitions, and nothing from Brescia.

**Lean.** The theorem is proved in Lean, by Claude, 28 December 2026: built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)). This came after the reviews above, which did not cover it. Lean uses a different and simpler group H and assumes nothing beyond Lean's standard axioms, so it confirms the theorem but does not check the written proof. Claude Sonnet 5.6 (same family as the author) and Gemini Helium (Google) compared the formal statement with the source; no human has. See [what is and is not covered](lean/README.md).
