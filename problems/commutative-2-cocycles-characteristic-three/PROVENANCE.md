# Provenance

**Source question.** Conjecture 3.3 of arXiv:0907.4780v7 (A. Dzhumadil'daev, P. Zusmanovich; J. Algebra 324 (2010), 732-748). The wording was checked against the v7 source. The author's website copy, dated 26 December 2020, still states it as a conjecture.

**Who did what.** The mathematics, the code and the text were produced by AI models.

| Step | Model family | Date | Outcome |
|---|---|---|---|
| Proof (Theorems 1 and 2) and `checks/check.py` | Claude (Anthropic, Claude Opus 5.6) | 28 December 2026 | Written, and checked by its author |
| Recheck of the proof, by hand | Claude (Claude Opus 5.6); same family as the author, so not independent | 28 December 2026 | No error found. It added the lemma on ideals and the facts on other isogeny types, and suggested wording changes |
| Cross-family review | Gemini (Google, Gemini 4 Neon, medium) | 28 December 2026 | Sound, no required fixes. It read the version before the additions listed below |
| Final cross-family review | GPT (OpenAI, GPT-6.2 Sol, medium) | 28 December 2026 | Full resolution in the paper's Chevalley-basis scope. Steps 1-6, 8, 11 and 12 sound. Corrections asked for in three places (ideal lemma, forms, closing remark) and in the credits; all applied, listed below. No code was rerun |

These are AI reviews. None of them is peer review.

**Changes after the Gemini review.** Taken from the recheck. No step of the proof of Theorem 1 changed.
- The list of ideals of L was first cited from the literature. It is now proved in the Lemma at the end of the proof of Theorem 2.
- Identity (4) is stated without an unneeded "±", and the sentences in the proof of F3 were reordered.
- The section on forms says "absolutely irreducible", and the closing remark now covers adjoint and intermediate isogeny types.

The final GPT review read the Lemma and the closing remark.

**Corrections after the final GPT review.** Items 1 to 3 below are corrections: they repair a step of the ideal Lemma, change the condition in the statement about forms, and add a missing bound. A read of the release text by GPT-6.2 Sol (low) on 29 December 2026 checked them and found no error in either theorem; it asked for further small clarifications (the G2 ideal in the quotient argument, the SL_9/μ_3 detail, wording), made and not re-read. No step of the proof of Theorem 1 changed.
- Lemma on ideals, G2 case: the passage from one short root vector to all of them is spelled out (adjacent short roots b, c are linked through c−b with constant ±2).
- Forms: "absolutely irreducible" is replaced by the explicit condition (the form becomes one of the algebras over an algebraic closure), which also covers sl_3.
- Closing remark: for Lie(SL_9/μ_3) the integrality of the normalised form and the upper bound dim B ≤ 2 are added.
- Credits: the Lean sl(2) witness needs a nontrivial ring; the Lean vanishing theorem is over algebraically closed fields of characteristic 0; the An–Tan–Yan setting (arXiv:2509.14695) is described exactly.
- A speculative sentence on what the 2020 note meant was removed.
The reviewer also said the Weil-restriction remark holds for inseparable E/K; the text still limits it to separable E/K.

**Computation.** `checks/check.py` was run on 28 December 2026 for the 14 cases in `checks/check-output.txt`. The recheck and the Gemini review read the code; the recheck did not rerun it. Larger cases were not run.

**Lean proof.** Written by Claude (Claude Opus 5.6) on 30 December 2026 from proof.md, which it also read critically without finding an error. Both theorems, their quotients and the forms section are proved, and Chevalley bases are shown to exist for every irreducible root system. Details and limits: [lean/REPORT.md](lean/REPORT.md). It was then reviewed, as below.

**Release review, 30 December 2026.** GPT (OpenAI, GPT-6.2 Sol, medium): pass with fixes. It compared the Lean statements and definitions with the journal version, arXiv v7 and the author's copy, checked the key steps of the written proof, and rebuilt and replayed all 11 Lean modules (nine audited theorems, standard three axioms). Fixes asked for: state the scope next to the Lean claim, remove a sentence about "central" in proof.md, and add two credits. All applied to the text and not re-read; no Lean file changed. Limits: the Python examples were not rerun, most citing papers were not read in full, and novelty is not established.

**Not done.**
- No peer review.
- No review of the Lean proof by a person.
- The source authors were not contacted.
- Novelty is not established; see [PRIOR-ART.md](PRIOR-ART.md).
