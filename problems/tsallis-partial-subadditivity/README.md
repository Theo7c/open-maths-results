# Partial subadditivity of quantum Tsallis entropy for every q > 1 (Besenyei–Petz)

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed.

**Status:** [Lean-verified](lean/README.md) for the whole claim below, partly by another route than the written proof. The written proof was reviewed by AI only. No human has checked either, or that the Lean statement matches the question. Novelty unestablished.

## Claim

Let q > 1 be real, m and n finite, ρ12 a density matrix in M_n(C) ⊗ M_m(C) with reduced densities ρ1, ρ2, and T in M_n(C) with T ≥ 0. Then

  Tr (T ⊗ I2) ρ12 ( log_q ρ12 − log_q ρ1 ⊗ I2 − I1 ⊗ log_q ρ2 ) ≥ 0,  where log_q x = (x^(q−1) − 1)/(q − 1).

This is a full answer, for every q > 1, to the statement as cited below, subject to the limits on this page.

## Source of the question

A. Besenyei, D. Petz, "Partial subadditivity of entropies", Linear Algebra Appl. 439 (2013) 3297–3305, [doi 10.1016/j.laa.2013.03.035](https://doi.org/10.1016/j.laa.2013.03.035), **inequality (8), p. 3303**. The conjecture itself is unnumbered; (8) is the number of the displayed inequality.

**The range q > 1 is our reading.** The journal does not write the range of q beside (8). We read it as q > 1, the authors' context:

- the paper defines the matrix Tsallis entropy with "(q > 1)" (p. 3298);
- the special case it proves for product states is stated for q > 1;
- the conjecture is motivated by Audenaert's subadditivity theorem for q > 1 (the paper's ref. [1], inequality (7)).

A. Ileri, S. Demir, "On an inequality conjectured by Besenyei and Petz", Oper. Matrices 16(2) (2022) 299–307, [doi 10.7153/oam-2022-16-23](https://doi.org/10.7153/oam-2022-16-23), inequality (2), p. 302, state q > 1 explicitly.

**Known before**, as recorded in the sources above: product states for q > 1, and q = 2 with 2×2 factors (Besenyei–Petz); q = 2 in all dimensions (Ileri–Demir, Theorem 1); T = I (Audenaert 2007).

## What is not claimed

- Nothing for q ≤ 1.
- Nothing in infinite dimensions, and nothing for T that is not positive semidefinite.
- Nothing about equality cases.
- No separate claim about the operator (partial trace) conjecture on p. 306 of Ileri–Demir. It may be equivalent to the statement above, but we have not checked that.
- No novelty and no priority beyond "no earlier proof found in the sources listed" in [PRIOR-ART.md](PRIOR-ART.md), and that search is not complete.
- No human review. Lean confirms the claim, not each step of the written proof.

## The proof

Read [proof.md](proof.md), then [proof2.md](proof2.md). Relative to the frozen review version, the package updates status lines and cross-references. The four Gemini edits were already present there, in sections outside the final review's scope. See the list below; where they say "PROOF.md" or "PROOF2.md", read these two files. Put q = r + 1.

| Range | Where |
|---|---|
| Reduction to an operator inequality (L_r) | proof.md, section 1 (Proposition A) |
| 1 < q ≤ 2 | proof.md, section 2 (Theorem 1) |
| 2 < q ≤ 3 | proof2.md, sections 1–2 (Theorem 4) |
| q ≥ 3 | proof2.md, sections 1 and 3–6 (Theorem 5) |

**Edits after the final review (no mathematical change).** proof.md was written before proof2.md, so its status lines and section 5 said that non-integer q > 2 was a gap, and both files called themselves "not independently reviewed". These were corrected after the review: (1) the status line of proof.md and of proof2.md then said reviewed by AI only, not peer reviewed, no Lean (the last words were updated on 29 December, when the Lean proof was added); (2) proof.md line 4 and the heading and text of section 5 now point to proof2.md for non-integer q > 2. Not checked in the final review: four Gemini wording edits in proof.md sections 3–4 (see [PROVENANCE.md](PROVENANCE.md)). A second GPT Sol run on the same day read these edits and found that they preserve the mathematics. Sections 3–4 of proof.md (Theorems 2 and 3) are not needed for the claim.

## Status

| Field | Status |
|---|---|
| Source of the question | Besenyei–Petz, LAA 439 (2013), inequality (8), p. 3303; q > 1 read from context |
| Paper proof | [proof.md](proof.md) and [proof2.md](proof2.md) |
| Review | Final review by GPT Sol (OpenAI): "holds"; earlier reviews by Gemini (part of proof.md) and Claude (proof2.md); details and limits in [PROVENANCE.md](PROVENANCE.md) |
| Human peer review | Not done |
| Numerical checks | [verify/check_proof2.py](verify/check_proof2.py), floating point, no violation recorded; output not kept |
| Novelty | Unestablished; bounded [prior-art search](PRIOR-ART.md); GitHub search: 0 hits, code search narrowed |
| Lean formalisation | [Whole claim](lean/README.md), for every real q > 1; statement compared with the question by AI only |
| Release | Work in progress; not peer reviewed |

All text and the proof were produced by AI models, coordinated by Theo7c. AI review is not peer review.
