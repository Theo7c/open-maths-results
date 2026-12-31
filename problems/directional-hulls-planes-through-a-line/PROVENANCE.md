# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof, three planes | Claude (Anthropic) | - |
| Review, three planes | GPT 6.2 Sol (OpenAI) | holds after two repairs in the limit step; the repairs were re-checked and hold |
| Proof, any number | Claude (Anthropic) | - |
| Review, any number | GPT 6.2 Sol (OpenAI) and Gemini Helium (Google) | Sol: holds after repairs, re-checked; Helium: holds |
| Final review of this package | Gemini Helium (Google), 28 December 2026 | holds, no gap, including the added reasons in Steps 4, 6 and 7; tested the hardest steps with small symbolic and numerical examples; did not run `checks/` or check the cited theorems |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** After the last reviews only status lines, file links and the related-work paragraph changed, and a list of points for reviewers was removed. A later check by Claude, the same family as the author, then led to wording changes: statements of scope, two remarks about removed deposits deleted, and reasons added or made clearer in Steps 4, 6 and 7 of any-number-of-planes.md. After the final review: two wording notes from that review were adopted (Lemma 3 of three-planes.md, Step 6 of any-number-of-planes.md) and an unconfirmed theorem number in Step 3 was replaced by a chapter reference; no proof step changed. Later, the book reference in Step 3 was replaced by the original paper, and half a sentence was added on applying the estimate to u − P; checked only by Claude, the same family as the author.

**Relies on (cited, not proved here).** Interior and boundary regularity for fully nonlinear elliptic equations (Evans, Krylov, Caffarelli–Cabré, Silvestre–Sirakov) and standard viscosity theory. Theorem 1.2 of Silvestre–Sirakov was checked against its arXiv text. The interior estimate used in Step 3 of `any-number-of-planes.md` was checked against Theorem 1.2 of the paper by Cabré and Caffarelli ([author copy](https://web.mat.upc.edu/xavier.cabre/docs/papcaf.pdf), [doi](https://doi.org/10.12775/tmna.1995.030)): it covers continuous viscosity solutions, needs no smoothness of F, and is stated for concave F, the convex case following by a change of sign. The book by the same authors was not read and is no longer cited.

**Lean.** Exactly three planes only, by Claude Opus 5.6, 31 December 2026 (`hull_three_planes`, `no_example`; [report](lean/REPORT.md), [replay log](lean/replay-log.txt)). GPT 6.2 Sol (OpenAI) compared the statements with the source question and rebuilt the 13 modules with kernel replay on 31 December 2026: pass with fixes to wording and links, applied and not reviewed again. Only Lean's three standard axioms. The general case is not in Lean: its regularity theory is not available there. The cited theorems above belong to that general proof, not to the Lean three-plane proof.
