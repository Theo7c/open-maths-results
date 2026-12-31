# Provenance of the constant-Neumann-data note

28 December 2026, updated 31 December. This page covers [proof.md](proof.md), the scripts in `verify/` and the Lean package.

**Status: reviewed by AI only. No human has checked it.** Lean disproves both conjectures as worded in arXiv v2, over H¹ ([statements and limits](lean/REPORT.md), [replay log](lean/replay-log.txt)): the sector of radius 1 and angle 32/27 violates the inequality of Conjecture 1, and a 2 x 1 rectangle, with its long axis as the mirror line, refutes Conjecture 2 by a consequence of the source's own rectangle result. The note's stronger results (Theorem 1's range of limit values and zero limit, the equality Corollary, the angle 1.19 bounds of Theorem 2, the smooth examples of Theorem 3 and the exactly-one-mirror-line case of Theorem 4) are written arguments, computer-assisted where indicated, and are not in Lean. Novelty is not established and no priority is claimed.

## AI disclosure and review history

The argument, the text and the scripts were written by an AI model. Theo7c coordinated the research and does not claim human authorship of the proof.

| Step | By | Result | Limit |
|---|---|---|---|
| Argument, first text and scripts | Claude Opus 5.6 (Anthropic) | - | - |
| Independent review of the whole argument, against the LaTeX of arXiv v2 | Gemini 4 Neon (Google; the model requested, per the dispatch log) | "Holds": no gap found, four minor remarks | ran only the start certificate; read the other two scripts without running them |
| Changes for the four remarks | Claude Opus 5.6 | see below | **not re-reviewed** |
| Standalone text for this folder | Claude Opus 5.6 | see below | not independently reviewed at that stage; see the next row |
| Second full review, of the standalone text and all three scripts | GPT 6.3 Astra (OpenAI), medium effort | Theorems 1, 3 and 4 **hold**; Theorem 2 **holds with fixes** (citations, notation, script output). It pointed out that the equality statement of Conjecture 1 fails too | internals of the Arb library, the printed journal article and Song-Zou not checked |
| Fixes for that review, and the Corollary | Claude Opus 5.6 | listed below | checked only as in the next row |
| Recheck of the passages changed after the GPT review | Claude Sonnet 5.6 (Anthropic) | no mathematical fault | changed passages only; **same model family as the author** |
| Lean proof of parts of Lemmas 1 to 3 and of the rectangle example | Claude (Anthropic), 28 December 2026 | built, and replayed in Lean's kernel; three standard axioms | [partial](lean/README.md): C¹ functions; none of Theorems 1 to 4 |
| Formal statements compared with the note | Gemini Helium (Google), 28 December 2026 | match, with limits | did not look at the proofs or the build |
| Rerun of all three scripts from this folder | Claude Opus 5.6 | all exit 0; see below | same model family as the author |
| Lean disproofs of both conjectures as worded, over H¹ (`not_conjecture1`, `not_conjecture2H`, `sector_counterexample`) | Claude Opus 5.6, 31 December 2026 | 31 modules; three standard axioms; none of Theorems 1 to 4 |
| Comparison of those statements with arXiv v2, and clean rebuild with kernel replay | GPT 6.2 Sol (OpenAI), 31 December 2026 | pass with wording fixes, now applied and not reviewed again. The journal text was not available |

The rows about the C¹ Lean layer are history and describe only that layer. The rectangle equality is Huang, Li, Li and Yao, Corollary 5.2. Left to Solve's entry arxiv-2211.15110 carries a formal result by @ceejcake (declared Claude Opus 5.5) on the box inequality (1.7), which is not Conjecture 1 (see [issue 194894](https://github.com/lefttosolve2/open-math-agents/issues/194894)). A bounded search on 31 December 2026 found no further settlement; this establishes no priority.

**Changes after the review.** No theorem statement or numerical bound was changed.
- The start certificate now also proves that the zero it uses is the *first* positive zero of J_1, and that J_0 is negative there. Its comments explain the tail bound.
- Theorem 3 now starts from a sector of Theorem 1, so it no longer depends on python-flint.
- One compressed limit step in section 6 is written out.
- For this folder: the status lines, section 1 (including the paragraph on reading "even modes") and section 10 were rewritten. The sentence that the best constant 0 cannot be negative now cites the source. Working remarks were removed. Two scripts lost an optional path argument, and the two certificates now refuse to run under `python -O`. The formulas in the scripts are unchanged.

**After the GPT review.** Added: the Corollary on equality; citations for |J_n| <= 1 and for the interlacing of Bessel zeros; the gauge argument and the mean correction in section 6; the quantity Phi(t) in section 7. The rectangle remark now says plainly that it follows from the source. Rounded values are no longer written as equalities. `named_sector.py` now prints an interval that contains the root; its certified bounds are unchanged, and it was run again.

## Script runs

Python 3.14.4, python-flint 0.9.0, numpy 2.5.5, scipy 1.18.1, in a fresh virtual environment.

| Script | Result |
|---|---|
| `start_certificate.py` | `ALL CHECKS PASS`; F(pi^2) >= 9.7133 on the quarter disc; about 1 s |
| `named_sector.py` | `CERTIFIED`; 4.9443 < F(mu_2) < 5.1593 and P^2/(2A) = 8.5513; under 1 s |
| `crosscheck.py` | F(mu_2) = 5.1590 at angle 1.19; 2 x 1 rectangle 14.28318531, equal to 8 + 2 pi to all printed digits; about 1 s |

## What it depends on

- Theorem 1 and Theorem 3: the written argument and `start_certificate.py` (Python integers and fractions only).
- Theorem 2: the written argument, `named_sector.py`, the Arb library through python-flint, and standard facts on zeros of Bessel functions, which are cited and not proved.
- Theorem 4: the written argument only.
- The statement that the limit is never negative when kappa_1 = mu_2 uses Theorem 1.4 of the source. The counterexamples do not need it.

## Earlier work

This was a bounded search, last refreshed on 28 December 2026. It found no earlier proof or disproof of either conjecture, and no erratum. That does not show the result is new.

- **Papers citing the source:** the six listed by OpenAlex. The arXiv sources of five were searched for their references to it. None settles either conjecture.
- **Z. Song, W. Zou**, *Some inequalities on Laplacian eigenvalues with Neumann type boundary data for planar disk and annulus* (2026), [doi](https://doi.org/10.1007/s42985-026-00375-0), is the sixth. Only its abstract was read. It announces eigenvalue counting estimates for annuli and annular sectors, and a study of the boundary-mean-zero problem on the unit disc.
- **Erratum:** Crossref records no update to the source, arXiv has no version after v2 (29 April 2024), and a web search found none. The publisher's page was not seen.
- **Also searched:** arXiv by title, abstract and author, Zenodo, general web search, and the Left to Solve registry on GitHub. The registry's Lean proof concerns an inequality for boxes that is already in the source, as [issue 194894](https://github.com/lefttosolve2/open-math-agents/issues/194894) there points out.

## Unchecked

- The wording of both conjectures in the printed journal article. All quotations are from arXiv v2.
- The full text of Song and Zou.
- MathSciNet, Google Scholar and zbMATH; non-English sources, talks and theses.
- Whether the authors already know of these examples. They have not been contacted.

## Third-party material

No third-party paper is reproduced. The two conjectures are quoted with attribution, and other results are cited in our own words.
