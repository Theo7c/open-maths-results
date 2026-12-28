# Provenance

**AI-written and AI-reviewed, not peer reviewed. Novelty not established.** All steps are dated 28 December 2026. Research coordinated by Theo7c.

| Step | By (model family) | Result and limits |
|---|---|---|
| Choice of problem | Claude | Open Question 2 of arXiv:2301.06106v2. Wording taken from the v2 LaTeX source; the journal version still leaves the case open. |
| Proof and checking program | Claude (Opus 5.6) | Proof for characteristic 0 and k >= 3. The argument was found while the first prior-art search was still running. |
| First AI review | Claude (Opus 5.6), same family as the author | Found the proof sound. The two cited cases were not re-proved, the program was not run, and novelty was not assessed. |
| Prior-art search | Claude | No earlier answer found in the sources read. Gaps are listed in [PRIOR-ART.md](PRIOR-ART.md). |
| Computation | Program `checks/check.py`, run by Claude | Exact rational arithmetic: ALL OK for n <= 12 and 3 <= k <= n+1, 446 cases. This tests the construction in small cases; it does not prove the theorem. |
| Final AI review | GPT (GPT-6.2 Sol), a different family | Verdict: full resolution, sound. Reran the program with the same 446 passes. The Lean files were not rerun, and priority was not assessed. |
| Lean proof | Claude, 28 December 2026 | [Lean files](lean/README.md) and [log](lean/check.log): built in a fresh folder and replayed in Lean's kernel. Covers Open Question 2 of arXiv:2301.06106v2 for every field, every k ≥ 2 and every n, including the two cases cited from the paper. |
| Formal statements compared with the paper | Claude (Sonnet) and Gemini Helium (Google) | Both found that the Lean statements match. The journal version was not compared. |

## Changes after the final AI review

SHA-256 checksums of the proof, with LF line endings: the final review read `00fd6a965bf693c64fb831e2788909175bc089cced8ceee8cf0e8f3154d823f9`; [proof.md](proof.md) here is `a25103c6a8911b8a4cddbe2948faf22fb94479b10bdaa9fad4c0f1e85491dd30`. The changes between them are listed below.

Wording only. No proof step was changed, and the changes were not reviewed again.

- Requested by the reviewer: the theorem states n >= 1; the indices of w_{l,j} are restricted explicitly to 2 <= j <= k_l; the division-ring remark names the central copy of Q.
- For readers: the status line was rewritten, the two cited theorems are given by number instead of by LaTeX label, and the heading of section 5 now says "Worked example". Backslashes were added where formulas did not display correctly.

## Not done

- No peer review.
- The Lean proof takes other routes in places, so it does not check section 2(c) of the written proof, on the characteristic polynomial, or the use of coprime factors in section 4.
- The Lean proof does not cover Open Question 1, non-nilpotent matrices or the division-ring remark of section 6, and says nothing about novelty or priority.
- DeepMind's Lean files for the cited cases were read in part but not rerun.
- No separate check of the source authors' or journals' policies on AI use. No objection was seen in the parts of the source that were read.
