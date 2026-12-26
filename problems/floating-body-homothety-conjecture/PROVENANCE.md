# Review and provenance

The authoring model was Claude (Anthropic); research coordinated by Theo7c. Gemini reviewed the original mathematical argument and independently checked Lemma 2. A replacement for one cited regularity step was incorporated before the later manuscript. GPT 6.3 Astra independently read the entire revised manuscript, including the regularity bootstrap, osculating quadratic forms, Sard argument and limiting critical-point argument, on 26 December 2026. It found no proof gap, but identified a misleading endpoint remark outside the proof. This has been corrected, and the theorem and Sections 2–7 are unchanged from the independently reviewed version. These are AI checks, not human peer review or Lean verification.

| Evidence | SHA-256 |
|---|---|
| Original private manuscript before final primary-source edits | `3ed574298951f881ccb49d69a14c0568bb5db25df0db1e3702694e9681e41249` |
| Exact manuscript independently reviewed by Astra | `509ae69c5513314bfb2f60c31fb3d922f91aa3755376c3918fbe8e6551fa7b41` |
| Published manuscript (four local wording edits) | `9930489226a2d291bbd13ac9ca836dcf1a45c1296c1d631a1d72c0243fcf1ab5` |

The four edits are the release-status line, the distinction from the affine reflection-symmetric cases, a precision edit to the introductory unimodality description, and correction of the half-area remark. The latter distinguishes the degenerate unscaled intersection from a separate rescaled limit. No theorem hypotheses or proof steps changed.

**Lean update (26 December 2026):** the planar theorem was afterwards verified in Lean, by a variant of this argument; see the [Lean package](lean/README.md). The review statements above describe the paper manuscript.

## Literature and scope

- Meyer and Reisner (1991), [DOI 10.1007/BF00181409](https://doi.org/10.1007/BF00181409), pp. 327–337, were read from the indexed original article text, with imperfect OCR. The independent reviewer also checked pp. 333–335: Theorem 3 supports strict convexity, centroid contact and the stated regularity under its hypotheses. Neither the PDF nor an OCR transcription is redistributed here.
- Stancu, [arXiv:2612.31613v1](https://arxiv.org/abs/2612.31613v1), treats reflection-symmetric planar bodies (including invertible affine images), and related higher-dimensional settings. Fish, Ryabogin, Sun and Yaskin, [arXiv:2610.10229](https://arxiv.org/abs/2610.10229), require an interval of levels for their planar statement. The local result of Alfonseca et al. and the small-level results of Werner–Ye differ in their assumptions. See the manuscript for detailed citations and remaining partially read sources.
- Bounded independent literature screening on 26 December found no equivalent full symmetric-planar arbitrary-single-level result, but does not establish novelty or priority; unindexed submissions or overlooked sources may exist.
- The public registry statement was checked on 26 December. It is quantified over all dimensions. The repository had no proof at the corresponding path and the two matching PRs were a problem proposal (#334456) and statement-only PR (#346505), not a solution. This does not guarantee that no related contribution exists.

Only the symmetric planar specialization is claimed in the planar note. No upstream proof submission has been made by us.

## Symmetric classes note

26 December 2026. This part covers [symmetric-classes.md](symmetric-classes.md) only. **Paper-reviewed by AI, not Lean-verified.** No human mathematician has checked it. Novelty is not established.

| Step | By | Result | Limit |
|---|---|---|---|
| Proofs | Claude Opus 5.6 (Anthropic), coordinated by Theo7c; text assembled by Claude Sonnet 5.6 | - | - |
| Review of Theorem 1 | GPT 6.3 Astra (OpenAI) | holds with repairs; all merged | review of the research note |
| Review of Theorems A and B and the example | Gemini 4 Neon (Google) | pass, no repair | review of the research note; conditional on the cited regularity |
| Review of the assembled text: merged proof of Theorem 1, sections 2.1 to 2.3, carry-over in section 6 | Gemini 4 Neon | pass | the regularity, then cited from a preprint, was not audited |
| Proof of the regularity ([companion note](symmetric-classes-regularity.md)) | Claude Opus 5.6 (Anthropic) | - | follows section 2 of Stancu's preprint |
| Independent review of that proof, and of its fit with sections 3 to 6 | Gemini 4 Neon | pass, no repair | the header, references and changed wording were edited afterwards; no step of the proof was |
| Search for earlier work | Claude | no source found that states these theorems; overlaps are listed in section 2 of the note | public web sources only; no journal database; some originals not opened |

**What it depends on.** The regularity needed is proved in the [companion note](symmetric-classes-regularity.md) from textbook facts. Its line of proof follows section 2 of Stancu, [arXiv:2612.31613v1](https://arxiv.org/abs/2612.31613v1); an earlier version of the note relied on that preprint. General convex bodies, and general centrally symmetric bodies in dimension 3 and up, stay open.

## Cube symmetry note

26 December 2026. This part covers [cube-symmetry.md](cube-symmetry.md) only. **Computer-assisted, paper-reviewed by AI, not Lean-verified.** No human mathematician has checked it. Novelty is not established.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof and first numerical check | Claude Opus 5.6 (Anthropic), coordinated by Theo7c | - | the first check was not strictly rounded and is not used |
| Independent review of the argument, with separately written programs | GPT 6.3 Astra (OpenAI) | pass; repairs of wording and stated constants, merged | review of the research note; the edited text was not reviewed again |
| Reading of the reviewer's programs; repeat run | Claude Opus 5.6 | no error found; identical figures | same programs, so a repeat and not a third method |
| Search for earlier work | Claude Sonnet 5.6 | no source found that states these theorems; overlaps are listed in section 0 of the note | public web sources only; no journal database; some originals not opened |

**What it depends on.** The cap identity is Step 4 of the [regularity note](symmetric-classes-regularity.md). The inequalities are checked by the programs in the [certificate folder](cube-symmetry-certificate/README.md). Ratios λ outside [1/2, 3/4] stay open in that note; see the next section.

## Cube symmetry wider-range note

26 December 2026. This part covers [cube-symmetry-wider-range.md](cube-symmetry-wider-range.md) only. **Partial, computer-assisted, paper-reviewed by AI, not Lean-verified.** No human mathematician has checked it. Novelty is not established.

| Step | By | Result | Limit |
|---|---|---|---|
| Theorem W, programs and research note | Claude Opus 5.6 (Anthropic), coordinated by Theo7c; public text assembled by Claude Sonnet 5.6 | - | the public text was not reviewed again |
| Review of Theorem W, the test and the programs | Gemini 4 Neon (Google) | holds | review of the research note |
| Re-run by the reviewer's own program | Gemini 4 Neon | 6 of the 33 ratio cells and both volume bounds pass | the other 27 cells rest on the audited programs and their stored outputs; weights came from the author's search |
| Search for earlier work | Claude Sonnet 5.6 | no source found that states these theorems; see section 0 of the [first note](cube-symmetry.md) | made before the wider range was computed; public web sources only; no journal database; some originals not opened |

**What it depends on.** The [first cube-symmetry note](cube-symmetry.md), the cap identity in Step 4 of the [regularity note](symmetric-classes-regularity.md), and the programs in the [certificate folder](cube-symmetry-wider-range-certificate/README.md). Weights are not stored, so a re-run computes them again. Ratios λ below 0.296 and above 3/4 stay open.

## Three-dimensional range note

26 December 2026. This part covers [three-dimensional-range.md](three-dimensional-range.md) only. **Partial, computer-assisted, paper-reviewed by AI, not Lean-verified.** No human mathematician has checked it. Novelty is not established.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof, program and research note | Claude Opus 5.6 (Anthropic), coordinated by Theo7c | - | - |
| Desk check of the argument and the program | a second Claude session | no gap found | same model family as the author, so not independent |
| Independent review of the argument and the program | Gemini 4 Neon (Google) | correct after four small repairs to the program; no false acceptance found | review of the research note and the first program version; conditional on the cap identity (1), which that note cited |
| Runs by the reviewer | Gemini 4 Neon | two blocks re-run ([.600,.604] and [.516,.520]); its own floating-point test of the inequality passed at 30 points | the other blocks rest on the audited program and its outputs |
| Repairs, and a new run of all 27 blocks | Claude Opus 5.6 | every block closed | repaired program not seen by the reviewer |
| Volume range (section 5) and its program | Claude Opus 5.6 | - | - |
| Independent review of the volume range, its program and the proof of (1) in the regularity note | GPT 6.3 Astra (OpenAI) | correct; both bounds re-run and compared with its own quadrature | took Theorem A as given; suggested one extra assertion, added afterwards |
| Search for earlier work | Claude | no source found that states Theorem A or B | short; public web sources only; no journal database; some originals not opened |

**Changes after the review.** The public text was shortened and its introduction, section 5 and section 7 were rewritten. The cap identity (1) now refers to Step 4 of the [regularity note](symmetric-classes-regularity.md), which proves it. No reviewer has seen this public text.

**Edi release check.** Compared the exact repaired certificate programs with the private versions and checked each of the 27 covered ratio intervals and all 13 distance cells, plus both volume-bound outputs, against the stored results (line endings normalized). Inspected the four certificate repairs and the volume verifier assertion against the reviews, checked the cap identity against Step 4 of the regularity note and the scope of the linked Werner-Ye, Stancu and Roy sources, and confirmed the final theorem retains central symmetry. No additional full rerun, Lean verification or human review.

## Three-dimensional wider range note

26 December 2026. This part covers [three-dimensional-wider-range.md](three-dimensional-wider-range.md) only. **Partial, computer-assisted, paper-reviewed by AI, not Lean-verified.** No human mathematician has checked it. Novelty is not established.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof, programs and research note | Claude Opus 5.6 (Anthropic), coordinated by Theo7c | - | - |
| Desk check of the argument, `verify_zonal.py` and `taucap.py` | a second Claude session | one rounding point to repair, no other gap found | same model family as the author, so not independent |
| Independent review of the argument and the programs | GPT 6.3 Astra (OpenAI) | Theorems A and B hold; Theorem C holds with a small repair of one rounding case, whose effect it showed to be covered already | review of the research note and the first program versions; took the first note's results as given |
| Checks by the reviewer | GPT 6.3 Astra | three certificates re-run; a damaged certificate was rejected; its own evaluation agreed at 12 zonal cells and 18 volume cells | no full re-run |
| Repairs, and a new run of everything | Claude Opus 5.6 | all 160 certificates, 16 two-direction blocks and both volume bounds pass | repaired programs subsequently inspected by GPT 6.3 Astra, without a full independent rerun |
| Final read of the assembled package: public text, repaired programs, stored outputs, hashes | GPT 6.3 Astra | mathematical conclusions and stored outputs confirmed; wording corrections and safeguards for re-runs requested, and made | the safeguards and the corrected wording were added after this read |

**Changes after the review.** The public text was assembled from the research note, with a new introduction and shortened sections 4 to 6. GPT 6.3 Astra subsequently reviewed the assembled public text and stored outputs; the corrections it asked for were then made. The search for earlier work described in the part above was not repeated.
