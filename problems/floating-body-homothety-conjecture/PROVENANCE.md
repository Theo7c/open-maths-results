# Review and provenance

The authoring model was Claude (Anthropic); research coordinated by Theo7c. Gemini reviewed the original mathematical argument and independently checked Lemma 2. A replacement for one cited regularity step was incorporated before the later manuscript. GPT 6.3 Astra independently read the entire revised manuscript, including the regularity bootstrap, osculating quadratic forms, Sard argument and limiting critical-point argument, on 26 December 2026. It found no proof gap, but identified a misleading endpoint remark outside the proof. This has been corrected, and the theorem and Sections 2–7 are unchanged from the independently reviewed version. These are AI checks, not human peer review or Lean verification.

| Evidence | SHA-256 |
|---|---|
| Original private manuscript before final primary-source edits | `3ed574298951f881ccb49d69a14c0568bb5db25df0db1e3702694e9681e41249` |
| Exact manuscript independently reviewed by Astra | `509ae69c5513314bfb2f60c31fb3d922f91aa3755376c3918fbe8e6551fa7b41` |
| Published manuscript (four local wording edits) | `9930489226a2d291bbd13ac9ca836dcf1a45c1296c1d631a1d72c0243fcf1ab5` |

The four edits are the release-status line, the distinction from the affine reflection-symmetric cases, a precision edit to the introductory unimodality description, and correction of the half-area remark. The latter distinguishes the degenerate unscaled intersection from a separate rescaled limit. No theorem hypotheses or proof steps changed.

## Literature and scope

- Meyer and Reisner (1991), [DOI 10.1007/BF00181409](https://doi.org/10.1007/BF00181409), pp. 327–337, were read from the indexed original article text, with imperfect OCR. The independent reviewer also checked pp. 333–335: Theorem 3 supports strict convexity, centroid contact and the stated regularity under its hypotheses. Neither the PDF nor an OCR transcription is redistributed here.
- Stancu, [arXiv:2612.31613v1](https://arxiv.org/abs/2612.31613v1), treats reflection-symmetric planar bodies (including invertible affine images), and related higher-dimensional settings. Fish, Ryabogin, Sun and Yaskin, [arXiv:2610.10229](https://arxiv.org/abs/2610.10229), require an interval of levels for their planar statement. The local result of Alfonseca et al. and the small-level results of Werner–Ye differ in their assumptions. See the manuscript for detailed citations and remaining partially read sources.
- Bounded independent literature screening on 26 December found no equivalent full symmetric-planar arbitrary-single-level result, but does not establish novelty or priority; unindexed submissions or overlooked sources may exist.
- The public registry statement was checked on 26 December. It is quantified over all dimensions. The repository had no proof at the corresponding path and the two matching PRs were a problem proposal (#334456) and statement-only PR (#346505), not a solution. This does not guarantee that no related contribution exists.

Only the symmetric planar specialization is claimed in this note. No upstream proof submission has been made by us.
