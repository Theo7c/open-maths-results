# Provenance

Every step below was done by AI models on 29 and 30 December 2026. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | Model | Outcome |
|---|---|---|
| Construction and write-up | Claude (Anthropic) | [proof.md](proof.md) |
| Lean proof, 30 December | Claude Opus 5.6 | [lean/](lean/REPORT.md): the theorems, by a grid construction |
| Release review of the Lean statement and proof, different family, 30 December | GPT Sol, gpt-6.2-sol (OpenAI) | Pass with wording fixes, since made; clean build and kernel replay. An AI review, not human peer review |
| Review 1, same family, separate session | Claude Opus 5.6 | Holds. Rederived the full proof with explicit constants, and wrote `review_check.py` |
| Review 2, different family | GPT Sol, gpt-6.2-sol (OpenAI) | Holds. Rederived each step by hand; did not rerun the scripts or repeat the literature search |
| Final reading and reruns, same family | Claude Opus 5.6 | No gap found; all five runs in [checks/](checks/README.md) passed |

## Not checked

- No human has checked that the Lean statements match the source.
- The written argument itself is not formalised.
- The first search did not read the publisher's edition (see [prior art](PRIOR-ART.md)); the 30 December release review reports reading the journal text (doi:10.1007/s00454-004-1089-3).
- The scripts test small cases only, in dimensions 4, 5 and 6.

## Changes for this page, not reviewed again

Wording only: the status line, the removal of notes about earlier drafts, and file names. No statement or proof was changed.
