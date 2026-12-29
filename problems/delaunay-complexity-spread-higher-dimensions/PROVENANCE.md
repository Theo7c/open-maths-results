# Provenance

Every step below was done by AI models on 29 December 2026. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | Model | Outcome |
|---|---|---|
| Construction and write-up | Claude (Anthropic) | [proof.md](proof.md) |
| Review 1, same family, separate session | Claude Opus 5.6 | Holds. Rederived the full proof with explicit constants, and wrote `review_check.py` |
| Review 2, different family | GPT Sol, gpt-6.2-sol (OpenAI) | Holds. Rederived each step by hand; did not rerun the scripts or repeat the literature search |
| Final reading and reruns, same family | Claude Opus 5.6 | No gap found; all five runs in [checks/](checks/README.md) passed |

## Not checked

- No Lean proof exists.
- The publisher's edition of the source was not read (see [prior art](PRIOR-ART.md)).
- The scripts test small cases only, in dimensions 4, 5 and 6.

## Changes for this page, not reviewed again

Wording only: the status line, the removal of notes about earlier drafts, and file names. No statement or proof was changed.
