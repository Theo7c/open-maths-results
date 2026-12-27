# What was checked (27 December 2026, UTC)
| Check | Result | Limit |
|---|---|---|
| AIM's pinned Linux Comparator, one local machine | all 19 accepted, exit 0, only propext, Classical.choice, Quot.sound; 20.5 min | run through a local one-thread wrapper, on a package with the same proof files plus a Solution.lean not included here; AIM's CI has not run it |
| Rebuild on a fresh Azure folder, 22:15:26 to 22:28:11 | all 19 matched with our script; same three axioms; 9 package revisions enforced | Comparator not run there (sandbox refused; no setting changed); prebuilt Mathlib cache; earlier script, not this build.sh |
| This folder's build.sh | 23:10:43 to 23:18:11: all 19 matched, only the three standard axioms, exit 0 (output: records/replay-build.out) | local machine, existing prebuilt dependencies; only text files and their checksums changed after this logged run |
| AI reviews | no serious mathematical fault reported; text, script and wording fixes were requested and made; the unmodified AIM CI run Gemini asked for is still outstanding | listed below; the last edits are not re-reviewed; no human review |

## Who reviewed it
Every reviewer was an AI model that read the sources and saved logs. None ran Lean, and no human has reviewed any part.

| Reviewer | What it covered | Limits |
|---|---|---|
| OpenAI GPT | the specification; the fixed definitions and 19 statements; an earlier text of the hand proof (not included here); the foundations, isospectral and nonreal-zero files; then the complete proof sources and statement match | did not rederive every lemma or numerical bound |
| OpenAI GPT Astra | a companion submission package (statements, pins, recorded evidence, wording); a fault-finding review of this folder | the package review did not re-review the proof |
| Google Gemini | the specification and its fixes; the fixed definitions and statements; the kernels, assembly, bridge, s5-s6, s7-s8, s9 and final files | its last requested fixes (final file and check scripts) were not rechecked by Gemini |
| Google Gemini 4 Neon | the companion submission package (statements, pins, logs, wording) | did not re-review the proof |
| Claude Opus 5.6 | a fault-finding review of this folder: definitions, statements, match to the question, top-level proof chain, evidence | **not independent: the same model family wrote the proof**; section proofs not read line by line |

GPT and GPT Astra are one model family, as are Gemini and Gemini 4 Neon. Neither family wrote the proof. The fault-finding reviews read an earlier version of this folder; the text and build-script edits made after them, including this table, are not re-reviewed. The Lean files did not change. The review reports are not included here.

**Missing against AIM's protocol:** NUMERICAL_TARGETS.md was not written before the proofs; no reuse and attribution review; before-proof reviews did not cover a numerical targets file; two final referees not met for the final package.

records/CHECK-optiplex.out is an earlier run of our development script, not of build.sh.

Some file headers still say "private", "draft" or "NOT CERTIFIED". They are left unchanged so the files match what was checked.
