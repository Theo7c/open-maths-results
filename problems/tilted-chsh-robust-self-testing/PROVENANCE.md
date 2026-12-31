# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof and programs | Claude (Anthropic) | - |
| Independent review | Gemini Helium (Google) | holds |
| Check of novelty and of the claim's wording | GPT 6.2 Sol (OpenAI), 28 December 2026 | no earlier proof within the sources searched; the proof was read for sanity only, not recomputed |
| Full rerun of the supplied programs | Claude (Anthropic), 28 December 2026 | a second computer, Python 3.14.4, numpy 2.5.5, mpmath 1.4.1: every piece finished with nothing left over; 1,297,338 boxes, and logs identical to the supplied ones apart from running times. Same programs, so this is a reproduction, not a second implementation |
| Separate check of the formula in the programs | Claude (Anthropic), 28 December 2026 | `check_formula.py` rebuilds the operator from the channel definitions in arXiv:1902.00870v4 with 60 digits; at 1,500 random points the value lay inside the programs' enclosure every time. This is a sample, not a proof |
| Lean proof of the operator inequality | Claude Opus 5.6 (Anthropic), 28 December 2026 | all α in [0, 2) and all angles; all 157 files built from an empty folder and replayed in Lean's kernel |
| Lean statement compared with the source | GPT 6.3 Astra (OpenAI) and Claude (the author of the Lean code), 29 December 2026 | every definition, the constants and the ranges match the operator inequality in the source; neither formalised the step from it to Conjecture 1. GPT did not run Lean or check the proof |
| Lean proof of the step to Conjecture 1 | Claude (Anthropic), 30 December 2026 | 162 modules; compiled from an empty folder and replayed in Lean's kernel |
| Review of the full Lean proof, statements compared with the source | GPT 6.2 Sol (OpenAI), 30 December 2026 | pass with fixes, since made to the texts; all 162 modules compiled from scratch and replayed one by one (in two runs, after a time limit); main theorems use only Lean's three standard axioms |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line was added. In `check_logs.py` the log file names were corrected to match the supplied files. `killscan.py`, which two of the self-tests need, had been left out and was added; one line of `audit.py` was changed so that it runs with current numpy; `check_formula.py` is new. The programs that make up the proof were not changed.

**Relies on (cited, not proved here).** The written proof relies on Section III of the source and on the interval arithmetic library. The Lean proof of Conjecture 1 relies on neither.

**Lean.** Conjecture 1 is proved in Lean. See [what is and is not covered](lean/REPORT.md).
