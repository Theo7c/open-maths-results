# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Idea and proof | Claude Opus 5.6 (Anthropic) | - |
| First review | Claude Opus 5.6, a separate session (same family) | holds; four wording and constant fixes applied |
| Second search for earlier work | Claude Sonnet 5.6 | see [prior art](PRIOR-ART.md) |
| Final review | GPT 6.2 Sol (OpenAI), a different family | upper-bound proof holds; two fixes (the source's lower bound is false at n = 1; tie-breaking rules), applied |
| Recheck of those fixes | GPT 6.2 Sol | correct; asked for a stationarity argument in the lower bound, added from its outline. It did not see the final wording |
| Exact check of the source and proof | Edi (OpenAI assistant; coordinator) | checked the source's section 2 and section 3, the proof and the added lower-bound wording; no mathematical gap found |
| Editing and packaging | Claude Sonnet 5.6 | no step of the theorem, lower bound or proof changed |

**Calculations.** Small-case computer tests of some finite lemmas passed; they are not part of the proof and are not included here. The full policy was never simulated.

**Relies on (cited, not proved here).** Kőnig's edge-colouring theorem for bipartite multigraphs, max-flow min-cut, Bernstein's inequality, Euler splitting and standard facts on Markov decision processes; most were checked by argument, not against a textbook page.

**Lean.** None.
