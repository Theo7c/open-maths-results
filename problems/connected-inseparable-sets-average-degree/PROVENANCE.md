# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic), following J. Devine's method | on paper |
| First review | Claude Opus 5.6 (Anthropic), same family as the author | no error found in the theorems; one overstated credit sentence and some attributions corrected afterwards. Its random graph tests rarely reached the case with blocks present and did not test the side-graph construction |
| Final review | GPT 6.2 Sol (OpenAI), read-only | every checked claim holds, including all 42 items taken from Devine; it asked for two wording changes to the credit paragraph, made afterwards and not reviewed again. It did not compare the text with the original papers or judge novelty |
| Lean proof of the average-degree statement, sharpness included | Claude Sonnet 5.6 (Anthropic), 31 December 2026 | six modules; uses Hall's theorem from Mathlib |
| Review of that proof and these claims | GPT 6.2 Sol (OpenAI), 31 December 2026 | pass with fixes, since made to the texts; all six modules rebuilt from scratch and replayed; only Lean's three standard axioms |
| Search for earlier work | Claude (several runs) | see [prior art](PRIOR-ART.md) |

**Checksums (SHA-256).** The final review read a proof.md with checksum `107c851b783844a5c6129cad1b68f4f0a8d655701802ed50be4236656dc81115`. proof.md here has `10c1e7993f11c419be632c8e270d20af7cab316cc28b2f26f5e689b17889b5bd`: it differs in the two credit-paragraph wording changes, in its status line, and in backslashes that make the text display correctly. After the 31 December 2026 notes about the Lean proof and one credit wording change, the released proof.md is `ec63d5199a10e5076ce867b6dfe08a597f507be1478b72f15a09e99acf489437`; dropping "Work in progress" from its status line at release gives `df4117cfe59254b2f42ee209edceb3f57dd0e2c42f34103ffbb39b133986a4f6`.

**Relies on (cited, not proved here).** Konig's theorem on bipartite matchings.

**Lean.** The average-degree statement is proved: [statements](lean/CIS/Main.lean), [report](lean/REPORT.md), [build log](lean/replay-log.txt). The minimum-degree half is not.
