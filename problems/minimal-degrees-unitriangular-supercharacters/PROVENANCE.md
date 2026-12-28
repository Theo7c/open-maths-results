# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| First review | Claude (Anthropic), same family | holds; citation and wording fixes applied |
| Final review | GPT 6.2 Sol (OpenAI), medium effort, of an earlier version of proof.md (lab commit 6a5868b), 28 December 2026 | holds, for Conjecture 2.16 and Conjecture 1.3; the second follows from published results without the new bound; André 2004 and André-Nicolás full texts not opened |
| Small-case computation | script written by Claude, run 28 December 2026 | the bound holds for every set partition with p = 2, n <= 7 and p = 3, n <= 6, arc labels 1 only; checks the statement, not the proof |
| Lean proof | Claude Opus 5.6 (Anthropic), 28 December 2026 | complete for Conjecture 2.16 and the bound on the number of constituents; built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)) |
| Formal statements compared with the source | Claude Sonnet 5.6 (Anthropic, same family as the writer) and Gemini Helium (Google), medium effort, 28 December 2026 | both: match, with notes on wording that were then fixed. No human has compared them |
| Search for earlier work | Claude (several runs) | see [prior art](PRIOR-ART.md) |

**Reviewed commit:** 6a5868b. **Text changes after the final review.** Lemmas 1 and 2, the proof of Theorem A and the Corollary are copied from the reviewed file. The headings, definitions, README and Observation were rewritten and the reviewed file's remarks were left out. A later same-family Claude review checked the rewritten text and asked for corrections, which were then applied; the corrected text was not reviewed again. After the Lean proof was finished, only the status line of proof.md changed (SHA-256 before: `2dad9a4f0aa75d6f0087ac24c8fb7d334f47d36fb420c6c1d8760fe350057072`; now: `f292e5dbdb67c4cf72dcfce345625a974a0f75a1158ccf50d41b64c63273c6cd`).

**The written proof relies on (cited, not proved here).** The André / André-Nicolás bijection (input C1). The Lean proof does not use it. For the observation only: Lim's Theorem 2.5 and Lemmas 2.13, 4.1 and 4.3, Marberg's orbit count, Dipper and Guo's degree bound.

**Lean.** Conjecture 2.16 and the bound on the number of constituents are proved in Lean, partly by a different route from the written proof. The Lean proof was finished after the reviews above, which did not cover it. The Observation (Conjecture 1.3) is not in Lean. See [what is and is not covered](lean/README.md).
