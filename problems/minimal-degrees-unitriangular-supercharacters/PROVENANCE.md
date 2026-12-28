# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| First review | Claude (Anthropic), same family | holds; citation and wording fixes applied |
| Final review | GPT 6.2 Sol (OpenAI), medium effort, of an earlier version of proof.md (lab commit 6a5868b), 28 December 2026 | holds, for Conjecture 2.16 and Conjecture 1.3; the second follows from published results without the new bound; André 2004 and André-Nicolás full texts not opened |
| Small-case computation | script written by Claude, run 28 December 2026 | the bound holds for every set partition with p = 2, n <= 7 and p = 3, n <= 6, arc labels 1 only; checks the statement, not the proof |
| Search for earlier work | Claude (several runs) | see [prior art](PRIOR-ART.md) |

**Reviewed commit:** 6a5868b. **Text changes after the final review.** Lemmas 1 and 2, the proof of Theorem A and the Corollary are copied from the reviewed file. The headings, definitions, README and Observation were rewritten and the reviewed file's remarks were left out. A later same-family Claude review checked the rewritten text and asked for corrections, which were then applied; the corrected text was not reviewed again.

**Relies on (cited, not proved here).** The André / André-Nicolás bijection (input C1). For the observation only: Lim's Theorem 2.5 and Lemmas 2.13, 4.1 and 4.3, Marberg's orbit count, Dipper and Guo's degree bound.

**Lean.** None.
