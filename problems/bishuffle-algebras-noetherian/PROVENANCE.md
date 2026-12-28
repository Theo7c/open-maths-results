# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude Opus 5.6 (Anthropic) | written on paper; no computation |
| First review | Claude Opus 5.6 (Anthropic), medium effort, same family as the author | holds: the statement matches Conjecture 3.10 and every lemma was checked. One weak numerical test, no violations; its script was not saved. Not checked: novelty, the original Sergeev and Berele-Regev papers |
| Clarifications | after the first review | notes appended to the proof; no mathematical change. The added notes have no separate recorded review |
| Narrow check | a second Claude Opus 5.6 (effort low by its own reading), same family, 28 December | the five clarifications hold; the cited duality and dimension formula match their use (citations added). Not a full review. Its dimension-formula test (737 shapes, p,q <= 3, no mismatch) was not saved. Berele-Regev original not opened; Sergeev original and Cheng-Wang book not tried |
| Prior-art triage | Claude | see [prior art](PRIOR-ART.md) |
| Final review | GPT Sol (`gpt-6.2-sol`, OpenAI), medium effort, different family | Theorems 1 and 2 hold; no broken step. Lean target right as mathematics, not type-checked. Opened parts of the original Berele-Regev and Sergeev papers. Could not open Correia's note. No novelty search |
| After the final review | wording only, 2026-12-28 20:39Z | the reviewer's four replacements: the groups in the proof idea (and README), clarification 4, the choice of f in Lemma 4, the weights in the Section 6 hand check. Not re-reviewed |

**Status.** Reviewed by AI only (Claude, then GPT Sol). Novelty not established.

**Checksums (SHA-256).** The final review read a proof.md with checksum `3810421841197edd0688399b88285b8324e44646ee848c8c79384cb6a068a292`. proof.md here has `fe3363c57c70aa5d2858c09185988955f8e2a88419f35c0c20e251065c302ab2`: it differs in the four wording changes listed above and in the status line.

**Earlier reviews do not count here.** Gemini and GPT reviewed earlier partial results of this project (A_{1,1} and a wider family). They have not seen this proof, which does not use those results.

**Text.** After the first review, clarifications, a credit section and citation notes were added to [proof.md](proof.md), and internal working references were removed. The argument was not changed. The first review did not read those additions.

**Relies on (cited, not proved here).**
- Super Schur-Weyl duality: Cheng and Wang, arXiv:1001.0074, Theorem 3.3 (after Sergeev and Berele-Regev).
- The dimension formula used in Lemma 3: Molev, arXiv:q-alg/9606008, Corollary 5.2 (Berele-Regev formula).
- Khoroshkin, Lemma 3.9, only for the "equivalently" part of the conjecture.

The author did not read the original papers of Sergeev and of Berele and Regev; the final reviewer reports opening the relevant parts.

**Lean.** None. The [README](README.md) has a hand-written target statement that has not been compiled or type-checked.
