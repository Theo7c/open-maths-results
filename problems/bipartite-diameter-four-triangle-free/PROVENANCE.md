# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude Opus 5.6 (Anthropic) | - |
| First review | Claude Opus 5.6 (Anthropic), on an earlier revision | holds; minor wording and credit fixes. Same model as the author |
| Final review | GPT 6.2 Sol (OpenAI), medium effort, on the revision named "the text the final review read" below | holds with fixes: no mathematical gap; it asked for scope and attribution fixes |
| Wording check of the later changes | GPT 6.2 Sol (OpenAI), medium effort | supports the mathematical edits; no change to the theorem proofs; asked for two wording fixes about earlier work |
| Check of those two fixes | Claude Sonnet 5.6 (Anthropic) | holds after two more wording fixes, which are included here |
| Computer check | `checks/check.py`, run 28 December 2026, 15:54 UTC (Python 3.12, 26 seconds) | 13,238 random pairs (H,G) with G on 3 to 7 vertices: no violation of Theorem 1; 10,528 random tests of the ordering step: no violation; the four diameter-5 controls violate the inequality, as they should. A sanity test, not part of the proof |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** The definitions, Theorem 1, Lemma 2 and their proofs, and the proof of Theorem 3, are word for word the text the final review read (compared by program). Everything else that changed:

1. Theorem 3, statement: "(hence connected)" became "(distance between components is infinite, so H is connected; H = K_1 is trivial)".
2. A section "Scope and credit" was added: copies need not be induced; the step from homomorphisms to copies in more detail; credits; where the diameter is used.
3. One sentence of that section was wrong when first added and is corrected here: it said that the best split is unbalanced whenever p ≠ q. It may be, but for K_{1,2} and K_{1,3} it is balanced. No result used it.
4. For this package: the title block was rewritten and a short plan added; the credits now name B. Stone's note, the radius-2 case in the source and the known small-tree cases; the survey's Conjecture 6.1 is described as a different statement; a numerical example by the final reviewer (diameter 5, factor about 502) was left out because it was not re-run; accents were added to names.
5. `check.py`: the diameter-5 control now fails unless the ratio is above 1. One line changed.

6. After the wording check: two passages of [prior art](PRIOR-ART.md) about Sidorenko's theorem were corrected and narrowed, and a remark in proof.md now says that the diameter-5 example needs "sufficiently many leaves". Only Claude, the same family as the author, checked these last changes.

**Relies on (cited, not proved here).** Nothing for the theorems: the proof uses only the chain rule for entropy and Gibbs' inequality. The remarks that the statement fails for diameter 5 and for r ≥ 4 are cited.

**Lean.** None yet. The target would be Theorems 1 and 3 exactly as stated in [proof.md](proof.md): finite graphs, finite entropy sums and one simple limit.
