# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude Opus 5.6 (Anthropic), `claude-opus-5-6` | 28 December 2026 |
| First review | Claude Opus 5.6 (Anthropic), medium | holds; same model as the author |
| Final review | GPT 6.2 Sol (OpenAI), Codex gpt-6.2-sol, medium, 28 December 2026 | holds with fixes: no mathematical gap in the main results; it asked for changes to Lemma 4, Theorems 1 and 2, Corollary 3 and one remark |
| Changes after the final review | Claude (Anthropic) | listed below |
| Re-check of those changes | GPT 6.2 Sol (OpenAI), Codex gpt-6.2-sol, low, 28 December 2026 | holds with fixes: the four changed arguments and the tree remark hold, and Theorems 1-2 and Corollary 3 still hold as stated. It asked for two wording fixes, since applied (the sentence at the top of proof.md; the tree remark marked as an argument change). A targeted re-check only: it did not re-audit unchanged proofs, verify cited pathwidth results, rerun computations or assess novelty |
| Lean proof | Claude (Anthropic), claude-opus-5-6, 28 December 2026 | complete for Theorems 1 and 2; built in a fresh folder and replayed in Lean's kernel ([log](lean/check.log)) |
| Formal statements compared with the source | Claude Sonnet 5.6 (Anthropic, same family as the author) and Gemini Helium (Google), medium, 28 December 2026 | both: match, for finite non-empty graphs. No human has compared them |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

## Every change to the proof since the final review

All rows below were checked by Claude, the author's family, and then by a targeted cross-family re-check (GPT 6.2 Sol, low), which compared every change since the final review and found they hold. Two wording fixes came after that re-check, at its request: the sentence at the top of the page was replaced, and the tree remark was relabelled as an argument change. "Argument" means that a hypothesis, a reason or an example changed; "wording" means that nothing mathematical did.

| Where | Change | Kind | Origin |
|---|---|---|---|
| Opening conventions | graphs must have nonempty vertex sets, with the reason (the bounds are false for an empty factor) | argument (hypothesis added) | asked for by the reviewer |
| Lemma 4 | k is an integer; otherwise replace it by its floor first | argument (hypothesis made exact) | asked for by the reviewer |
| Theorem 1, proof | a reason was added for the central bag: assign each vertex of W to one bag and take a weighted centroid of the tree | argument (a standard fact explained) | asked for by the reviewer |
| Theorem 1, proof | the earlier reason stays as an alternative: "otherwise orient" became "alternatively, if no such bag existed, orient" | wording | package |
| First remark | S₁ and S₂ are the corners of all diagonals between A and B; an example shows that the corners of the chosen matching alone are not enough. The theorems do not use this remark | argument (a remark corrected, an example added) | asked for by the reviewer; example reworded for the package |
| Status line | replaced | wording | package |
| Top of the page | summary of the two theorems, the question answered, the meaning of the symbols, and a sentence on which standard facts and external results the proofs use (first written as "every step is proved below unless it is marked CITED", replaced at the re-check's request as claiming too much) | wording | package |
| Headings of Lemmas 1–4, Theorems 1 and 2, Corollary 3 | the label "PROVED" removed | wording | package |
| Remark on trees | "connected trees" became "connected trees with at least two vertices each" (the bound min(n₁,n₂) fails for two one-vertex trees); not used by the theorems | argument (hypothesis narrowed) | package |

In `check_lemma.py` only the opening comment changed (it named the wrong lemma and claimed a test of the full bound). The code is identical, compared by syntax tree.

**Program runs.** The author's run tested 2,138,880 separations and the final reviewer's 84,400, with no violation. The packaged copy was run again on 28 December 2026 (40 seconds): 848,880 separations, no violation. The fixed random seed makes the runs overlap, and the count depends on the computer's speed.

**The written proof relies on (cited, not proved there).** The Lean proofs of Theorems 1 and 2 do not rely on these. Theorem 1: only standard facts (König's theorem, submodularity of entropy, a central bag of a tree-decomposition). Theorem 2: also Kinnersley (1992), pathwidth equals vertex separation number; the title and reference were confirmed, the paper itself was not opened. Corollary 3: also Theorem 2 of arXiv:2607.16778v1, a preprint; its statement was read, its proof was not checked.

## Lean

Theorems 1 and 2, and so the published question for finite graphs with at least one vertex, are proved in Lean. The Lean proof was made from an earlier version of the text and is separate from the reviews above, which did not cover it. Corollary 3 and the remarks are not in Lean. See [what is and is not covered](lean/README.md).
