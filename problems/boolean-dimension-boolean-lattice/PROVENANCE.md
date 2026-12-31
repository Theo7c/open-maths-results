# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | method taken from CLV (CCC 2019) |
| First review | Claude (Anthropic), same family as the author | holds; asked for credit and citation fixes, since applied. It did not rerun the check script |
| Final review by a different model family | GPT 6.2 Sol (OpenAI), Codex gpt-6.2-sol, medium, 28 December 2026 | **holds**: a full order-of-magnitude answer. It asked for wording fixes (the explicit oracle bit in §3, adaptivity in Remark (a), the check-result wording, credit phrasing), since applied and listed as row 10 of [CHANGES-SINCE-REVIEW.md](CHANGES-SINCE-REVIEW.md). Novelty of the Boolean-dimension application: unclear (no earlier statement found). It reran the check script. Not checked by it: the 1991 proceedings text, Krajíček's full paper, Nešetřil-Pudlák, Gambosi-Nešetřil-Talamo, wider priority |
| Check script | - | earlier lab run passed (proof.md §8); release rerun passed (28 December 2026, 19:04 UTC; same figures) |
| Search for earlier work | Claude | see [prior art](PRIOR-ART.md); public sources only |

| Lean proof of the figure 0.0126 (`BDIM/Numeric.lean`) | Claude (Anthropic), 31 December 2026 | built and replayed in Lean's kernel |
| Release review of the extended package | GPT 6.2 Sol (OpenAI), 31 December 2026 | pass with fixes: compared the Lean statements, the new ones included, with the source (arXiv v2), rebuilt from an empty folder, only Lean's three standard axioms. The fixes it asked for, mainly wording and links, are applied and were not reviewed again |

The earlier rows cover the written proof and, for Lean, only what existed then.

**Text changes after the freeze.** See [CHANGES-SINCE-REVIEW.md](CHANGES-SINCE-REVIEW.md): wording and omissions only, no change to an argument.

**The written proof relies on (cited, not proved there).** The upper bound ⌈5n/6⌉ (arXiv:2307.16671v2, Theorem 5), used for Θ(n) but not for the lower bound. The Lean proof does not use it: it proves the weaker bound n, which is enough for Θ(n). The lower bound is proved in full in proof.md §7.

**Third-party material.** The B_6 orders used by the check are `orders.in` in the arXiv source of 2307.16671v2 (the lab copy has the same numbers, compared by program). arXiv lists that paper under its non-exclusive distribution licence, so the file is not included; readers take it from the arXiv source.

**Lean.** Theorem 7.1, an upper bound of n orders and the order of magnitude Θ(n) are proved in Lean, by Claude, 28 December 2026: built in a fresh folder and replayed in Lean's kernel ([current log](lean/replay-log.txt)). This came after the reviews above, which did not cover it. Claude Sonnet 5.6 (same family as the author) and Gemini Helium (Google) compared the formal statements with the source; no human has. Lean replaces the partitions of Lemmas 7.3 and 7.4 by a direct count, so it does not check those two lemmas as worded. The figure 0.0126 was added to Lean on 31 December (table above). The bound ⌈5n/6⌉, the communication-complexity statements and the n = 6 computation are not in Lean. No gap was found in the part of section 7 that Lean covers. See [what is and is not covered](lean/README.md).
