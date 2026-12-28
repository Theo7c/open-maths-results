# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | method taken from CLV (CCC 2019) |
| First review | Claude (Anthropic), same family as the author | holds; asked for credit and citation fixes, since applied. It did not rerun the check script |
| Final review by a different model family | GPT 6.2 Sol (OpenAI), Codex gpt-6.2-sol, medium, 28 December 2026 | **holds**: a full order-of-magnitude answer. It asked for wording fixes (the explicit oracle bit in §3, adaptivity in Remark (a), the check-result wording, credit phrasing), since applied and listed as row 10 of [CHANGES-SINCE-REVIEW.md](CHANGES-SINCE-REVIEW.md). Novelty of the Boolean-dimension application: unclear (no earlier statement found). It reran the check script. Not checked by it: the 1991 proceedings text, Krajíček's full paper, Nešetřil-Pudlák, Gambosi-Nešetřil-Talamo, wider priority |
| Check script | - | earlier lab run passed (proof.md §8); release rerun passed (28 December 2026, 19:04 UTC; same figures) |
| Search for earlier work | Claude | see [prior art](PRIOR-ART.md); public sources only |

**Text changes after the freeze.** See [CHANGES-SINCE-REVIEW.md](CHANGES-SINCE-REVIEW.md): wording and omissions only, no change to an argument.

**Relies on (cited, not proved here).** The upper bound ⌈5n/6⌉ (arXiv:2307.16671v2, Theorem 5), needed for Θ(n) but not for the lower bound. The lower bound is proved in full in proof.md §7.

**Third-party material.** The B_6 orders used by the check are `orders.in` in the arXiv source of 2307.16671v2 (the lab copy has the same numbers, compared by program). arXiv lists that paper under its non-exclusive distribution licence, so the file is not included; readers take it from the arXiv source.

**Lean.** No formal proof is claimed or published here. On 28 December 2026 Claude (claude-opus-5-6) wrote a private Lean 4 draft of the lower bound of Theorem 7.1, a weaker upper bound (n orders, not the cited ⌈5n/6⌉) and the order of magnitude Θ(n). It compiled in a fresh build, with only Lean's standard axioms. The independent check that its formal statements match the published question was not completed, so the draft is not counted as evidence. It is not included in this folder, and this note is a paper proof only.
