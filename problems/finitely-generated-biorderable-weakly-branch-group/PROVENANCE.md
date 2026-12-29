# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c, who does not claim personal authorship of the arguments.

| Step | By | Result and limits |
|---|---|---|
| Written proof | Claude Opus 5.6 (Anthropic) | - |
| First review | Claude Opus 5.6, a fresh session | sound, no gap found; wording changes only. Same model as the author, so not independent |
| Second review | Gemini Helium (Google) | sound, no gap found; every step derived again, including Lemmas 1 and 4 of the earlier note. It did not check the source's definitions, the check script or novelty |
| Lean proof | Claude Opus 5.6 (Anthropic) | builds with the three standard axioms only; see [lean](lean/README.md) |
| Comparison of the Lean statement with the written theorem | Gemini Helium (Google) | matches; three notes, none of them a fault. It did not run Lean |
| Search for earlier work | Claude Opus 5.6 | see [prior art](PRIOR-ART.md); public web only, with gaps |

All steps in the original table are from 28 December 2026.

**Text changes after review.** For this release only the title, status lines, links, labels and the closing notes of proof.md were changed. No statement or proof step changed.

**Relies on.** Lemmas 1 and 4 of our [earlier note](../biorderable-weakly-branch-group/proof.md) and standard facts (Baire's theorem, free products, the Magnus map). The Lean package proves everything it needs from Mathlib.

## Independence and credit

- The construction grew out of our own earlier example. By our private records, its main idea (a finitely generated subgroup of the inverse limit of the groups U_n, with infinite products of commuting generators) was written down on 28 December 2026 at 15:28 UTC, and the written proof was finished at 16:43 UTC. These records are not public, so readers cannot check the times.
- The team behind [Infinilux/xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo) first wrote to us [at 16:23 UTC that day](https://github.com/Infinilux/xiaoti-kuangzuo/issues/1#issuecomment-8156745013), saying that it was interested in the finitely generated case and open to coordinating. That comment contains no method. We have used only that team's public files and public comments, and received no unpublished material from it.
- There is no joint work and no agreement between that team and us about this case. This note does not speak for that team.
- Its theorem that no branch group is biorderable is credited in the note and not used in the proof. Its [first replay](https://github.com/Infinilux/xiaoti-kuangzuo/issues/1#issuecomment-8156745013) concerned our earlier Lean package only.

**29 December 2026 update.** Infinilux [reported](https://github.com/Infinilux/xiaoti-kuangzuo/issues/1#issuecomment-8170209367) a later combined-module replay of our three-generator package and their own sharp two-generator refinement, explicitly crediting this construction. Our AI reviewer checked their pinned public proof and separately replayed their extension, as documented in [lean/README.md](lean/README.md#external-checks-29-december-2026). These are reciprocal checks of separate work, not joint authorship, and do not establish novelty or human peer review.
