# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Proof | Claude (Anthropic) | - |
| Independent review 1 | GPT 6.2 Sol (OpenAI) | holds |
| Independent review 2 | Gemini Helium (Google) | holds |
| Final review of this package | Gemini Helium (Google), 28 December 2026 | holds, no gap, including the added reasons in Sections 0, 1, 2 and 4; recomputed the key identities exactly on small matrices and ran a short `verify.py` test; did not check the cited theorems against the papers |
| Lean proof | Claude (Anthropic), 28 December 2026 | complete for the Theorem and for the Corollary without property (B*); built, and replayed in Lean's kernel |
| Formal statement compared with the paper | Gemini Helium (Google), 28 December 2026 | matches; property (B*) and the 2^n remark are not in Lean |
| Search for earlier work | Claude (several models) | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** After both reviews the status line was replaced. A later check by Claude, the same family as the author, then led to short reasons being added in Sections 0, 1 and 2 and a definition in Section 4. After the final review: three wording notes from that review were adopted (Sections 0 and 3); no proof step changed. The README and the prior-art note were updated on 28 December 2026, after the reviews, to add the Lean proof and the sources that could not be read; these texts were not reviewed again.

**Relies on (cited, not proved here).** Standard facts on principal pivot transforms. The consequences in Section 4 use Stone (1997), Theorem 3.2 of the source and, for property (B*), Theorem 8 of Murthy–Neogy–Thuijsman (1999).

**Lean.** The Theorem is proved in Lean for every n. So is the equivalence of Lipschitzian, nondegenerate INS, (B) and (B0) for every real matrix, with no cited theorem assumed. Property (B*) and the 2^n remark are not, so the full Corollary is not Lean-verified. Two arguments differ from the written proof. See [what is and is not covered](lean/README.md).
