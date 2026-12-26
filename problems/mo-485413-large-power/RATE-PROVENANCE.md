# Provenance of the rate note

26 December 2026. This page covers [rate.md](rate.md) only.

**Status: paper-reviewed by AI; bounds C2 and C3 Lean-verified.** No human mathematician has checked it. Novelty is not established.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof and text | Claude, an AI model made by Anthropic, coordinated by Theo7c | – | – |
| Independent review of the whole argument, the quoted Lean statements and the norm bound | Gemini 4 Neon, an AI model made by Google | Holds with repair: four intermediate constants in Theorem L had been rounded down, and a fifth changed as a result | AI review, not peer review |
| Repair | Claude | The constants were rounded up. No theorem, exponent or final constant changed | arithmetic only |
| Recheck of the numerical constants, and a brute-force check of (S6) for d = 3, 4, 5 | Claude | consistent | floating-point check, not a proof |
| Search for earlier work | Claude | no published explicit rate for F(d) found; the gap bounds follow from a classical formula, as the note says | public sources only; long papers read in part; no journal database searched |

**Text added after the review.** The introduction, the short written proof of (S6), a slightly sharper constant in (S7), and Sections 6 and 7. Sections 3 to 5 are the reviewed text with the constants repaired and small wording changes.

**The five repaired constants.** 1.2533 → 1.2534, 1.4702 → 1.4703, 0.57735 → 0.57736, 0.7351 → 0.7352, 3.296 → 3.2961.

**Lean.** The limit theorem and facts (S1) to (S5) are [verified](lean/README.md). **Update, 26 December 2026:** the final bounds C2 and C3 were afterwards [verified](lean-rate/README.md). C1 is not separately stated in that package. The note itself is unchanged, so its status lines, which say the rate is not verified, predate this.
