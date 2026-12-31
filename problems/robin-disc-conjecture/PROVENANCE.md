# Provenance

28 December 2026. Updated 30 December 2026. This page covers [disproof.md](disproof.md) and the current Lean package, [lean/](lean/REPORT.md). Earlier packages are kept for [α = 1](lean-alpha1/README.md) and for [Theorems 1 and 2 with C¹ trial functions](lean-theorems-1-2/README.md).

**Status: AI work. No human has checked this.** Novelty is not established and no priority is claimed. The argument, text, script and Lean code were written by an AI model. Theo7c coordinated the research and does not claim human authorship of the proofs.

| Step | By | Result | Limit |
|---|---|---|---|
| Proof, text and script | Claude Opus 5.6 (Anthropic) | - | - |
| Separate derivation | A Gemini model (Google) | same conclusion for α < 0 and 0 < α < α\*, by the same kind of thin triangles | does not cover Theorem 3. The record does not say what the model was shown beforehand |
| Review | A Gemini model (Google) | **holds**. No fault in a proof; two inaccurate remarks outside the proofs and two compressed steps, since corrected | literature search and second variation not checked |
| Second full review, after those corrections | GPT 6.3 Astra (OpenAI), medium effort | every theorem **holds**. It proposed the α = 1 counterexample with u = x, now section 1.1 | did not prove the cited classical theorems; most related papers not opened |
| The range 0 < α < 4π/3 in section 1.1, and small fixes | Claude Opus 5.6 | - | checked only as in the next row |
| Recheck of the passages changed after the GPT review | Claude Sonnet 5.6 (Anthropic) | no mathematical fault; one wording fix, since made | changed passages only; **same model family as the author** |
| Lean proof of the counterexample at α = 1 | Claude Opus 5.6 | compiles; three standard axioms | the formal statement of this first package was not reviewed on its own |
| Lean proof of section 1.1 and Theorems 1 and 2 | Claude (Anthropic), 28 December 2026 | built, and replayed in Lean's kernel; three standard axioms | [partial](lean-theorems-1-2/README.md): C¹ trial functions; Theorem 3 and Corollary 4 not covered |
| Formal statements of that package compared with the note | Gemini Helium (Google), 28 December 2026 | match, with limits | did not look at the proofs or the build |
| Search for earlier work | Claude Opus 5.6 | nothing found that settles the conjecture for any range | bounded; see [RELATED-WORK.md](RELATED-WORK.md) |
| Lean proof over H¹ of section 1.1 and Theorems 1 and 2 | Claude Opus 5.6, 30 December 2026 | 18 modules; disproves both arXiv formulations; Theorem 3 and Corollary 4 not covered |
| Review of that package | GPT 6.2 Sol (OpenAI), 30 December 2026 | pass with fixes, since made to the texts; all 18 modules rebuilt and replayed in Lean's kernel; three standard axioms |
| This folder: public wording | Claude Opus 5.6 | - | **not re-reviewed** |

According to the dispatch log, the Gemini model requested was Gemini 4 Neon.

## What the proof depends on

Cited, not proved here: the Payne-Weinberger inequality (Theorem 3 only) and standard facts on Bessel functions (Theorem 2, in the written argument; Lean proves the comparisons needed for the disproof by a separate power-series argument). The counterexample in section 1.1 needs neither.

## Third-party material

No third-party paper is included. The conjecture is quoted in one sentence from each of its two sources.
