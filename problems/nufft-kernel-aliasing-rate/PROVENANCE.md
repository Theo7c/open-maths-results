# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Outline of the idea, then proof | Claude Opus 5.6 (Anthropic) | - |
| Line-by-line check | Claude Opus 5.6, the coordinating thread (same model as the author) | no gap found |
| First review | Claude Sonnet 5.6 (same family) | σ = 2: holds after two last-digit rounding fixes and wording changes. Every σ > 1: holds. Read the source PDF |
| Final review | Gemini Helium (Google), a different family | both hold, no required changes. **Could not open the source paper**; saw the conjecture only in search excerpts, and not the numbered displays (13) and (18) |
| Check of the source wording | Claude Opus 5.6 | conjecture, (13) and (18) compared with the paper's LaTeX source and PDF: they match what is proved |
| Exact check of the final proof and the source | Edi (OpenAI assistant; coordinator) | checked the original source, the final proof and exact scope; no mathematical gap found |
| Search for earlier work | Claude | see [prior art](PRIOR-ART.md); public web only |

**Text changes after the final review.** Two clarity edits suggested by that review: a reworded sentence in B2, and g < 0.7828 in place of g < 0.783 in B5. For this public version, status lines, links to working files and one uncertified numerical estimate were removed, and the statement of the conjecture and the trivial case were moved in from a working note. No proof step changed.

**Calculations.** No numerical computation was used to certify the proof. Separate exploratory estimates gave a rate factor about 0.735; no independent numerical test was run or used as evidence. The arithmetic in the proof was done by hand and redone by hand in both reviews.

**Relies on (cited, not proved here).** Schwarz reflection, the Paley–Wiener theorem, Poisson summation, Σ 1/(t+m)² = π²/sin²(πt), and, for general σ only, the Phragmén–Lindelöf maximum principle.

**Lean.** Written by Claude Opus 5.6 on 30 December 2026 ([report](lean/REPORT.md)). It proves the two stated bounds and the resulting disproof by a different construction from proof.md; it does not check proof.md line by line.

**Release review, 30 December 2026.** GPT (OpenAI, gpt-6.2-sol, medium): pass with fixes. It compared the Lean definitions with the paper (arXiv v2), checked both routes, rebuilt and replayed all 12 modules and found only the standard three axioms in the seven audited theorems. Fixes (release wording only) applied and not re-read; no Lean file changed. The journal typeset version remains unchecked.
