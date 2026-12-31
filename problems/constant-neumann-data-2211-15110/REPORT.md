# Row 12, constant Neumann data: Lean report (31 December 2026)

**Outcome.** The disproofs of both conjectures of arXiv:2211.15110v2, read literally, are complete in Lean over `H¹`. The whole note is not: its wider results below stay on paper.

- **PROVED (Lean), Conjecture 1 is false** (`not_conjecture1`, `sector_counterexample`). Sector of radius 1, angle 32/27: `κ₁ = μ₂` in [14.44, 14.5), `u_c` exists for 0 < c < 14.5, the limit from either side exists and is in [0, 8.3), `P²/(2A)` > 8.56. Not a loose-wording effect.
- **PROVED (Lean), Conjecture 2 is false read literally** (`not_conjecture2H`), by the 2 × 1 rectangle. This one does depend on loose wording and follows from the source's own result.
- **COMPUTED.** A separate Bessel/Galerkin calculation at this angle gives `μ₂ ≈ 14.4784` and limit ≈ 2.919, inside the proved bounds.
- **Checks.** Clean build and `leanchecker` replay of all 31 modules passed. Only the three standard axioms; no `sorry` or `native_decide`.

**The note is wider than the Lean.** Not in Lean: every limit value in [0, 9.7] and "no positive constant" (Theorem 1), the equality Corollary, the angle 1.19 (Theorem 2), smooth domains (Theorem 3), and Conjecture 2 with exactly one mirror line (Theorem 4). No error was found in the parts of the written proof used.

**Checked since.** GPT 6.2 Sol (OpenAI) compared `Conjecture1` and `Conjecture2H` with arXiv v2 and rebuilt the package on 31 December 2026. The printed journal article was not seen, and no human has checked the statements.

**Public wording.** The row can claim the two literal disproofs; the note's Theorems 1 to 4 stay on paper.

Exact statements, differences and credit: [lean/REPORT.md](lean/REPORT.md). Log: [lean/replay-log.txt](lean/replay-log.txt).
