# Random projection products

**Status:** Full registry statement (iterated limsup) formally verified in Lean, and so is an explicit rate of order (1 + log d) d^(-1/2). So is the exact order 1/d, with its constant, and the upper bound C/d for all powers at once. The exponent-1/4 rate in the first paper note is not formally verified.

| Field | Status |
|---|---|
| Catalogue | [Left to Solve: mo-485413-large-power](https://lefttosolve.com/p/mo-485413-large-power) |
| Paper proof | [WIP manuscript](proof.md) |
| Explicit rate | [Rate note](rate.md): limsup bound of order (1 + log d) d^(-1/2). **[Lean-verified](lean-rate/README.md)** (bounds C2 and C3), paper-reviewed by AI; [provenance](RATE-PROVENANCE.md) |
| Exact order | [Sharp rate note](sharp-rate.md): d F(d) tends to an explicit constant, and F(d) is of order 1/d. **[Lean-verified](lean-sharp-rate/README.md)** (Theorem 1 and the Corollary), paper-reviewed by AI; [provenance](SHARP-RATE-PROVENANCE.md) |
| All powers together | [Uniform-in-the-power note](uniform-power.md): the failure probability tends to 0 uniformly over s >= 2. Paper only, reviewed by AI, **not Lean-verified**; [provenance](UNIFORM-POWER-PROVENANCE.md) |
| All powers at once, with a rate | [Simultaneous power rate note](uniform-power-rate.md): with probability at least 1 - C/d the same sample satisfies the inequality for every s >= 2; no explicit C. **[Upper bound Lean-verified](lean-uniform-power-rate/README.md)** for every d >= 1, with a different argument for section 7; AI review only; [provenance](UNIFORM-POWER-RATE-PROVENANCE.md) |
| Review | AI cross-family review of the core and release wording passed |
| Human peer review | Not done |
| Novelty | Unestablished |
| Lean formalisation | [Complete exact registry statement, clean rebuild by the same AI workflow](lean/README.md) |
| Upstream proof PR | None by us. Independent proofs by other authors were merged into the registry: @pankajarm ([PR 375137](https://github.com/lefttosolve2/open-math-agents/pull/375137)) and @mjkang-estrella ([PR 373732](https://github.com/lefttosolve2/open-math-agents/pull/373732)) |

First public version: 25 December 2026. Rate notes added: 26 December 2026. Simultaneous power rate note added: 27 December 2026. Read the [provenance and limitations](../../PROVENANCE.md) before relying on the proof. See [formalisation roadmap](../../LEAN-PLAN.md).

The paper manuscript is preserved from the first public commit; its original status line is historical. The separate Lean proof verifies the registry limit, not every quantitative assertion in the manuscript. Its paper-proof SHA-256: `8a5d359e86e3e16ef9098e72540d82d9b93abdc08bef0d77589e8b549b8daaf5`.
