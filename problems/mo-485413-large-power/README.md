# Random projection products

**Status:** Full registry statement (iterated limsup) formally verified in Lean; the quantitative rate in the paper note is not formally verified.

| Field | Status |
|---|---|
| Catalogue | [Left to Solve: mo-485413-large-power](https://lefttosolve.com/p/mo-485413-large-power) |
| Paper proof | [WIP manuscript](proof.md) |
| Explicit rate | [Rate note](rate.md): limsup bound of order (1 + log d) d^(-1/2). **Paper-reviewed by AI, not fully Lean-verified**; [provenance](RATE-PROVENANCE.md) |
| Exact order | [Sharp rate note](sharp-rate.md): d F(d) tends to an explicit constant, and F(d) is of order 1/d. **Paper-reviewed by AI, not Lean-verified**; [provenance](SHARP-RATE-PROVENANCE.md) |
| Review | AI cross-family review of the core and release wording passed |
| Human peer review | Not done |
| Novelty | Unestablished |
| Lean formalisation | [Complete exact registry statement, independently rebuilt](lean/README.md) |
| Upstream proof PR | None |

First public version: 25 December 2026. Rate notes added: 26 December 2026. Read the [provenance and limitations](../../PROVENANCE.md) before relying on the proof. See [formalisation roadmap](../../LEAN-PLAN.md).

The paper manuscript is preserved from the first public commit; its original status line is historical. The separate Lean proof verifies the registry limit, not every quantitative assertion in the manuscript. Its paper-proof SHA-256: `8a5d359e86e3e16ef9098e72540d82d9b93abdc08bef0d77589e8b549b8daaf5`.
