# Ritz-value sine bound

**Status:** Three partial results. (1) Lean-verified: k = 3, for every ambient dimension and every m <= 3. (2) For every k, the inequalities for selections whose changes, in index order, change sign at most once: paper-reviewed by AI; the full sum, m = k, is also Lean-verified, and so is the bound for m <= 2 with no sign condition. (3) For every k, the inequality for three selected changes with alternating signs, so with (2) the conjectured inequality for m <= 3 and every k: paper-reviewed by AI, and the bound for m <= 3 and every k is Lean-verified. The full conjecture is open for k >= 4.

The table and the text below it are about the k = 3 result. The second result has its own [note](one-sign-change.md) and [provenance](ONE-SIGN-CHANGE-PROVENANCE.md), and so does the third: [note](three-changes.md), [provenance](THREE-CHANGES-PROVENANCE.md).

| Field | Status |
|---|---|
| Catalogue | [Left to Solve: g-knyazev-argentati-sine](https://lefttosolve.com/p/g-knyazev-argentati-sine) |
| Paper proof | [WIP manuscript](proof.md) |
| Review | AI cross-family review of the core and release wording passed |
| Human peer review | Not done |
| Novelty | Unestablished |
| Lean formalisation | [Complete k = 3 specialization, clean rebuild by the same AI workflow](lean/README.md) |
| Upstream proof PR | None |
| Second result, every k, at most one sign change | [Note](one-sign-change.md), paper-reviewed by AI; [Lean proof of the full sum, m = k](lean-one-sign-change/README.md); [Lean proof for m <= 2](lean-top-two/README.md) |
| Third result, every k, sums of up to three changes | [Note](three-changes.md), paper-reviewed by AI; [Lean proof of the bound for m <= 3, every k](lean-three-changes/README.md), also [with the sharper spread of the original conjecture](lean-three-changes/README.md#the-sharper-spread); [earlier Lean proof for k <= 4](lean-three-changes-k4/README.md) |

First public version: 25 December 2026. Read the [provenance and limitations](../../PROVENANCE.md) before relying on the proof. See [formalisation roadmap](../../LEAN-PLAN.md).

The paper argument was corrected as documented in the provenance; the original status line is historical. The separate Lean proof verifies the exact k = 3 specialization. The literature paragraph and bibliography document the Zhu dissertation check. Current paper-note SHA-256: a927f56ee9050624a8e7e2c84831b1a92082c5547513651c1d98c329d0106066. First release SHA-256: `3095c4f717cc85c492b77fcf03a34f5863712e54b0aa718c41a3ccf23029da99`.
