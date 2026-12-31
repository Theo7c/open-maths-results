# Partial answer: average degree 2k-3 forces a connected (<k)-inseparable set (the minimum-degree half stays open)

*31 December 2026. AI-written and AI-reviewed. The average-degree half is [proved in Lean](lean/REPORT.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

J. Carmesin, R. Diestel, M. Hamann and F. Hundertmark, *k-Blocks: a connectivity invariant for graphs*, arXiv 1305.4557v4, Problem 1, asks (paraphrased here) whether every minimum-degree or average-degree threshold that guarantees a k-block also guarantees a connected (<k)-inseparable set.

J. Devine, *A sharp edge bound for graphs without k-blocks*, arXiv 2612.22879v1, Problem 7.2, restates it for k >= 3, asking for a (<k)-inseparable set of at least k vertices that induces a connected subgraph. He notes that his proof of the sharp average-degree bound 2k-3 for k-blocks does not give this connected form.

## What is claimed (partial result)

**Yes for average degree.** For every k >= 3, every non-empty graph of average degree at least 2k-3 has a (<k)-inseparable set of at least k vertices inducing a connected subgraph. Since 2k-3 is the best possible average degree for forcing a k-block at all, this covers every average-degree bound that forces a k-block.

## What is not claimed

- **The minimum-degree half of the question is not answered in general** (see [prior art](PRIOR-ART.md) for public small cases).
- A connected inseparable set is weaker than a connected k-block (a maximal inseparable set). Nothing is claimed about connected k-blocks.
- That the result is new.

## Credit

- **Most of the method is J. Devine's** (arXiv 2612.22879v1, a preprint): the half-graph, replacement, side-graph and counting arguments. Each borrowed item is tagged with its number and label in [proof.md](proof.md) and proved there in full, so the result does not depend on the preprint being correct.
- The public repository blakestone-x/math (note dated 24 December 2026) claimed earlier that minimum degree 2k-3 forces a connected k-block. That statement is **not** implied by the result here, which gives only a connected inseparable set. Their proof was not checked.
- The question and the notion of k-block are Carmesin, Diestel, Hamann and Hundertmark's. The only outside theorem the written proof uses is Konig's; the Lean proof uses Hall's theorem from Mathlib there.

## Files

- [proof.md](proof.md): statement and proof
- [lean/](lean/REPORT.md): Lean proof of the average-degree statement
- [reviews/review-gpt-sol.md](reviews/review-gpt-sol.md): AI review of the Lean statements and claims

No computation is part of the proof. A reviewer's small computer tests found no violation but rarely reached the difficult case; they were not saved.
