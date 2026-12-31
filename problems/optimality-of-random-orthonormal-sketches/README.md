# Optimality of sketch-and-solve and randomised low-rank approximation

*30 December 2026. AI-written and AI-reviewed. Lean-verified: [(a) and (b)](lean/README.md), and [the exact list of sizes for (c) and the fixed-size statement (d)](lean-c-d/REPORT.md). The dimension-free version of (d) and the separate error formulas are written proofs only. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

E. N. Epperly and R. J. Webber, [arXiv:2605.19096v2](https://arxiv.org/abs/2605.19096), Conjecture 7.1: for any full-rank random embedding, no algorithm using the same sketched data has a smaller worst-case error ratio than (a) sketch-and-solve, (b) the randomised SVD, (c) randomised Nyström approximation in the nuclear norm, with a random orthonormal embedding. The authors also believe that generalised Nyström approximation is *not* worst-case optimal.

## What is claimed

- (a) and (b), the conjectured lower bounds for measurable procedures, are true.
- (c) is false as stated, also if natural-number ranks start at one. For sizes in the source's range (q + 1 < ℓ ≤ r ≤ n for real matrices, q < ℓ ≤ r ≤ n for complex ones) it holds exactly when r = ℓ, or q = 0 and 2r ≤ n.
- (d), the authors' informal belief that generalised Nyström approximation is not worst-case optimal: for each fixed size with q + α < ℓ < r ≤ min(d, n) and ℓ + α < k ≤ d (α = 1 for real, 0 for complex), a method using the same two sketches with full-rank embeddings has a strictly smaller worst-case squared Frobenius error ratio than generalised Nyström with any full-rank embeddings of those sizes. The written proof also gives a dimension-free improvement.

## What is not claimed

It would be wrong to say "Conjecture 7.1 is false": two of its three parts are true. The statement on generalised Nyström is one precise reading of an informal sentence. The improvements are existence results, not recommended algorithms. Algorithms are assumed measurable, so that the expectations are defined; the source says "any algorithm" and does not mention this.

## Files

- [proof.md](proof.md): all four parts
- [lean/](lean/README.md): Lean proof of parts (a) and (b) (and an earlier counterexample to (c) with q = 0)
- [lean-c-d/](lean-c-d/REPORT.md): Lean proof of the exact list for (c) and of the fixed-size statement (d), over the real and complex numbers
- [lean-c-q1/](lean-c-q1/README.md): an earlier Lean counterexample to (c) with q = 1
- [reviews/review-gpt-sol.md](reviews/review-gpt-sol.md): the AI review of the Lean statements
- `checks/`: numerical illustrations with fixed seeds (`python check.py`).

## Background and credit

Epperly and Webber (conjecture and the error formulas used). Optimality among unbiased estimators: Sridhar, Pilanci and Özgür, [arXiv:2006.08160](https://arxiv.org/abs/2006.08160). Projection onto a convex set never hurts: Tropp, Yurtsever, Udell and Cevher, [arXiv:1609.00048](https://arxiv.org/abs/1609.00048).
