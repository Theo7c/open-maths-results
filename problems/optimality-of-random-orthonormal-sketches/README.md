# Optimality of sketch-and-solve and randomised low-rank approximation

*Work in progress, 28 December 2026. AI-written and AI-reviewed. [Parts (a) and (b)](lean/README.md) are Lean-verified, and so are two counterexamples to (c) over the complex numbers, one [with q = 0](lean/README.md) and one [with q = 1](lean-c-q1/README.md); the rest is not. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

E. N. Epperly and R. J. Webber, [arXiv:2605.19096v2](https://arxiv.org/abs/2605.19096), Conjecture 7.1: for any full-rank random embedding, no algorithm using the same sketched data has a smaller worst-case error ratio than (a) sketch-and-solve, (b) the randomised SVD, (c) randomised Nyström approximation in the nuclear norm, with a random orthonormal embedding. The authors also believe that generalised Nyström approximation is *not* worst-case optimal.

## What is claimed

(a) and (b) are true as stated. (c) is false as stated; for given sizes n, ℓ, q, r in the source's range (q + 1 < ℓ ≤ r ≤ n for real matrices, q < ℓ ≤ r ≤ n for complex ones) it holds exactly when r = ℓ, or q = 0 and 2r ≤ n. Generalised Nyström approximation is not worst-case optimal: an explicit better method is given within full-rank embeddings.

## What is not claimed

It would be wrong to say "Conjecture 7.1 is false": two of its three parts are true. The statement on generalised Nyström is one precise reading of an informal sentence. The improvements are existence results, not recommended algorithms. Algorithms are assumed measurable, so that the expectations are defined; the source says "any algorithm" and does not mention this.

## Files

- [proof.md](proof.md): all four parts
- [lean/](lean/README.md): Lean proof of parts (a) and (b) and of one counterexample to (c) with q = 0, with what it does not cover
- [lean-c-q1/](lean-c-q1/README.md): Lean proof of a counterexample to (c) with q = 1, with what it does not cover
- `checks/`: numerical illustrations with fixed seeds (`python check.py`).

## Background and credit

Epperly and Webber (conjecture and the error formulas used). Optimality among unbiased estimators: Sridhar, Pilanci and Özgür, [arXiv:2006.08160](https://arxiv.org/abs/2006.08160). Projection onto a convex set never hurts: Tropp, Yurtsever, Udell and Cevher, [arXiv:1609.00048](https://arxiv.org/abs/1609.00048).
