# Level sets of extremal Sobolev functions

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. Not Lean-verified. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

A short counterexample to a published conjecture as it is worded. It is narrow: the most natural case stays open.

**The published conjecture.** S. Juhnke and J. Ratzkin, "A numerical investigation of level sets of extremal Sobolev functions", [Involve 8:5 (2015) 787-799](https://doi.org/10.2140/involve.2015.8.787), [arXiv:1401.2313v1](https://arxiv.org/abs/1401.2313v1), Conjecture 1:

> "Let n ≥ 2 and let Ω ⊂ Rⁿ be a bounded domain with piecewise Lipschitz boundary satisfying a uniform cone condition. Normalize the corresponding (positive) extremal function u_p* so that sup u_p* = 1, and define the associated distribution function μ_p(t) = |{x ∈ Ω : u_p*(x) > t}|. Then within the allowable range of exponents we have the inequality 1 ≤ p < q ⇒ μ_p(t) > μ_q(t) for almost every t ∈ (0,1). If n = 2 the allowable range of exponents is 1 ≤ p < q, and if n ≥ 3 the allowable range of exponents is 1 ≤ p < q < 2n/(n−2)."

Here u_p* minimises ∫|∇u|² / (∫|u|^p)^(2/p) among functions vanishing on the boundary. In words: the larger p is, the more sharply peaked the function should be.

**What is claimed.** The statement is false as posed, in every dimension n ≥ 2. For p = 1 and q = 2 there is a bounded connected Lipschitz domain on which μ₁(t) < μ₂(t) for every t in a whole interval. The domain is a ball joined by a very thin channel to a long slab. [Full proof](proof.md).

**What is not claimed.** The domain is not convex. **The convex case stays open**, and it is the natural one. Other pairs of exponents are not treated, and no explicit channel width is given. Domains made of two nearly separate pieces are a classical source of counterexamples, so an expert may regard this one as routine.

## Files

- [proof.md](proof.md): the proof
- `check.py`: tests the constants (`python check.py`, Python with mpmath, a few seconds). Floating point, not part of the proof.
