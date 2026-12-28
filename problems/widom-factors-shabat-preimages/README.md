# Widom factors of Shabat polynomial preimages tend to 2

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0.*

## The published question

Christiansen, Eichinger and Rubin, [arXiv:2312.12992](https://arxiv.org/abs/2312.12992), section 7, Conjecture 1: "Let P be a monic Shabat polynomial with critical values in {-2,2} and consider the preimage E_P := P^{-1}([-2,2]). Then lim_{n->inf} W_{n,inf}(E_P) = 2." Here W_n(E) is the sup norm on E of the monic Chebyshev polynomial of degree n, divided by Cap(E)^n. The journal version (Constr. Approx. 62, 2025) states it as Conjecture 7.1 with a general segment.

## What is claimed

The conjecture is true. The same proof covers every monic polynomial whose critical values all lie in [-2,2].

## What is not claimed

No rate of convergence and no asymptotics of the Chebyshev polynomials themselves. Nothing is claimed about general sets with the S-property (section 6 of the proof is only a heuristic).

## Main weakness: an unread chapter

G. Alpan, "Lower Bounds for Extremal Polynomials" (2026), [doi 10.1007/978-3-031-93279-3_18](https://doi.org/10.1007/978-3-031-93279-3_18), **was not read. It could contain an earlier proof of the lower bound**, which is one half of the result. The proof here does not use it. Other papers known only through quotations are listed in [prior art](PRIOR-ART.md).

## Files

- [proof.md](proof.md): the proof. There is no code; no numerical check is part of it.

## Background and credit

Christiansen, Eichinger and Rubin posed the conjecture and proved it for intervals, symmetric stars and connected quadratic preimages. Weaker bounds that already cover trees: Totik (2014), liminf > 1, and Totik and Varga (2015), bounded Widom factors. The integral formula in section 3.3 is that of Kovari and Pommerenke. H. Widom's 1969 work (Adv. Math. 3, 127-232) is a foundation of the subject for systems of curves and arcs: it treats disjoint smooth curves and arcs, conjectures that arcs double the constant (section 11, page 205) and proves an upper bound for them (Theorem 11.4; the factor is 2 for a single arc with weight 1) and the weighted asymptotics for real intervals (Theorem 11.5). Through rotational symmetry, those two theorems already give the limit 2 for the stars {z : z^m in [c-2,c+2]}, |c| <= 2, some of them Shabat cases (see [prior art](PRIOR-ART.md)). So the claim is not new for that family.
