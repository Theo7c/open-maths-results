# Lean-verified counterexamples to Erickson's Delaunay spread conjecture in every dimension d >= 4

*30 December 2026. AI-written and AI-reviewed. The theorems are [Lean-verified](lean/REPORT.md), by a construction that differs from the written proof; [proof.md](proof.md) is a separate AI-reviewed written argument. Not human peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

The *spread* Delta of a finite point set is its largest distance divided by its smallest. J. Erickson proved that in three dimensions the Delaunay triangulation has complexity O(Delta^3), and conjectured ([arXiv:cs/0110030](https://arxiv.org/abs/cs/0110030), section 2.1):

> the Delaunay triangulation of any d-dimensional point set with spread Delta has complexity O(Delta^d)

## What is claimed

**The conjecture is false for every d >= 4.**

- In R^4 there are point sets of arbitrarily large spread Delta with at least 0.03 Delta^5 Delaunay edges.
- In R^d, for each fixed d >= 3, there are sets with at least order Delta^(2d-3) edges, for arbitrarily large Delta. This exceeds Delta^d exactly when d >= 4.
- The examples can be chosen in general position. In R^4 they can also be chosen *dense*, meaning that n points have spread of order n^(1/4); these have at least order n^(5/4) edges.

**Idea of the written proof.** Spread points over many parallel slices of a sphere. Split each slice into two halves, tilt the points of one half by tiny, rapidly growing angles, then push all points outwards by tiny, rapidly growing amounts. Every point of one half then shares an edge with every point of the other half of its slice.

## What is not claimed

- Erickson's theorem in three dimensions is not affected.
- The true maximum in R^4 is not found, and triangles and higher faces are not counted.
- The dense examples have a large hole. Nothing is claimed about sets without one.
- The result contradicts two remarks that Erickson makes without printed proof, on the number of edges in higher dimensions; see the end of [proof.md](proof.md). A specialist should look there first.
- That any of this is new.

## Files

- [proof.md](proof.md): full proof, about two pages
- [lean/](lean/REPORT.md): Lean proof, build script and saved build log
- [checks/](checks/README.md): exact checks of small cases of the written construction in dimensions 4, 5 and 6
