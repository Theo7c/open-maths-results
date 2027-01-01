# Touching balls just above twice the dimension (Erdős #1084, partial)

**A scoped partial result. It does not solve [Erdős problem #1084](https://www.erdosproblems.com/1084).** Written and reviewed by AI only. No human mathematician has checked it, and we make no claim of novelty or priority.

## The question

Place n equal balls in d-dimensional space so that none overlap. How many pairs can touch? In other words: among n points whose distances are all at least 1, what is the largest number of pairs at distance exactly 1? Call it f_d(n). Erdős asked for estimates. Here n is just above 2d and the dimension d is large.

The 2d tips of a regular cross-polytope (the d-dimensional octahedron) of edge 1 give a natural starting shape. With j further points, write

U = 2d(d−1) + jd + j(j−1)/2.

## What is shown

**A. Exact maximum.** For j ≥ 4 and d ≥ 4096(j+2)²:

- f_d(2d+j) = U if d+1 is an odd square,
- f_d(2d+j) = U − j otherwise.

Every best configuration contains exactly one set of 2d points forming a unit-edge cross-polytope (unique as a set of points). The theorem does not say that the whole configuration is unique.

**B. Structure.** Let j ≥ 4, s ≥ j+1, d ≥ 4096s², and suppose 2d+j points at distances at least 1 have at most sd non-touching pairs. Then one sphere of radius 1/√2 holds all but i of the points, with j ≤ i ≤ s−1, and it holds at least d−2(i−j) mutually orthogonal pairs of opposite points. If d ≥ 4096(j+2)² and there are fewer than (j+2)(d−1) non-touching pairs, the points contain a cross-polytope.

**C. The formula stops working.** Take s = 2^e with e ≥ 4, d = (s⁴+s)/2+1 and j = s²+4, which is ⌊√(2d)⌋+4. Then f_d(2d+j) is larger than U, by at least (s⁴−8s³−s²−6s−20)/2. The smallest case is d = 32777, j = 260, with 16198 more touching pairs than U. This happens for arbitrarily large d.

## Limits

- The general problem stays open, including fixed dimension d ≥ 3 with many points.
- A and B apply only for large d: j can be at most about √d/64. C is at j about √(2d). What happens in between is unknown.
- The constant 4096 is what the proof needs, not a best possible value.
- [PROOF.md](PROOF.md) also remarks that C rules out any range j ≤ g(d) with g(d)/√d → ∞. That sentence is **on paper only**, not in Lean.

## Earlier work

The value U or U−j for each **fixed** j and large enough d, with no stated threshold, was already claimed by [Bitmatico (23 December 2026)](https://doi.org/10.5281/zenodo.25579938), including the cross-polytope stability; uniqueness in that regime follows from that proof. What is added here is an explicit threshold that lets j grow with d, the quantified structure theorem, the construction in C, and Lean proofs. See [PRIOR-ART.md](PRIOR-ART.md).

## Check it

- [PROOF.md](PROOF.md): the written argument.
- [lean/REPORT.md](lean/REPORT.md): what Lean proves, and how to build it. The statements to compare with the text are `lean/TA/AuditA.lean` (A), `lean/CONTACT/AuditB.lean` with `theoremB` in `lean/CONTACT/Section5.lean` (B), and `lean/TA/AuditC.lean` (C).
- Reviews: [structure theorem B](reviews/theorem-b-review.md), [theorems A and C](reviews/theorems-a-c-review.md).
- [PROVENANCE.md](PROVENANCE.md): which AI did what.

Research coordinated by [Theo Coates](https://github.com/Theo7c). Text CC BY 4.0, code Apache 2.0.
