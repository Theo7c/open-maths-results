# Functional directional convex hulls of finite sets are semialgebraic for finitely many planes through a line

*Work in progress, 31 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

**Lean-verified for exactly three planes** ([statements and limits](lean/REPORT.md), [replay log](lean/replay-log.txt)): for the union D of three distinct planes through a common line in R^3, the functional D-convex hull of every nonempty finite set is semialgebraic, describable by a finite Boolean combination of polynomial conditions of total degree at most 2. The result for any finite number of planes is a written proof only.

## The published question

C. Meroni and B. Raita, [arXiv:2509.07541v2](https://arxiv.org/abs/2509.07541), Question 1: "Let D = D_2 × R in R^3 be a cone, with D_2 in R^2 a cone of finitely many directions. Given a finite set of points K in R^3, is the D-convex hull of K semialgebraic?" The authors expected a negative answer in general.

## What is claimed

Yes, for every finite number of directions, with the D-convex hull as the source defines it (Definition 5.1, by D-convex functions; often called the functional hull). The hull is {(p, z) : p ∈ P, L(p) ≤ z ≤ U(p)}, where P is a semialgebraic subset of the plane and L, U are polynomials of degree at most 2 on each of finitely many semialgebraic pieces of P. Two directions are Theorem 1.4 of the source; one direction is elementary.

## What is not claimed

Only the *functional* hull is treated, not the lamination hull, and only cones consisting of finitely many planes through a common line. The post [Directional Convexity](https://randomstrasse101.math.ethz.ch/posts/DirectionalConvexity/) (Randomstrasse 101) has a Conjecture 34 that some D-convex hull of a finite set is not semialgebraic. **That conjecture allows any cone and is not refuted here.** The example predicted in the three-plane sentence following Randomstrasse 101 Conjecture 34 cannot occur. The three-plane result also answers in the negative whether lifts over Example 5.3 of the source can give a non-semialgebraic hull (its Question 2), and covers one case of the post's Open Problem 35.

## Files

- [lean/](lean/REPORT.md): Lean proof of the three-plane case only; [replay log](lean/replay-log.txt)
- [three-planes.md](three-planes.md): the case of three planes, including the reduction (Parts B and C) used in general
- [any-number-of-planes.md](any-number-of-planes.md): every finite number of planes
- [reviews/review-gpt-sol.md](reviews/review-gpt-sol.md): AI review of the Lean statements and claims
- [PRIOR-CHECK.md](PRIOR-CHECK.md): search for earlier proofs of the three-plane case
- `checks/`: floating-point illustrations of single steps; not part of the proof (need numpy, numba and sympy).

## Background and credit

Question and the two-direction case: Meroni and Raita. Neighbouring cases: Angulo and García-Gutiérrez, [arXiv:1806.08447](https://arxiv.org/abs/1806.08447) (a plane plus a line). Directional convexity: Matoušek; Matoušek and Plecháč; Franěk and Matoušek. Lamination hulls: Basu et al., [arXiv:2608.07794](https://arxiv.org/abs/2608.07794). A non-semialgebraic rank-one convex hull for a different cone: Zyskind, *A Finite Set with a Nonsemialgebraic Rank-One Convex Hull* (2026, [Hexagon 2612.03925v2](https://hexagonmath.org/2612.03925v2); it gives a higher-dimensional example for the rank-one cone and leaves the three-plane question separate). Z. He's withdrawn deposits of December 2026 (see [prior art](PRIOR-ART.md)) announced a four-point special case of the three-direction result.
