# Some point processes more even than random need larger discs to connect (large dimensions only)

*Work in progress, 29 December 2026. AI-written and AI-reviewed. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

B. Błaszczyszyn and D. Yogeshwaran, *Clustering and percolation of point processes*, [arXiv:1112.2227v2](https://arxiv.org/abs/1112.2227v2), concluding remarks:

> Such well-behavedness of the sub-Poisson point processes makes us wonder if it is possible to prove a rephrased conjecture saying that any homogeneous sub-Poisson point process has a smaller critical radius for percolation than the Poisson point process of the same intensity.

Put a ball of radius r round every point of a random set of points. The critical radius is the smallest r at which the balls start to form an unbounded connected cluster. "Sub-Poisson" means, roughly, that the points are spread more evenly than fully random (Poisson) points; the paper's precise meaning is the directionally convex (dcx) order, and that is the order used here.

## What is claimed

**No, in all sufficiently large dimensions.** For every large enough d there is a stationary, isotropic, dcx sub-Poisson process in R^d whose critical radius is strictly larger than that of the Poisson process of the same intensity. It is the determinantal process whose kernel is the Fourier transform of the ball of volume 1. The printed question names no dimension, so the statement it asks for fails as printed.

## What is not claimed

- **Nothing about the plane.** The authors link their question to a conjecture of Benjamini and Stauffer ([arXiv:1104.0762](https://arxiv.org/abs/1104.0762)), which is about the plane. A reader who meant the plane is not answered.
- **No explicit dimension.** "Large enough" is not given as a number, because the cited expansion of the Poisson threshold has no explicit constant.
- The difference between the two radii is not bounded from above. The lower bound proved for it is exponentially small in d.
- The authors only "wonder" about the statement; it is not a firm conjecture.
- That the result is new. **E. O'Reilly's 2019 thesis (UT Austin) was not read**, because the repository refused access. It seems to treat a closely related subject and could contain a related or stronger result. See [prior art](PRIOR-ART.md).

## What it rests on

- M. Dickson and M. Heydenreich, [arXiv:2309.08830](https://arxiv.org/abs/2309.08830) (Combin. Probab. Comput., 2025): the expansion of the Poisson threshold in high dimension. **This is the one deep outside result. Its proof was not checked.** Its statement and hypotheses (Theorem 1.4, Corollary 1.5) were read in both the arXiv and the published version.
- R. Lyons, *Determinantal Probability*, [arXiv:1406.2707](https://arxiv.org/abs/1406.2707): existence, negative association and counting facts for determinantal processes, used as stated.

## Files

- [proof.md](proof.md): statement and proof
- `checks/check.py`, `checks/independent_check.py`: numerical sanity checks for some dimensions from 20 to 140 (`numpy`, `scipy`, `mpmath`). They agree with the estimates, but they are evidence only and not part of the proof. In `check.py` the d = 140 row is at the limit of floating-point accuracy.
