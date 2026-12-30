# A Jordan curve whose Widom factors stay away from 1

*29 December 2026, updated 30 December 2026. AI-written and AI-reviewed. Both statements under "What is claimed" are proved in Lean 4 (`WidomJulia.claim`, [Lean report](lean/REPORT.md)), which also checks the explicit squared bound of Theorem 2 (`WidomJulia.quadratic`). No human has reviewed it. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

O. Rubin, survey *Chebyshev polynomials in the complex plane and on the real line* (version 2, the edition checked here), [arXiv:2411.14175v2](https://arxiv.org/abs/2411.14175), Problem 5.5: does there exist a Jordan curve E such that liminf W_n(E) > 1? Here W_n(E) is the sup norm on E of the monic Chebyshev polynomial of degree n, divided by Cap(E)^n.

**Note on novelty.** Version 1 of the survey said that such curves were known, deducible from Kamo and Borodin (1994). Version 2 dropped that statement and poses the question as open. The paper of Kamo and Borodin was read (in Russian): it gives only limsup > 1. Xiao and Qiu (2009) was checked and treats degrees d^n only. **The original texts of Stawiska (1996) and Xiao and Qiu (2010) were not read and could already contain the answer**; see [prior art](PRIOR-ART.md).

## What is claimed

Yes. For every c with 0 < |c| <= 0.096 the Julia set of z^2 + c is a Jordan curve with W_n > 1 by a fixed amount, which may depend on c, for every n >= 1. More generally, a connected Julia set of a hyperbolic polynomial of degree at least 2 that is not a circle has inf W_n > 1.

## What is not claimed

Not in Lean: Theorem 1 for an arbitrary continuum, the main-cardioid corollary as its own statement, and the equality W_n = 1 for circles in all degrees. The constant for the quadratic examples is tiny (about 1e-5 above 1 at best) and the general statement gives none. Nothing is said about whether lim W_n exists, about non-hyperbolic parameters, or about Problems 5.1 and 5.2 of the survey.

## Files

- [proof.md](proof.md): the proof
- [lean/](lean/REPORT.md): the Lean proof, with what it does not cover, how to run it and the saved build log
- [reviews/review-gpt-sol.md](reviews/review-gpt-sol.md): the AI review of the Lean statements and both routes
- [checks/widom_numeric.py](checks/widom_numeric.py) and its [output](checks/widom_numeric_output.txt): a numerical sanity check, not a proof. For c = 0.09 and n = 1 to 20, lower estimates of W_n (weighted least squares on points of the Julia set, a lower bound up to rounding) are all at least 1.041. The proved amount there is only 1 + 9.1e-7, so the check is consistent with the theorem but does not test how sharp it is.

## Background and credit

Rubin (the problem). Kamo and Borodin, Moscow Univ. Math. Bull. 1994 (composition identity for Chebyshev polynomials of Julia sets, which gives limsup > 1). Barnsley-Geronimo-Harrington, Stawiska and Xiao-Qiu for results along subsequences of degrees. Beckermann and Stylianopoulos, [arXiv:1606.00553](https://arxiv.org/abs/1606.00553) (the Grunsky-matrix method). Related: Totik's lower bound for sets containing a smooth arc, and Bayraktar, [arXiv:2612.01919](https://arxiv.org/abs/2612.01919), Proposition 7.6.
