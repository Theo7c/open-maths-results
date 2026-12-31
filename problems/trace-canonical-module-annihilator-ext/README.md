# When is the trace of the canonical module an annihilator of Ext?

*31 December 2026. AI-written and AI-reviewed. Lean proves both negative answers in general, Theorems A, B and C, Corollary B1, the stated answers for examples E1 to E6 in explicit ring models, the low-dimensional results and the sharpness of the first two bounds. That these models are the rings named here, and that the definition of a canonical module used in Lean agrees with the usual one, is checked in writing, not in Lean. See [Lean](lean/README.md). No human has checked that the Lean statements match the question. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

H. Dao, T. Kobayashi and R. Takahashi, [arXiv:2005.02263v2](https://arxiv.org/abs/2005.02263) (J. Pure Appl. Algebra 225 (2021) 106655), Question 2.16, for a d-dimensional Cohen–Macaulay local ring R with canonical module ω: "(1) Does there exist an R-module M such that tr ω = ann Ext^{d+1}_R(M,R)? (2) Put h = codim NG(R). Then, does the equality tr ω = ann Ext^{h+1}_R(Tr ω, R) hold?" (All modules are finitely generated.)

## What is claimed

In general no to both, already in dimension 1. The note gives an exact criterion for each equality, and counterexamples that are domains (dimension 2) and normal domains (dimensions 5 and 6).

## What is not claimed

The smallest dimension of a normal counterexample is not determined.

## Files

- [proof.md](proof.md): criteria, examples and computations
- [reviews/review-gpt-sol.md](reviews/review-gpt-sol.md): AI review of the Lean statements and claims
- [lean/](lean/README.md): Lean proof, with what it does not cover; [full report](lean/REPORT.md) and [replay log](lean/replay-log.txt)
- `checks/`: `tor_check.py 40 16` (E2 and E3, over a finite field with 101 elements), `toric_q2.py` (E4, monomials) and `toric_search.py` (the search reported under Computations). E1, E5 and E6 are by hand.

## Background and credit

Dao, Kobayashi and Takahashi: the question; the intersection over all modules (Theorem 2.3, the case j = 1 of the annihilator formula in Theorem A); the agreement at primes of height h; the punctured-spectrum case; and E2's ring, its trace and the positive answer to part (2) there (Remark 2.17(3)). Herzog, Hibi and Stamate: nearly Gorenstein rings.

Trace formulas used in the examples are earlier work:

- E3: the base ring, canonical ideal, first syzygy and its trace are in Lyle and Maitra, [arXiv:2409.04686](https://arxiv.org/abs/2409.04686), Proposition 5.2(1), (4), (5) and Theorem 5.3. Their module L is our Y multiplied by 1/t. They credit Herzog, Kumashiro and Stamate, [arXiv:2106.09404](https://arxiv.org/abs/2106.09404), Theorem 6.4, for the far-flung Gorenstein classification giving the conductor as the canonical trace. The application here, over B[[z]] and for a single module, is a different question from theirs.
- E4: Herzog, Hibi and Stamate, Corollary 3.4 (trace from the Hilbert-Burch entries).
- E5: Herzog, Hibi and Stamate, [arXiv:1612.02723](https://arxiv.org/abs/1612.02723), Proposition 4.1, Theorem 4.2 and Corollary 4.8 (tensor products and Veronese rings); their Theorem 4.15(ii) also gives the E6 trace through Segre products.
- E6: Ficarra, Herzog, Stamate and Trivedi, [arXiv:2212.00393](https://arxiv.org/abs/2212.00393), Theorem 1.1 (the trace of the generic 2 by 4 determinantal ring).

Neighbouring results: Esentepe, [arXiv:2407.19999](https://arxiv.org/abs/2407.19999); [arXiv:2410.12227](https://arxiv.org/abs/2410.12227).
