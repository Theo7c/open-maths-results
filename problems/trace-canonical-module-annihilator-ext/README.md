# When is the trace of the canonical module an annihilator of Ext?

*Work in progress, 29 December 2026. AI-written and AI-reviewed. The answers to both parts of the question are [Lean-verified](lean/README.md); the rest of the written proof is not. No human has checked that the Lean statement matches the question. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

H. Dao, T. Kobayashi and R. Takahashi, [arXiv:2005.02263v2](https://arxiv.org/abs/2005.02263) (J. Pure Appl. Algebra 225 (2021) 106655), Question 2.16, for a d-dimensional Cohen–Macaulay local ring R with canonical module ω: "(1) Does there exist an R-module M such that tr ω = ann Ext^{d+1}_R(M,R)? (2) Put h = codim NG(R). Then, does the equality tr ω = ann Ext^{h+1}_R(Tr ω, R) hold?" (All modules are finitely generated.)

## What is claimed

In general no to both, already in dimension 1. The note gives an exact criterion for each equality, and counterexamples that are domains (dimension 2) and normal domains (dimensions 5 and 6).

## What is not claimed

The smallest dimension of a normal counterexample is not determined.

## Files

- [proof.md](proof.md): criteria, examples and computations
- [lean/](lean/README.md): Lean proof that both parts have the answer no, with what it does not cover
- `checks/`: `tor_check.py 40 16` (E2 and E3, over a finite field with 101 elements), `toric_q2.py` (E4, monomials) and `toric_search.py` (the search reported under Computations). E1, E5 and E6 are by hand.

## Background and credit

Dao, Kobayashi and Takahashi; Herzog, Hibi and Stamate (nearly Gorenstein rings). Neighbouring results: Esentepe, [arXiv:2407.19999](https://arxiv.org/abs/2407.19999); [arXiv:2410.12227](https://arxiv.org/abs/2410.12227).
