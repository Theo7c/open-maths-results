# A variety with nilpotent free algebra of rank n that is not locally nilpotent

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The theorem is [Lean-verified](lean/README.md), with a variant of the algebra written here. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

I. Shestakov and V. Bittencourt, *Nonmatrix varieties of nonassociative algebras*, [arXiv:2209.02770v2](https://arxiv.org/abs/2209.02770), Question 4.3: "Let V be a variety of anticommutative algebras such that the free algebra F_V(n) of a given rank n>=2 in V is nilpotent. Is V locally nilpotent?"

## What is claimed

No, for every n ≥ 2 and over every field: an explicit finite-dimensional anticommutative algebra, built from an exterior algebra, generates a counterexample.

## What is not claimed

**Question 4.2 of the same paper (local nilpotency of anticommutative 3-Engel algebras) is not answered** and stays open; the example is not 3-Engel.

## Files

- [proof.md](proof.md): the example and proof, one page
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover
- `checks/`: checks the example for small n and p (`python q43_check.py`).

## Background and credit

Shestakov and Bittencourt (question). Non-nilpotent finite-dimensional anticommutative Engel algebras: Koreshkov and Kharitonov (2001). An exterior-algebra example of a solvable non-nilpotent anticommutative algebra, close in idea to the one here: Kuz'min (1967).
