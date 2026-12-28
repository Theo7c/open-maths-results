# Images of continuous bilinear maps of linearly compact spaces

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The answer to Question 21 and Theorems A and B are [Lean-verified](lean/README.md); Theorem C is not. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

G. M. Bergman, *Continuity of homomorphisms on pro-nilpotent algebras*, Illinois J. Math. 55 (2011) 749–770, [arXiv:1007.0223v3](https://arxiv.org/abs/1007.0223), Question 21: "If A, B and C are linearly compact vector spaces, and f: A×B→C is a bicontinuous bilinear map, must {f(ab) | a∈A, b∈B} be closed in C?"

## What is claimed

Yes over every finite field, no over every infinite field, by a short explicit example. The note also determines exactly when the image is closed for targets of a given size, and answers the motivating question about sets of products in pro-nilpotent algebras.

## What is not claimed

For topologically finitely generated algebras the counterexamples are associative. No counterexample is given for Lie or Jordan algebras; the positive direction covers them. Question 21 is quoted from arXiv v3, and the journal text was not compared.

## Files

- [proof.md](proof.md): Theorems A, B, C and the explicit example
- [lean/](lean/README.md): Lean proof of the answer and of Theorems A and B, with what it does not cover
- `checks/`: a sanity check of the algebra behind the six-generator construction, on random elements in low degree. It is not a proof.

## Background and credit

Bergman (question and the structure of linearly compact spaces). Fields in which infinite polynomial systems behave this way are related to equational compactness (Haley 1976).
