# Two questions of Bergman on strong inner inverses

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Theorem 2 (Question 12) is [Lean-verified](lean/README.md). So is Theorem 1, with a different ring from the one written here; Question 11 was answered earlier by others. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

G. M. Bergman, *Strong inner inverses in endomorphism rings of vector spaces*, Publ. Mat. 62 (2018) 253–284, [arXiv:1611.00972](https://arxiv.org/abs/1611.00972). Question 12 asks which subsets of a certain list of relations can hold without the others. Question 11: "If x is an element of a regular ring R, and the image of x in every Pierce stalk R/I has a strong inner inverse, must x have a strong inner inverse in R?"

## What is claimed

**Question 12:** every subset of the relations can hold without the others.

**Question 11 was answered (no) before this note**, by [claim C2110 of yin-math-research](https://github.com/vtejdn/yin-math-research/blob/5372d5b160102561c2f3ee8da614cf7314ed1367/mathematics/claims/Yin_C_A2110_v1.md), posted on 27 December 2026. That example is stronger: its ring is unit-regular. What is given here is only a different construction: a countable regular algebra over any finite field.

## What is not claimed

This note does not claim to be the first answer to Question 11. Its rings for Question 11 are algebras over finite fields and are not claimed to be unit-regular. Whether the answer to Question 12 is new is not known.

## Files

- [proof.md](proof.md): Theorem 2 (Question 12) and Theorem 1 (another construction for Question 11)
- [lean/](lean/README.md): Lean proof of Theorems 1 and 2, with what it does not cover
- `checks/`: exhaustive small-matrix check of Lemmas 1 and 3 (`python check.py`, 4 seconds).

## Background and credit

Both questions, the relations and the suggested shape of the pairs are Bergman's. A counterexample to Question 11, in a unit-regular ring built from complex matrices, was posted in the public repository [yin-math-research](https://github.com/vtejdn/yin-math-research/blob/5372d5b160102561c2f3ee8da614cf7314ed1367/mathematics/claims/Yin_C_A2110_v1.md) on 27 December 2026, before this note. It is the earlier and stronger result. We came across it while preparing this note, after the proof here was written.
