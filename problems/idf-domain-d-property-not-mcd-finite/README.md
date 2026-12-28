# An IDF-domain with the D-property that is not MCD-finite

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The theorem is [Lean-verified](lean/README.md), with a close variant of the ring written here. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

[arXiv:2611.41221v1](https://arxiv.org/abs/2611.41221), Question 6.4: "Is every IDF-domain satisfying the D-property MCD-finite?"

## What is claimed

No. There is a countable domain of characteristic 0 with the D-property and no irreducible elements (so trivially IDF) in which some triple has infinitely many pairwise nonassociate maximal common divisors.

## What is not claimed

The consequence for polynomial rings uses a theorem of Eftekhari and Khorsandi, which the written proof cites. The direction used is proved in Lean.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover

## Background and credit

The question: the authors of arXiv:2611.41221. The link to polynomial rings: Eftekhari and Khorsandi.
