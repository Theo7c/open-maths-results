# A nonelementary inclusive variety of bands

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The theorem is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

Problem 6.7 (G. Mashevitzky) in *Lyapin's Notebook*, [arXiv:2604.04763v1](https://arxiv.org/abs/2604.04763): "Does there exist a nonelementary inclusive variety of idempotent semigroups?"

## What is claimed

Yes. An explicit class of bands, defined by one inclusion with an infinite right-hand side, is not axiomatisable in first-order logic.

## What is not claimed

The class is defined by two inclusions: the band law and one with an infinite right-hand side. It is not claimed that a single inclusion does this among all semigroups. The definitions follow Mashevitzky, Algebra Universalis 86:14 (2025).

## Files

- [proof.md](proof.md): construction and proof
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover
- `checks/`: finite check of the construction for small n (`python check.py 1`, 12 seconds).

## Background and credit

G. Mashevitzky (problem and theory of inclusive varieties).
