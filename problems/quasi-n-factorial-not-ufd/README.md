# Quasi-n-factorial atomic domains that are not unique factorisation domains

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The theorem is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

S. Chapman and J. Coykendall, *On the axioms for a unique factorization domain*, [arXiv:2507.05188v2](https://arxiv.org/abs/2507.05188), closing Open Problem: "Does there exist an atomic integral domain that is quasi-n-factorial for some n >= 2 but not factorial?" Also [arXiv:2610.40688v1](https://arxiv.org/abs/2610.40688), Question 5.1: "Must every atomic quasi-2-factorial integral domain be length-factorial, or equivalently a unique factorization domain?" Quasi-n-factorial means: whenever two products of n atoms are equal, the atoms agree up to order and associates.

## What is claimed

Yes. For every N ≥ 2 there is an integrally closed bounded factorisation domain that is quasi-n-factorial for all n with 2 ≤ n ≤ N and is not a unique factorisation domain. So Question 5.1 has answer no.

## What is not claimed

One domain for all n at once is not claimed, and is impossible (Coykendall and Smith): the example depends on N. The domains built here all contain a countable field. Whether an example can be Noetherian, Krull or Dedekind stays open.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover
- `checks/`: finite check in low degrees: `python check.py none` and `python check.py atom` should report 0 collisions; the control case, `python check.py bad`, should report some. About 15 seconds each.

## Background and credit

Chapman and Coykendall; Coykendall and Smith (2011) for the theorem that length-factorial domains are unique factorisation domains. Splitting an atom into two new ones has precedents, for example in work on computable unique factorisation domains (Notre Dame J. Formal Logic 59).
