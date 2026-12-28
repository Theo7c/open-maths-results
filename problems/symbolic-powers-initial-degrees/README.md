# Initial degrees of symbolic powers

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Lean-verified: [the constant max(1, N−1)](lean-theorem-a/README.md) and [the counterexamples](lean/README.md). One corollary is not in Lean. No human has checked that the formal statements match the questions. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

T. T. Nguyen, [arXiv:2612.31989v1](https://arxiv.org/abs/2612.31989). Question 4.7: "Let I be a graded ideal of S. Is it true that there exists a constant A>0, independent of n, such that α(I^{(n−A)}) < α(I^{(n)}) for all n sufficiently large?" Question 4.6: "Is it true that α(I^{(n−1)}) < α(I^{(n)}) for all n≥1?" (S = k[x_0,…,x_N], k perfect.)

## What is claimed

For nonzero proper graded ideals over a perfect field. Question 4.7: yes, with A = max(1, N−1), for all n ≥ 1. Question 4.6: yes when N ≤ 2; no for every N ≥ 3 in every characteristic p > 0, where the constant N−1 is best possible.

## What is not claimed

**Characteristic 0 is not ours:** Proposition A.3 of the source already answers both questions yes there, so our claimed contribution concerns positive characteristic. One corollary uses Theorem 4.8 of the source.

## Files

- [proof.md](proof.md): both answers
- [lean-theorem-a/](lean-theorem-a/README.md): Lean proof of the answer yes, with the constant max(1, N−1)
- [lean/](lean/README.md): Lean proof of the counterexamples, with what it does not cover
- [lean-question-4-7/](lean-question-4-7/README.md): an earlier and shorter Lean proof of the answer yes to Question 4.7, with a weaker constant
- `checks/`: exact checks over small prime fields (`python check.py formula`, `python check.py alpha 2 2 2 2 4`).

## Background and credit

Nguyen (questions). Characteristic 0: Proposition A.3 of the source, and Eisenbud and Mazur without embedded primes. The local step (Theorem 1) loses D − 1 powers, as the Briançon–Skoda theorem does; that theorem is not itself used.
