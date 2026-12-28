# Uniform witness families in the boundary case d = 2s − 1

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The main theorem is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

Z. Xu, [arXiv:2606.24776v1](https://arxiv.org/abs/2606.24776), "Some remarks": the results there leave "only a very thin problem whether W_{2s-1,s}(n) > binom(n-1,2s-1) can hold for some fixed s≥2 and infinitely many n." (W_{d,s}(n) is the largest size of a family of (d+1)-subsets of [n] in which every member F has an s-subset that is not the trace F ∩ F′ of any other member F′.)

## What is claimed

It cannot: for each fixed s ≥ 2, W_{2s−1,s}(n) = binom(n−1, 2s−1) for all sufficiently large n.

## What is not claimed

No explicit threshold for n is given, and one is needed: for s = 2 the equality fails at n = 7. The original conjecture's range n ≥ 2(d+1) is not claimed, nor the order of the excess in other cases.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover
- `checks/`: small-case check (`python check.py 5`).

## Background and credit

Xu (question and the neighbouring cases); Chao, Xu, Yip and Zhang, [arXiv:2501.13850](https://arxiv.org/abs/2501.13850); [arXiv:2602.17459](https://arxiv.org/abs/2602.17459); Yang and Yu, [arXiv:2508.14334](https://arxiv.org/abs/2508.14334); Frankl and Pach.
