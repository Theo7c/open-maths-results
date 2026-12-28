# Isomorphic graded algebras have isomorphic Gabriel quivers of truncations

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The theorem is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

D. Dramburg, [arXiv:2609.03288v1](https://arxiv.org/abs/2609.03288), Question 6.5: "Let A. and B. be locally finite and standard graded, over an algebraically closed field k. If A ≅ B as ungraded algebras, do the finite dimensional algebras A/A_+² and B/B_+² have isomorphic Gabriel quivers?"

## What is claimed

Yes.

## What is not claimed

When A_0 is semisimple the answer was already known: Dramburg's Theorem 1.2 gives a graded isomorphism, and Gaddis's Theorem 8 covers path algebras of finite quivers. The part answered here is general A_0. Question 6.6 of the same paper is not answered.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover
- `checks/`: Ext computations in small examples (`python check.py`, 3 seconds).

## Background and credit

Dramburg (question). Related uniqueness results for gradings: Bell and Zhang, Proc. AMS 145 (2017); Gaddis, [arXiv:1712.01650](https://arxiv.org/abs/1712.01650). The question is also listed, without an answer, in a public [lean4human item](https://github.com/lean4human/L4H-20261211-102352-37A1-GabrielQuiversOfGradedTruncations).
