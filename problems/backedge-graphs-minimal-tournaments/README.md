# Forbidding one backedge graph always gives infinitely many minimal tournaments

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Every case except complete and empty B is [Lean-verified](lean/README.md); those two rest on a cited theorem. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

Rundström, Spirkl, Vitorino and Xing, [arXiv:2611.36340v1](https://arxiv.org/abs/2611.36340), Conjecture 6.1: "For any backedge graph B on at least three vertices, the class of minimal tournaments T such that all backedge graphs of T contain B as an induced (ordered) subgraph is infinite."

## What is claimed

The conjecture is true for every ordered graph B on at least three vertices.

## What is not claimed

When B is complete or empty the statement is quoted from an earlier paper, not proved here. The authors also conjecture the same for B forbidden as an *unordered* graph; **that second conjecture stays open** (except for complete and empty B, where order does not matter). No explicit infinite antichain is given.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof for every B that is neither complete nor empty, with what it does not cover
- `checks/`: small-case check of the lemmas (`python check_lemmas.py`).

## Background and credit

The question: the authors above. The complete and empty cases: [arXiv:2609.08658v4](https://arxiv.org/abs/2609.08658), and for small sizes [arXiv:2609.07481](https://arxiv.org/abs/2609.07481).
