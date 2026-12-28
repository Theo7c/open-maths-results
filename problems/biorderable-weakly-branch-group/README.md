# A biorderable weakly branch group

*Work in progress, 28 December 2026. AI-assisted; AI-reviewed by other model families. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

J. Fariña-Asategui, Merladet Uriguen and Ng, *RFRS branch and weakly branch groups*, [arXiv:2612.40770v1](https://arxiv.org/abs/2612.40770), Question 7: "Does there exist a biorderable branch or weakly branch group?"

## What is claimed

Yes, through the weakly branch case: for every rooted tree in which all vertices of the same level have the same finite number (at least two) of children, there is a countable biorderable weakly branch group of automorphisms.

## What is not claimed

The group is **not finitely generated**; the source does not ask for that. This proof gives no finitely generated example, and our bounded search found none. That no *branch* group is biorderable is due to others (below) and is not claimed.

## Files

- [proof.md](proof.md): full proof
- `checks/`: random test of the order on the first groups of the construction (`python check.py`, 4 seconds).

## Background and credit

The question: the authors above, as a follow-up to a narrower one of Grigorchuk, Kravchenko and Olshanskii ([arXiv:1405.7605](https://arxiv.org/abs/1405.7605), after Remark 3.8), who asked about one group, the Basilica group; the authors above show that it is not biorderable. The branch case: the public repository [Infinilux/xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo) (26 December 2026).
