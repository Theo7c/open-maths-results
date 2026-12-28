# A biorderable weakly branch group

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The existence theorem, and that the group is neither finitely generated nor branch, are [checked in Lean](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

J. Fariña-Asategui, Merladet Uriguen and Ng, *RFRS branch and weakly branch groups*, [arXiv:2612.40770v1](https://arxiv.org/abs/2612.40770), Question 7: "Does there exist a biorderable branch or weakly branch group?"

## What is claimed

Yes, through the weakly branch case: for every rooted tree in which all vertices of the same level have the same finite number (at least two) of children, there is a countable biorderable weakly branch group of automorphisms.

## What is not claimed

The group is **not finitely generated**; the source does not ask for that. A [later note](../finitely-generated-biorderable-weakly-branch-group/README.md) gives a finitely generated example, by a further construction. That no *branch* group is biorderable is due to others (below) and is not claimed; that our group is not branch is proved directly in the note.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof that the group exists and is neither finitely generated nor branch, with the exact statement and how to check it
- [Independent replay of the Lean proof](https://github.com/Infinilux/xiaoti-kuangzuo/issues/1#issuecomment-8156745013) by the team behind Infinilux/xiaoti-kuangzuo, 28 December 2026: they report that it passed. It was not a full reproduction of our build, and is not a human peer review.
- `checks/`: random test of the order on the first groups of the construction (`python check.py`, usually a few seconds, at most about 40).

## Background and credit

The question: the authors above, as a follow-up to a narrower one of Grigorchuk, Kravchenko and Olshanskii ([arXiv:1405.7605](https://arxiv.org/abs/1405.7605), after Remark 3.8), who asked about one group, the Basilica group. That the Basilica group is not biorderable was already asserted by Bartholdi ([arXiv:math/0204076](https://arxiv.org/abs/math/0204076v5), first posted in 2002, Theorem 2.3(5) of version 5); the authors above prove it from a general obstruction, their Theorem 6. Our construction concerns a different group, countable and not finitely generated. Generic free subgroups of automorphism groups of trees, related to our Lemma 1: Abért ([arXiv:math/0306364](https://arxiv.org/abs/math/0306364)) and Abért–Glasner ([arXiv:0810.1731](https://arxiv.org/abs/0810.1731)). The branch case: the public repository [Infinilux/xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo) (26 December 2026).
