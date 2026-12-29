# A finitely generated biorderable weakly branch group

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The theorem below is [checked in Lean](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## What is claimed

On every rooted tree in which all vertices of the same level have the same finite number (at least two) of children, there are **three automorphisms that generate a biorderable weakly branch group**. So a finitely generated biorderable weakly branch group exists.

## How this relates to the published question

J. Fariña-Asategui, Merladet Uriguen and Ng, *RFRS branch and weakly branch groups*, [arXiv:2612.40770v1](https://arxiv.org/abs/2612.40770v1), Question 7, ask: "Does there exist a biorderable branch or weakly branch group?" Our [earlier note](../biorderable-weakly-branch-group/README.md) already answers that question as worded, with a countable group that is not finitely generated. **The source does not ask for finite generation.** That is our own strengthening, not a further question from the paper.

## What is not claimed

- That three generators are needed, or that this particular group has rank two. A separate two-generator refinement by Infinilux is described below.
- Anything new about *branch* groups. That no branch group is biorderable is the result of [Infinilux/xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo), not ours, not checked by us and not used here.
- Explicit formulas for all three generators, a finite presentation or a self-similar example. The construction uses a Baire category argument.
- That the result is new, or that a human mathematician has checked it.

## Files

- [proof.md](proof.md): written proof. It uses Lemmas 1 and 4 of the [earlier note](../biorderable-weakly-branch-group/proof.md)
- [lean/](lean/README.md): complete Lean package, with the exact statement and how to check it
- `checks/`: random test of two steps of the written proof (`python check.py`, usually a few seconds). Not part of the proof

## Background and credit

The question is due to the authors above, as a follow-up to a narrower one of Grigorchuk, Kravchenko and Olshanskii ([arXiv:1405.7605](https://arxiv.org/abs/1405.7605), after Remark 3.8). The branch case is due to [Infinilux/xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo) (26 December 2026). The same team [replayed the Lean proof of our earlier, not finitely generated example](https://github.com/Infinilux/xiaoti-kuangzuo/issues/1#issuecomment-8156745013) and reported that it passed. That first check concerned only the earlier package. Related constructions and earlier work are listed in [prior art](PRIOR-ART.md).

### Update, 29 December 2026

Infinilux [reported a separate sharp refinement](https://github.com/Infinilux/xiaoti-kuangzuo/issues/1#issuecomment-8170209367) building on this three-generator construction: on every tree in the theorem, two generators suffice and one is impossible. Their [written proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/c19352374488ee7e90645a31ea6f9bef22e6a786/adjacent-math/rfrs-branch-groups/two-generators/TwoGenerators.md) and [Lean proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/c19352374488ee7e90645a31ea6f9bef22e6a786/adjacent-math/rfrs-branch-groups/two-generators/lean/TwoGen.lean) are theirs, not a new theorem of this project. They also report an independent combined-module Lean kernel replay of our three-generator package at commit `144873d`, not a separate-file Lake build. An AI-assisted check on our side found no gap in their written argument and compiled and kernel-replayed their extension and a statement check; see the [verification details](lean/README.md#external-checks-29-december-2026). No human review or novelty finding is claimed.
