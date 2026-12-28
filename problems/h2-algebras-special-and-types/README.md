# Jordan algebras containing H_2(F): a non-special one, and new types

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Both answers are [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

[arXiv:2402.10556v2](https://arxiv.org/abs/2402.10556), end of the last section: "It remains an open question whether there exist H_2-algebras different from algebras of type H_2(A,*) and algebras of bilinear form" and "Is it true that any H_2(F)-algebra is special?" (characteristic not 2).

## What is claimed

The first: yes, such algebras exist, including a special and prime one. The second: no; there is a 15-dimensional H_2-algebra that is not special.

## What is not claimed

Characteristic 2 is excluded, as in the source. The special prime example is prime, not simple. Because it is prime it is not a direct product of algebras of the two known types.

## Files

- [proof.md](proof.md): both answers
- [lean/](lean/README.md): Lean proof of both answers, with what it does not cover
- `checks/`: exact check of the multiplication table and the obstruction (`python verify.py`).

## Background and credit

The questions: the authors of arXiv:2402.10556.
