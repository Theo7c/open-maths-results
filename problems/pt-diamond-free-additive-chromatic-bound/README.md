# An additive chromatic bound for {P_t, diamond}-free graphs, for every t

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The main theorem is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

[arXiv:2611.03083v1](https://arxiv.org/abs/2611.03083), Problem 1.4: "For every integer t≥8, does there exist a constant c_t such that every {P_t, diamond}-free graph G satisfies χ(G) ≤ ω(G) + c_t?"

## What is claimed

Yes, for every t ≥ 4. The same holds with P_t replaced by any linear forest.

## What is not claimed

Only existence is shown. The constant is enormous and the best c_t stays open. The stronger bound χ ≤ max{c, ω} is a separate question and is not claimed.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the theorem, with what it does not cover
- `checks/`: small-case check of the lemmas (`python check_lemmas.py 3`).

## Background and credit

The problem: the authors of arXiv:2611.03083. Earlier cases and linear bounds: Randerath; Schiermeyer; Schiermeyer and Randerath (2019); Cameron, Huang and Merkel; Goedgebeur, Huang, Ju and Merkel. Bounded clique number: Gyárfás (1987). [arXiv:2605.08848](https://arxiv.org/abs/2605.08848) asks a related question for diamond-free subclasses of χ-bounded classes.
