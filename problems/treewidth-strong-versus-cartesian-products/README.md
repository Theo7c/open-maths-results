# Treewidth of strong versus Cartesian products

*Package name: `treewidth-strong-versus-cartesian-products`. Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. Both bounds are [Lean-verified](lean/README.md); no human has checked the proof, or that the Lean statement matches the question. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

R. Hickingbotham and D. R. Wood, "Structural properties of graph products", [arXiv:2110.00721v1](https://arxiv.org/abs/2110.00721) (2 October 2021, the only arXiv version), open problems just before the subsection "Direct Product with K₂": "It is also open whether there exist a constant $c>0$ such that $\tw(G \boxtimes H) \leq c \tw(G \CartProd H)$ for all graphs $G$ and $H$." The journal version is J. Graph Theory 109 (2025), 107–136, [doi:10.1002/jgt.23023](https://doi.org/10.1002/jgt.23023).

R. Kaul, "Treewidth of Products of Graphs with High Treewidth", [arXiv:2607.16778v1](https://arxiv.org/abs/2607.16778) (18 July 2026), repeats it as the closing Question 23: "Is $\tw(G\boxtimes H) \in \mathcal{O}(\tw(G\cprod H))$?"

(tw is treewidth, ⊠ the strong product; □, written `\CartProd` and `\cprod` in the sources, the Cartesian product.)

## What is claimed

Yes: tw(G ⊠ H) ≤ 16 tw(G □ H) for all finite graphs G and H with nonempty vertex sets. More precisely, tw(G ⊠ H) ≤ 8 tw(G □ H) + 8.

The same method gives pw(G ⊠ H) ≤ 4 pw(G □ H) for pathwidth.

## What is not claimed

- The constants 16, 8 and 4 are not optimised, and nothing is claimed about the best ones.
- Empty graphs are excluded. With the convention tw(empty graph) = −1 the multiplicative bounds are false when a factor is empty.
- Nothing is claimed about the source's wider question, the treewidth of G ⊠ H up to a constant factor in terms of G and H.
- Corollary 3, pw(G □ H) ≥ ((pw G + 1)(pw H + 1) − 1)/4, depends on Theorem 2 of the preprint arXiv:2607.16778v1. It gives only the order of magnitude: Question 22 of that paper, which asks for the constant 1/2, stays open.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of both bounds, with what it does not cover
- `checks/`: random test of the matching inequality behind Lemma 2 (`python checks/check_lemma.py 40`; the number is the time limit in seconds; Python standard library only). The proof does not use it, and it does not test the theorems.

## Background and credit

Hickingbotham and Wood (question); Kaul, arXiv:2607.16778 (restatement, the lower bounds, and Theorem 2 used in Corollary 3); Neel Kaul, as recorded there (the earlier bound tw(G ⊠ H) ≤ (degen(G)+1)(tw(G □ H)+1) − 1); N. G. Kinnersley, "The vertex separation number of a graph equals its path-width", Inform. Process. Lett. 42 (1992), 345–350, [doi:10.1016/0020-0190(92)90234-M](https://doi.org/10.1016/0020-0190(92)90234-M) (used for pathwidth); König's theorem on matchings and vertex covers. Lemma 4, from balanced separations to treewidth, is a standard argument; for sharper forms see Dvořák and Norin, [arXiv:1408.3869](https://arxiv.org/abs/1408.3869), and Chen, [arXiv:2611.20777](https://arxiv.org/abs/2611.20777).
