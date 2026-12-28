# {H, K_n − e}-free graphs: near optimal colourable exactly when H is a linear forest without P_9 (n ≥ 4)

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The answer for all forests H_1, which is the published question, is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

Y. Ju and S. Huang, [arXiv:2303.18003v2](https://arxiv.org/abs/2303.18003) (Theoret. Comput. Sci. 993 (2024) 114465), Section 5, Problem 1: "Decide whether the family of (H_1,H_2)-free graphs is near optimal colourable when H_1 is a forest with independent number at least 3 and H_2=K_n-e." Here n ≥ 4, and a class is *near optimal colourable* if χ(G) ≤ max{c, ω(G)} for some constant c. In a later paper (Y. Ju and S. Huang, Discrete Appl. Math. 367 (2025) 1–7, [doi 10.1016/j.dam.2025.01.042](https://doi.org/10.1016/j.dam.2025.01.042)) they settle some cases and restate the rest as Problem 2: linear forests H_1 that are not an induced subgraph of P_5, P_3+P_2 or mP_1+P_2 for any m.

## What is claimed

For n ≥ 4 the family is near optimal colourable if and only if H_1 is a linear forest (a disjoint union of paths) in which every component has at most 8 vertices. For linear forests with a component on at least 9 vertices, the negative half comes from explicit {P_9, diamond}-free graphs with clique number q and chromatic number q+1, for every q ≥ 2; the other negative cases use Erdős's theorem and line graphs.

## What is not claimed

The published problem concerns forests with independence number at least 3. These cases were already settled by Ju and Huang and are included only for completeness: non-forests and forests with independence number at most 2 (2024 paper); forests containing a claw, and induced subgraphs of P_5, P_3+P_2 or mP_1+P_2 (2025 paper, Theorem 3). Some further cases were settled by others (see below). The constants are not computed.

Ju and Huang wrote in the 2024 paper that they believed the problem to be as difficult as the Gyárfás conjecture, a major open problem. The proof here neither assumes nor proves that conjecture. By their own 2025 result every forest with a claw gives the answer no, so only disjoint unions of paths remain, and for those Gyárfás's theorem on graphs with no long induced path is available.

## Files

- [counterexamples-p9.md](counterexamples-p9.md): the negative half
- [linear-forests.md](linear-forests.md): the positive half and the classification
- [lean/](lean/README.md): Lean proof for all forests, with what it does not cover
- `checks/`: builds the graphs G_q for q = 3 and tests them (`python check_tree.py 3 3 struct`, `... path 45`, `... colour 45`).

## Background and credit

The notion, the problem and the claw obstruction, with the same line graphs as used here: Ju and Huang. Earlier cases: Gyárfás (2P_1+P_2), Bharathi and Choudum (P_2+P_3), Geißer (P_5), Char and Karthick (P_5 with n = 5), Goedgebeur, Huang, Ju and Merkel (P_6), Ju and Huang (2025: P_5, P_3+P_2 and mP_1+P_2 for every n), Angeliya, Karthick and Huang (P_2+P_4, [arXiv:2501.02543](https://arxiv.org/abs/2501.02543)), [arXiv:2612.18147](https://arxiv.org/abs/2612.18147), [arXiv:2505.13932](https://arxiv.org/abs/2505.13932). Also used: theorems of Gyárfás and of Erdős. An earlier Lean formalisation of Ju and Huang's own theorems, by [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023/tree/1e0b608323/arxiv/2303.18003), leaves this problem open; [details](lean/README.md#earlier-lean-work-on-the-source-paper).
