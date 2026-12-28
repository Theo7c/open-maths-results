# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier full answer found in the sources listed.

| Source | What it has |
|---|---|
| [arXiv:2303.18003](https://arxiv.org/abs/2303.18003) | the problem; several cases |
| Y. Ju and S. Huang, Discrete Appl. Math. 367 (2025) 1–7, [doi 10.1016/j.dam.2025.01.042](https://doi.org/10.1016/j.dam.2025.01.042) | read in full. Theorem 3: near optimal colourable if H is an induced subgraph of P_5, P_3+P_2 or mP_1+P_2; not if H contains a claw. Corollary 1: all H on at most 4 vertices. Problem 2 leaves the other linear forests open. All agree with the theorem here |
| [arXiv:2501.02543](https://arxiv.org/abs/2501.02543), Angeliya–Karthick–Huang; per arXiv:2612.18147 published in Discrete Appl. Math. 389 (2026) 308–322 | P_2+P_4 with n = 4: χ ≤ max{6, ω} for ω ≥ 3, and χ = 4 for ω = 4. A special case of the positive half here, with explicit constants that we do not give |
| Cases cited in that paper and in arXiv:2505.13932, originals not read | n = 4: 2P_1+P_2 (Gyárfás 1987), P_2+P_2 (Brause et al. 2019), P_2+P_3 (Bharathi–Choudum 2018 and others), 3P_1+P_2 for ω ≥ 9 (Chudnovsky et al. 2022); n = 5: P_5 (Char–Karthick). All agree with the theorem here |
| [arXiv:2612.18147](https://arxiv.org/abs/2612.18147) | P_1+P_5 and all H on at most 5 vertices; repeats the general question |
| [arXiv:2505.13932](https://arxiv.org/abs/2505.13932) | proves three cases for n = 4 (P_1+2P_2, 2P_1+P_3, 3P_1+P_2); lists (P_7, K_4−e) as open |
| [google-deepmind/formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023/tree/1e0b608323/arxiv/2303.18003) | a Lean formalisation of the source paper's own theorems (read: its README and the statements of its main theorems, and the list of statements in the supporting library). It includes the known case of graphs H with a cycle. It says that Problem 1 is an open problem and does not treat it |

**Not opened or not searched.** The Char–Karthick survey, Discrete Appl. Math. 364 (2025) 99–119 (no free copy); the journal version of the source. Google Scholar, MathSciNet and the full OpenAlex citing lists were not available. GitHub code, repositories and issues were searched for the arXiv number and the main phrase (which also covers earlier Lean versions that name either); two broader phrases were not searched in code.
