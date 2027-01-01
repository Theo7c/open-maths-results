# Earlier and related work (checked 1 January 2027; not exhaustive)

Priority is unverified. This list is what we found, not a proof that nothing else exists.

| Work | What it has | Relation to this note |
| :-- | :-- | :-- |
| Bitmatico, [Zenodo 10.5281/zenodo.25579938](https://doi.org/10.5281/zenodo.25579938) (23 December 2026) | For each fixed j and sufficiently large d: the cross-polytope stability, and for j ≥ 4 the exact values U and U−j. Local classification, three-point obstruction and both kinds of equality construction. | The main prior result. No explicit threshold and no growing j. The eventual fixed-j formula is **not** new here. |
| backlands420, [erdos-1084-near-cross-polytope](https://github.com/backlands420/erdos-1084-near-cross-polytope) | Matrix identity, sphere argument and counting inequality near the cross-polytope. | Earlier source of tools used in §§1, 5 and 6. |
| F. Moreno Ruiz, [2d+3 note](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3) | Exact values at j = 3, d ≥ 10; conjectures the eventual formula for j ≥ 4. | Neighbouring case. |
| J. C. Osorio-Oviedo, [erdos-1084-contact-threshold](https://github.com/osvo/erdos-1084-contact-threshold) (posted 1 January 2027; AI-developed, with Lean) | How many pairs are missing when n ≥ (2+ε)d, and when almost all pairs can touch. | Concurrent and in a different range: it says n = 2d+o(d) lies outside its uniform lower bound, which is where A, B and C are. We read only its statements bearing on this range. |
| J. He, "Spherical codes with 2d+k points", hexagonmath 2612.02972v1 | Optimal spherical codes with 2d+k points for fixed k and large d. | Minimises the largest inner product on a sphere, a different quantity from contact counts. We read the abstract and introduction. |
| I. Balla, [Small codes](https://doi.org/10.1112/blms.13019) | Spectral and local tests for points already on a sphere. | Relevant methods, especially the local test. |
| Unitary polarity graphs: [Tait and Timmons](https://arxiv.org/abs/1601.05058), [Mattheus and Pavese](https://arxiv.org/abs/1710.09131); eigenspace contact graphs: [Hao Chen](https://arxiv.org/abs/1502.02070); Paley's Hadamard construction | Standard ingredients and precedents for C and the sign vectors. | Used or related; no priority is claimed for the ingredients. |

The problem statement was compared with Erdős's 1975 paper as cited in PROOF.md and with the [formal-conjectures file for #1084](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1084.lean), which lists the problem as open.
