# Prior art

29 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No proof, claim or disproof for general traffic found, and no general-traffic exponent below 2 holding uniformly in the load.

| Source | What it has, and why it is not an answer |
|---|---|
| Shah, Tsitsiklis, Zhong (2011), the source (read in full) | States the question. Records n²/(1−ρ) for MaxWeight and order n log n/(1−ρ)² for batching |
| [arXiv:1110.4697](https://arxiv.org/abs/1110.4697) | A bound of order n/(1−ρ) plus about n³ |
| [arXiv:1405.4764](https://arxiv.org/abs/1405.4764) (Shah, Tsitsiklis, Zhong; read in part) | Uniform traffic |
| [arXiv:1903.00398](https://arxiv.org/abs/1903.00398) | Uniform traffic |
| Weng and Srikant, [doi 10.1007/s11134-021-09726-7](https://doi.org/10.1007/s11134-021-09726-7) (abstract only) | Uniform traffic |
| Ameen and Wang, [arXiv:2610.37521v1](https://arxiv.org/abs/2610.37521) | Uniform traffic |
| [Zenodo 25212400](https://zenodo.org/records/25212400) (unrefereed) | Uniform and some restricted traffic; says arbitrary rates remain open |
| [arXiv:2606.18218](https://arxiv.org/abs/2606.18218) (excerpts) | Finite-horizon peak bounds, a different quantity |
| Citation lists (OpenAlex and Semantic Scholar), arXiv, Zenodo, OpenReview, Crossref, GitHub, public AI registries, web | No match |

**Not searched or not complete:** Google Scholar, MathSciNet, conference programmes one by one, thesis repositories, lefttosolve.com. Older results on online edge colouring were checked only by web search, not read.

## Added after the release review (31 December 2026)

Precedents for the limiting regimes, pointed out by the review (GPT 6.2 Sol); they concern what was already known about the exponents when n or the load is held fixed:

- Shah, Walton and Zhong, [arXiv:1110.4697](https://arxiv.org/abs/1110.4697), Theorem 5.2 and Corollary 5.6: with Poisson arrivals, a bound n/(1−ρ) + (n² + 2)n, a heavy-traffic result for fixed n.
- Section 4.3 of the source and Neely, Modiano and Cheng: fixed-load batching bounds of order n log n, which give the large-n limit where their policies compare with Q*.
- Maguluri and Srikant ([arXiv:1503.05872](https://arxiv.org/abs/1503.05872)) and Maguluri, Burle and Srikant ([arXiv:1611.00745](https://arxiv.org/abs/1611.00745)): MaxWeight heavy traffic along given saturation paths.

The claim here is one bound holding at once for every n, every load in (0,1) and every Bernoulli rate matrix. A further bounded search found no independent match for it. The Zenodo record 25212400 could not be opened in that review. This establishes neither novelty nor priority.
