# Prior art: Protasov's Conjecture 1 (complex exponents)

> **Work in progress.** AI-produced and AI-reviewed; not peer reviewed.

AI agents (Claude) searched on 28 December 2026, before the proofs were written and with a second pass about 15:12 UTC. **No earlier proof or disproof for complex exponents was found in the sources listed. The search is not complete, a search cannot prove novelty, and none is claimed.**

The second pass read abstracts, titles and search results only and opened no full paper.

## Source and closest work

- **Source.** V. Yu. Protasov, [arXiv:2209.12250v1](https://arxiv.org/abs/2209.12250v1) (only arXiv version; PDF read), Conjecture 1. Its Theorem 2 covers **real exponents only**. Remark 1 says the authors do not know whether the real-exponent estimates (8) also bound M_{l,n}.
- **Earlier form.** Protasov–Jungers, [arXiv:1407.3927](https://arxiv.org/abs/1407.3927), Conjecture 1.

## Related work (none settles the question, as far as checked)

| Work | What was seen, and how much was read |
|---|---|
| Protasov–Kamalov, [arXiv:2403.16330v3](https://arxiv.org/abs/2403.16330) | Related algorithms. Text read through (tables and figures as extracted text); no mention of Conjecture 1. A numerical complex example in Section 9.4 has exponents outside the disc, so it is not a counterexample |
| Mejstrik–Protasov, [arXiv:2402.04795](https://arxiv.org/abs/2402.04795) | Cites the source; a text search found no statement about Conjecture 1. Not read in full |
| Erdélyi, "Inequalities for exponential sums", [arXiv:1602.02315](https://arxiv.org/abs/1602.02315) | Complex exponents only on intervals or in L^2; searched, not read in full |
| Borwein–Erdélyi, Newman and Bernstein inequalities | Real exponents (search results only) |
| [Zenodo 10.5281/zenodo.25514911](https://doi.org/10.5281/zenodo.25514911) (22 December 2026) | A preprint claiming a constant-4 result for real exponents; it states that complex exponents are open. Its proof was not checked |
| [Zenodo 10.5281/zenodo.25482607](https://doi.org/10.5281/zenodo.25482607) | Cites the source; abstract unrelated |

## Group 1: GitHub

Searched 28 December 2026 (UTC), complete: every search was answered.

| Search | Terms | Result |
|---|---|---|
| Repositories | "2209.12250", "Protasov conjecture", "joint spectral radius complex exponents", "polynomial complex span extremal" | 0 hits each |
| Issues and pull requests | same four terms | 0 hits each |
| Code, "Protasov conjecture" (20:39) | | 0 hits |
| Code, "2209.12250" (20:39) | | 15 hits in 12 repositories, all listed. One is mathematical: a literature-review note in a public research repository (dated 11 Nov 2026) that inspects the source for a different problem and says Conjecture 1 is left unproved in the source; it claims no result on the conjecture. The other 14 are numeric data files where the digits occur by chance. |

The code search was narrowed: the two broad terms were searched only in repositories and issues, not in code.

## Groups 2–6

| Group | What was done, and its limit |
|---|---|
| 2. The question in other words | Web searches: "Protasov conjecture exponential sums complex exponents Markov inequality"; "Markov inequality for exponential sums with complex exponents on the half-line sharp constant"; "AI proof OR counterexample Protasov …"; "Erdélyi Markov-Bernstein complex exponents [0,∞)"; "Landau-Kolmogorov inequality half-line characteristic roots in unit disk"; "Borwein Erdélyi sharp Bernstein-type … Protasov stable linear ODE". No resolution seen. MathOverflow and Stack Exchange not searched directly |
| 3. Source and papers | Citations of the source: 3 found (Semantic Scholar, after two refused requests; OpenAlex): the Kamalov paper, the Mejstrik paper and a Zenodo item. No citations of the Kamalov paper found. Citing works of the earlier 2013–2016 line (OpenAlex) checked by title only. A later re-check of the citing papers was not refreshed: both services refused (HTTP 429), 28 Dec 2026 |
| 4. Deposits | DataCite (two queries), Hexagon; aixiv partly |
| 5. AI-result collections | `openai/math` contents page: nothing |
| 6. Registries | Palomar: nothing; mathdiscoveries.org partly read; conjectures.io answered HTTP 522 |

A check of our own earlier work showed no earlier claim on this question.

## Not read or not searched

- The English journal translation of the source (the Russian original was read).
- MathSciNet, zbMATH (HTTP 403) and Google Scholar.
- MathOverflow and Stack Exchange directly.
- Most Semantic Scholar citation lists beyond those named above.
- conjectures.io (HTTP 522); aixiv's search (unreachable); Prove2Me, ulam.ai and OEIS.
- arXiv author pages for Protasov and Kamalov (HTTP 404) and the authors' home pages.
- [arXiv:2312.10506](https://arxiv.org/abs/2312.10506) (Protasov–Kamalov): abstract only.
- A 2026 paper on Euler discretisations of positive switched systems, citing the earlier line: seen by title, not opened.
- Protasov–Jungers [arXiv:1411.0497](https://arxiv.org/abs/1411.0497), Morris [arXiv:2111.10225](https://arxiv.org/abs/2111.10225) and Varney–Morris [arXiv:2209.00449](https://arxiv.org/abs/2209.00449): not opened. They appear to concern the joint spectral radius, a different topic (a guess).
- At the earlier check, `aadrianvv/kiwi-math-slopdrop` could not be read (HTTP 404), and Lee Marshall's `ai-math-results` and the `graph-theory-AI` repositories were not checked.

If you know of an earlier proof, please tell us.
