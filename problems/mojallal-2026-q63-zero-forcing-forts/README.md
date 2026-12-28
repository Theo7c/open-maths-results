# A negative answer to Question 6.3 of Mojallal (fractional zero forcing)

Status: **public release, 28 December 2026.** AI-found and AI-written, coordinated by Theo Coates (Theo7c); reviewed by independent AI model families; not human-peer-reviewed. Novelty and priority are not established.

## Question and answer
S. A. Mojallal, *On two open problems concerning fractional zero forcing*, [arXiv:2612.08785v1](https://arxiv.org/abs/2612.08785v1) (5 December 2026), Question 6.3: "If Z\*(G)=Z(G), must ft(G) ≥ Z(G)/2?"

**No.** There is a graph H on 43 vertices and 61 edges with Z(H) = Z\*(H) = 3 and ft(H) = 1.

A *fort* is a nonempty vertex set F such that no vertex outside F has exactly one neighbour in F. Z is the zero forcing number, ft the largest number of pairwise disjoint forts, Z\* the optimum of the fractional fort cover LP (the source's eq. (2.1)).

## The graph
Vertices 0,…,42. Edges:

0-3 3-1 1-4 4-5 5-6 3-6 6-7 3-8 8-2 2-9 8-9 7-10 8-11 11-12 12-10 12-13 13-14 14-9 14-10 9-15 10-16 16-17 15-18 14-18 14-19 19-20 20-18 18-21 20-22 22-23 23-17 21-24 23-24 23-25 25-26 26-17 17-27 26-24 26-28 28-29 29-24 27-30 29-30 29-31 31-32 32-30 32-24 24-33 33-34 30-35 34-36 35-37 32-37 32-38 38-39 39-37 37-36 37-40 40-41 39-41 39-42

H is connected (checked by script; **connectedness is not part of the Lean theorem**, and the question does not require it).

## Proof outline
- **Z ≤ 3:** {0,1,2} is zero forcing, with forces 0>3 1>4 4>5 5>6 3>8 2>9 6>7 7>10 8>11 11>12 12>13 13>14 9>15 10>16 15>18 14>19 16>17 19>20 18>21 20>22 21>24 22>23 23>25 25>26 17>27 26>28 27>30 28>29 29>31 31>32 24>33 30>35 33>34 34>36 35>37 32>38 38>39 37>40 40>41 39>42.
- **Z\* ≥ 3:** 28 forts with rational weights (common denominator 5048, total exactly 3, at most 1 at every vertex), in `verify/cand43_cert.json`.
- **Equality follows:** every zero forcing set meets every fort, so Z\* ≤ Z. With the two bounds above, 3 ≤ Z\* ≤ Z ≤ 3, so Z\* = Z = 3.
- **ft = 1:** V(H) is a fort, and there are no two disjoint forts (exhaustive finite check).

## Lean
`lean/` uses Lean core only (`leanprover/lean4:v4.34.1`, no Mathlib, no downloads). Theorems in `ZF63Main.lean`:
- `question_6_3_counterexample`: a finite simple graph with Z = z, ft = f, Z\* = z over every linearly ordered field, and 2f < z.
- `question_6_3_answer_no`: the negated question, with Z\* over the rationals.

Axioms of both: `[propext, Classical.choice, Quot.sound]`. No `sorry`, custom axiom, `native_decide`, `bv_decide`, `implemented_by`, `extern` or `unsafe`; finite checks use `decide +kernel`. Trusted: the Lean kernel and toolchain.

Limits: core Lean has no real numbers, so the "every ordered field" statement has not been compiled against Mathlib's reals. The definitions are ours (Z by the forcing process); a second model family compared them with the paper and found they match.

## Reproduce
- `python lean/build.py --check` with the toolchain under `~/.elan`. Prints the axioms; replays all 7 modules with `leanchecker` (same kernel, not an independent checker). About 2 minutes on a busy laptop, two single-thread processes.
- Independent of Lean: `python verify/verifierA.py verify/cand43_cert.json` (standard library); `python verify/verifierB.py verify/cand43_cert.json` (needs `python-sat`; CaDiCaL and Glucose).
- Comments in the Lean files mention `PROOF.md` and `gen.py`, which are lab files left out of this package (the proof outline above covers the written argument). The forcing order above differs from the one used in Lean; both are valid.
- `SHA256SUMS` lists every file (`sha256sum -c SHA256SUMS`).

## Review
GPT (gpt-6.3-astra, medium effort) reviewed the written proof at local commit `5e394ed` (own verifier: n=43, m=61, Z=3, packing 3, no disjoint fort pair) and the Lean statement match at `07a1b12` (own clean build and `leanchecker`). Both verdicts: holds. The Lean files here are unchanged since `07a1b12`.

## Prior art (checked 28 December 2026, about 10:25 UTC)
| Source | What it has |
|---|---|
| arXiv:2612.08785 | v1 only; the question is posed as open |
| [trureturing issue 43849](https://github.com/the-omega-institute/trureturing/issues/43849) | open preregistration of Question 6.3; proposes the same kind of certificate (three-vertex forcing set, rational fort packing of weight three, no two disjoint forts); 1 comment, unchanged since 20 December; no solution there |
| [lean4human target](https://github.com/lean4human/L4H-20261209-000231-19FF-MojallalQuestion63FortNumberLowerBound) | Lean statement of the question (Apache-2.0); its one pull request, merged 9 December, admits the statement; no proof or disproof in the repository |
| GitHub code and issue search for "2612.08785" | definitions, other questions of the paper; no answer to 6.3 found |
| Web search | no answer to 6.3 found |
| [Exact connected sums for four zero-forcing parameters](https://isitsolved.com/journal/2612.01448/exact-connected-sums-for-four-zero-forcing-parameters) (iis:2612.01448, 13 December 2026; AI-written, not yet reviewed) | connected graphs with ft = k and Z\* = Z = 2k, so ft = Z/2 exactly: they attain the ratio in the question but are not counterexamples; it says the universal inequality remains undecided. The graph here has ft = 1 < Z/2 = 3/2, strictly below |
| Zenodo record 25066041 (cited in 43849) | deleted 18 December; its description, checked, answers Questions 6.1 and 6.2 and stays above the half ratio; PDF unavailable |

Not checked: Semantic Scholar citations (rate limited today; 0 on 27 December), Conjectures.io (unreachable on 27 December), one mathdiscoveries.org page. So "no earlier answer found", not "certainly new". No code was copied from any source.

## Attribution
- Question, Theorem 2.5 and Lemma 2.2: S. A. Mojallal. The fort number ft and the fractional parameter Z\*: Cameron, Hogben, Kenter, Mojallal and Schuerger, as cited in that paper.
- The certificate strategy (three-vertex forcing set plus fractional fort packing plus no disjoint forts) was also proposed publicly in [trureturing issue 43849](https://github.com/the-omega-institute/trureturing/issues/43849). The graph, the certificate and the proofs here are our own.
- Construction, proof, search code and Lean: found by an AI solver (Claude Opus 5.6); review by GPT. Any release must say so.

## Not claimed
43 is not claimed to be minimal. Whether Z\* = Z forces ft ≥ cZ for some constant c > 0 is not settled. Only the statement above is in this package; extensions in the lab notes (other orders, disjoint unions, a Z = 4 computation) are left out.

## Licence and citation
This release follows the repository's licence: original text CC BY 4.0, original code and Lean Apache-2.0, to the extent licensable rights exist. Cite the exact public commit and credit Theo Coates (Theo7c) as research coordinator, not sole human author of the proof. See the repository LICENSE.md.
