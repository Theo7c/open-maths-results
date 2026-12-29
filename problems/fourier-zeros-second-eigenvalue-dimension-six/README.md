# A convex, centrally symmetric body in R^6 with kappa > sqrt(lambda_2)

**Status: candidate counterexample.** Written and reviewed by AI. No person has checked it, and there is no formal (Lean) proof. No claim of novelty or priority.

## Claim

R. Benguria, M. Levitin and L. Parnovski, *Fourier transform, null variety, and Laplacian's eigenvalues*, J. Funct. Anal. 257 (2009) 2088-2123, arXiv 0801.1617, Conjecture 2.3: for every convex domain Omega in R^d with Omega = -Omega,

  kappa(Omega) <= sqrt(lambda_2(Omega)), with equality only for a ball.

Here kappa is the distance from 0 to the nearest **real** zero of the Fourier transform of the indicator of Omega, and lambda_2 is the second Dirichlet eigenvalue of the Laplacian.

**Claimed here: the conjecture is false for d = 6.** There is a bounded convex set K in R^6 with K = -K and kappa(K) > sqrt(lambda_2(K)); there are also smooth, strictly convex such sets.

**Limits.** Only d = 6; nothing about d = 2, 3, 4, 5 or d > 6. The proof shows existence: no explicit body (the parameter k must be "large" and H "large"). The margin is extremely small.

## Contents
- [PROOF.md](PROOF.md): the proof. It is a written argument; no step rests on a computation beyond hand-size arithmetic. Standard facts it cites (Funk-Hecke, Bernstein's inequality, Bessel function facts) are not re-proved.
- [STATEMENT.md](STATEMENT.md): the source statement and definitions, and what was read.
- [PRIOR-SEARCH.md](PRIOR-SEARCH.md): the prior-work search and its gaps.
- code/check.py: a numeric cross-check. **Evidence only, not part of the proof.** It uses smaller parameters than the proof and does not test Lemma 1, the proof of Lemma 2 or uniformity.
- records/: the reviews.

## Running the check
`python3 code/check.py` (needs mpmath and numpy; about 10 seconds). On 29 December 2026 it printed: S(je) / prediction between 0.99999993 and 1.0000014 on 13 directions; S(rho_1 e) ratio 0.5001 (predicted 1/2); eigenvalue shift at most 9.5e-30 against a gain of 4.8e-23; transform positive on the sampled grid.

## Reviews (all AI; none is peer review)
| Review | Model | Text read | Result |
|---|---|---|---|
| 1 | Claude Opus 5.6, same family as the author | the first complete version | HOLDS |
| 2 | GPT Sol, another family | the version after review 1 | HOLDS |
| fix check | Claude Sonnet 5.6, same family | the two changes made after review 2 only | HOLDS |
| 3 | GPT 6.2 Sol, another family | the release folder | HOLDS WITH FIXES: two wording fixes, made and not re-read |

The mathematics in PROOF.md differs from what review 2 read by one line ("psi(5.7) > 1.96" in place of a rounded value). Its status paragraph and one file path were also edited for this folder.

## What was not checked
- The publisher's typeset statement of the conjecture. What was read: arXiv v3 and the authors' accepted manuscript.
- No human reader. No Lean proof (a formalisation would be long, not attempted).
- Novelty: see PRIOR-SEARCH.md.
