# A closed, openly Eulerian set of density 0 whose closure has measure close to 1

*31 December 2026. AI-written and AI-reviewed. The theorems are [Lean-verified](lean/README.md) for every global Dedekind domain. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

L. Demangos and I. Longhi, *Densities on Dedekind domains, completions and Haar measure*, [arXiv:2009.04229v6](https://arxiv.org/abs/2009.04229) (Math. Z.), (Q2): "If X is almost closed and of openly Eulerian type, is it true that it has upper (asymptotic) density μ(X̂)? Or, more optimistically, that μ(X̂) is its density?"

## What is claimed

Both forms of (Q2) have a negative answer (read against arXiv v6). For every global Dedekind domain and every positive dimension there is a closed, openly Eulerian set whose asymptotic density is zero along every bounded shape satisfying the source's property (B1), and whose profinite closure has Haar measure arbitrarily close to one. The source's standard shapes are bounded and also satisfy its translation property (B2).

Over the integers in dimension one, any chosen set can be approximated by such a closed, openly Eulerian set of measure close to one: the symmetric difference has upper density at most ε. This applies even when the chosen set has no density.

## What is not claimed

Nothing about unbounded counting shapes. The avoidance sets of Theorem 1(a) are a separate statement; Theorem 1(b) does not allow free avoidance sets. The density form ("more optimistically") over the integers is already answered implicitly by an example of F. Araújo, [arXiv:2602.24031](https://arxiv.org/abs/2602.24031), Proposition 3.24 (see the credit section of [proof.md](proof.md)); no earlier answer to the upper-density form was found. The journal full text of the source was not available.

## Files

- [proof.md](proof.md): full proof and credits
- [lean/](lean/README.md): Lean proof of Theorems 1 and 2, with what it does not cover
- [reviews/review-gpt-sol.md](reviews/review-gpt-sol.md): the AI review of the Lean statements
- `checks/`: a finite simulation of the construction, illustration only.

## Background and credit

Demangos and Longhi; Araújo; the removal of integers one at a time by separate primes is classical (Gundlach and Klüners, [arXiv:2407.08438](https://arxiv.org/abs/2407.08438), §3).
