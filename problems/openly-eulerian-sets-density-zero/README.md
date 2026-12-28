# A closed, openly Eulerian set of density 0 whose closure has measure close to 1

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The result is [Lean-verified](lean/README.md) for the integers and all number fields, not for function fields. Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

L. Demangos and I. Longhi, *Densities on Dedekind domains, completions and Haar measure*, [arXiv:2009.04229v6](https://arxiv.org/abs/2009.04229) (Math. Z.), (Q2): "If X is almost closed and of openly Eulerian type, is it true that it has upper (asymptotic) density μ(X̂)? Or, more optimistically, that μ(X̂) is its density?"

## What is claimed

No, in both forms, for every global Dedekind domain: there are closed, openly Eulerian sets X (so almost closed and of openly Eulerian type) with asymptotic density 0 whose closure has measure at least 1 − ε. Over the integers the density of such a set can be brought within ε of that of any chosen set.

## What is not claimed

The second ("more optimistic") form seems to be answered implicitly by an example of F. Araújo, [arXiv:2602.24031](https://arxiv.org/abs/2602.24031); that example lives in the natural numbers, and the step to this question is not proved here. Densities are taken along bounded sets B with the source's property (B1), as in its standard examples.

## Files

- [proof.md](proof.md): full proof and credits
- [lean/](lean/README.md): Lean proof for the integers and number fields, with what it does not cover
- `checks/`: a finite simulation of the construction, illustration only.

## Background and credit

Demangos and Longhi; Araújo; the removal of integers one at a time by separate primes is classical (Stoll; Gundlach and Klüners, [arXiv:2407.08438](https://arxiv.org/abs/2407.08438)).
