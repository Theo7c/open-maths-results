# No perfect locally compact T1 semigroup topology on the full transformation monoid

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The theorem is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

Z. Mesyan, J. D. Mitchell and Y. Péresse, *Topological transformation monoids*, [arXiv:1809.04590v2](https://arxiv.org/abs/1809.04590), Question 6.5: "Does there exist an infinite set Ω and a perfect locally compact T1 (or Hausdorff) topology on Ω^Ω with respect to which it is a topological semigroup?"

## What is claimed

No, for every infinite Ω. Separate continuity of the product is enough, and local compactness is needed only at one constant map.

## What is not claimed

The case of |Ω| of uncountable cofinality was already proved in the source; the case of countable cofinality, including countable Ω, was the open part.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the theorem and the corollary, with what it does not cover
- `checks/`: exhausts the algebraic identities for a 4-element set (3 seconds); it does not test the topology.

## Background and credit

The question, the framework and Lemmas 1 and 2 are from the source.
