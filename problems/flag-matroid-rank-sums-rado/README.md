# Rado valuations from flag matroid rank sums: the weights do not matter

*Work in progress, 28 December 2026. AI-written and AI-reviewed. The conjecture is [Lean-verified](lean/README.md). Not peer reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published conjecture

N. Vaduthala, *Rank Functions of Flag Matroids with Applications to Order-Neutral Submodular Valuations*, arXiv 2611.18989v1, Conjecture 3.18, quoted from the source (TeX symbols in plain text):

> "Let (M_1, ..., M_k) be a flag matroid on ground set E. The following are equivalent
> - sum_{i=1}^k a_i r_{M_i} is a Rado valuation for every choice of positive weights a_1, ..., a_k
> - sum_{i=1}^k a_i r_{M_i} is a Rado valuation for some choice of positive weights a_1, ..., a_k"

## What is claimed (candidate full resolution)

The conjecture is true. More precisely, a representation for one choice of positive weights gives one for every other choice with the same graph and the same matroid; only the edge weights change.

The proof also shows that in any such representation the edges above each weight level induce exactly the corresponding matroid M_i, and that for each set X one matching is optimal at all levels at once. This gives an equivalent condition that does not mention the weights (Corollary in [proof.md](proof.md)).

## What is not claimed

- Which flag matroids give Rado valuations at all. The result only says the answer does not depend on the positive weights. The source already shows that some flag matroids do not.
- Nothing about order-neutral valuations with an added linear term b|X|.
- That the result is new.

## Files

- [proof.md](proof.md): the statement and proof
- [lean/](lean/README.md): Lean proof of the conjecture, with what it does not cover

There is no `checks/` folder: the proof uses no computation, and a reviewer's small random test was not saved (see provenance).

## Background and credit

The conjecture is Vaduthala's. The proof uses two textbook facts: the rank formula for matroid union and for matroids induced by bipartite graphs (Rado, Perfect; see Oxley, *Matroid Theory*). No theorem of the source paper is used. Related work on quotients and induction: M.-C. Brandenburg, G. Loho and B. Smith, arXiv 2403.07751 (their Lemma 5.2 is the nearest tool seen, and it does not give one common graph and matroid); E. Husić, G. Loho, B. Smith and L. Végh, arXiv 2107.06961.
