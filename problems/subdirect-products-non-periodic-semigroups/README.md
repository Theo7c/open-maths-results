# A simple group with only two subdirect products (first question of Clayton, Reilly and Ruškuc)

*Work in progress, 28 December 2026. AI-written and AI-reviewed; not peer reviewed; no Lean (computer-checked) proof; novelty and priority are not established. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md).* Scope: **a full answer to the first question as stated, under the reading of "non-periodic" given below.**

## The published question

A. Clayton, C. Reilly and N. Ruškuc, *On the number of subdirect products involving semigroups of integers and natural numbers*, [arXiv:2311.04994v3](https://arxiv.org/abs/2311.04994) (7 January 2025), Section 4, Question 4.1. Its first question asks (paraphrased here) whether there exist infinite non-periodic semigroups U and V for which U x V has, up to isomorphism, only countably many subdirect products. The authors conjecture that the answer is yes. A subdirect product of U and V is a subsemigroup of U x V that projects onto both factors.

## What is claimed

**Yes, for the first question only.** There is a finitely generated infinite simple group M containing an element of infinite order such that the only subdirect products of M x M are M x M itself and the graphs of automorphisms of M. So with U = V = M there are exactly two subdirect products up to isomorphism (M, which is simple, and M x M, which is not). Full statement and proof: [proof.md](proof.md).

## The reading of "non-periodic"

The source never defines "periodic". Its own remark that its example, a Tarski monster, is periodic implies that "periodic" means "every element has finite order". We read "non-periodic" as the negation: **some element has infinite order**. Our M has such an element, the generator a.

**Stricter reading, flagged.** If "non-periodic" were meant to be "every non-identity element has infinite order" (torsion-free), this result would **not** answer the question. What the text shows about torsion in M (a reading of the proof, not a proved statement):
- HEURISTIC: the construction deliberately imposes relations u^r = 1 on positive words u in non-commuting pairs (Step 1), so M very likely has non-trivial elements of finite order. The proof neither proves nor disproves this.
- Not claimed: that M is torsion-free, or that a torsion-free example exists.

## What is NOT claimed

- The source's second question (commutative semigroups U and V) is not answered here.
- Nothing is said about whether such an example is new in the group-theory literature (see prior art); it is posted with credit and no originality claim.

## Credit and outside results

- Clayton, Reilly and Ruškuc: the question, and the model for the last step (their periodic Tarski monster example).
- Osin, and Arzhantseva, Minasyan and Osin (AMO): the theorems on relatively hyperbolic groups used as stated and **cited, not re-proved**, listed as F1 to F8 in [proof.md](proof.md) with their sources: arXiv math/0404040, math/0404118 (Osin, Lemma 4.4 for relative length one; Theorem 4.3, Corollary 1.7), math/0510195, math/0411039 (Theorem 2.4), math/0601590 (AMO; Lemma 3.5 gives the exact arbitrary-z statement used in F2).

## Files

- [proof.md](proof.md): statement and proof (no computation is part of the proof).
- [SHA256SUMS.txt](SHA256SUMS.txt).

Text CC BY 4.0.
