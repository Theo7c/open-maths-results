# Every finite abelian group is completely L-realisable

*Work in progress, 28 December 2026. AI-written and AI-reviewed; not peer reviewed; novelty not established. The theorem is [Lean-verified](lean/README.md), by a different construction from the written proof; no human has checked that the Lean statement matches the conjecture. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md).*

## The published question

G. Fasola and M. Tarnauceanu, *On groups occurring as absolute centers of finite groups*, [arXiv:2310.12372v1](https://arxiv.org/abs/2310.12372), Comm. Algebra 52 (2024), 1826-1831, end of Section 1:

> "Finally, we mention that we were unable to give a complete answer to question (2), but, based on the above results, the following conjecture seems reasonable: **Conjecture.** All finite abelian groups are completely L-realisable."

In plain words: the *absolute center* L(H) of a group H is the set of elements that no symmetry (automorphism) of H moves. G is *completely L-realisable* if there is one group H such that

1. (i) G is isomorphic to L(H);
2. (ii) every subgroup of G is isomorphic to L(H1) for some subgroup H1 of H;
3. (iii) for every subgroup H1 of H, L(H1) is isomorphic to a subgroup of G.

The paper "deals only with finite groups", so H must be finite. It proves the case where G is cyclic (Theorem 1.1).

## What is claimed

**Theorem.** For every finite abelian group G there is a finite group H satisfying (i), (ii) and (iii). So the conjecture is true, with no restriction on the primes (2 included) or on the number of cyclic factors.

## What is not claimed

- **Condition (i) alone is not claimed as new.** M. Brescia has already announced that every finite abelian group is the autocentre of some group (*autocentre* is another name for the absolute center). The announcement does not say whether that group can be taken finite, which condition (i) here requires, so we leave that open.
- No claim that the result is new, and no claim that H is small or natural: it is very large.

## Main weakness: an unread preprint

Brescia's statement ([Ars Math. Contemp. 27 (2027) #P1.01](https://doi.org/10.26493/1855-3974.3554.51c)) gives no proof. It cites "M. Brescia, On groups with finitely many automorphisms, 2025, preprint". **That preprint has not been read; it could word the question differently or answer it.** We could not find a public copy. We do not know whether it also covers (ii) and (iii), or whether its groups are finite. If it proves all three conditions with finite groups, it is an earlier answer to the conjecture and this note is not. The journal paper mentions only (i) at the place where it cites the preprint.

## Other limits

- Written by AI and checked only by AI: one review by the same model family as the writer, one by a different family. Neither is peer review.
- After those reviews the wording was clarified in four places. No claim changed. The different-family model then checked the changed sentences and this note and asked only for edits to the text around the proof; a separate Claude session read those edits and asked for two corrections about the source paper's errors. Those corrections and the final tidying have not been re-read by another model.
- The Lean proof uses a different, simpler group H. It confirms the theorem, not the written proof: nobody has formally checked the group K or Lemmas 1 to 3. The programs test Lemmas 1, 2 and 3 in small cases only; the whole group H of the written proof is far too large to check by computer.
- A Lean project by Google DeepMind reports errors in version 1 of the source paper (arXiv:2310.12372v1): in Section 2 (Theorem 2.1, Corollaries 2.2 and 2.3, Theorem 2.4, for general ZM-groups) and in one step of the Section 3 proof of Theorem 1.1, which it repairs. They do not affect either proof here, which use nothing from the source beyond its definitions. The same project proves Theorem 1.1 (cyclic groups) in Lean. It states the conjecture but leaves it unproved.
- The search for earlier work was bounded. What was not searched is listed in [PRIOR-ART.md](PRIOR-ART.md).

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the theorem by another construction, with what it does not cover
- [PROVENANCE.md](PROVENANCE.md): who did what, which text was reviewed, changes after review
- [PRIOR-ART.md](PRIOR-ART.md): the search for earlier work
- `checks/`: `check_K.py` (Lemmas 1 and 2) and `check_B.py` (Lemma 3), each with its output in `*.out.txt`. Run `python check_K.py` and `python check_B.py`; plain Python, about a second each.

## Background and credit

Conjecture, definitions and the cyclic case: Fasola and Tarnauceanu. The absolute center: Hegarty. That every finite abelian group is an autocentre: announced by Brescia (finiteness of the larger group not stated).
