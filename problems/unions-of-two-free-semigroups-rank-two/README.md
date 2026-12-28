# Unions of two free semigroups of rank 2: finitely presented? residually finite?

*Work in progress. AI-written and AI-reviewed; not peer reviewed; novelty not established. Both answers are [Lean-verified](lean/README.md). Label: **full resolution of Question 5.2 (candidate)**. 28 December 2026. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md).*

## Main weaknesses

1. **Novelty is not established.** No earlier answer was found, but the search was bounded, and the example for (a) is so short that someone may already have noted it.
2. **No human has checked the proof**, or that the Lean statements match the question. The written proof had one review by the same model family as the writer, one by a different family. Neither is peer review. One sentence was made more explicit afterwards (see [provenance](PROVENANCE.md)); it was re-read only by a Claude model, the same family as the writer.
3. **Unread sources.** The 2001 article of Araujo et al. (*On generators and relations for unions of semigroups*) is behind a paywall; we know its Example 3.4 only as the thesis reproduces it. The 2020 follow-up by Abughazalah (*A classification of unions of the free semigroup in two generators in the ideal case*, Math. Reports 22) was not found in full text; we saw only a search summary of its abstract, and rely on the final reviewer's report for its hypotheses. Golubov (1975) and the journal version of the source paper were not opened either.

## The published question

N. Abu-Ghazalh and N. Ruskuc, *On disjoint unions of finitely many copies of the free monogenic semigroup*, [arXiv:1205.6169v2](https://arxiv.org/abs/1205.6169), Semigroup Forum 87 (2013), 243-256, Section 5:

> "Question 5.2. Does there exist a semigroup S which is a disjoint union of two copies of a free semigroup of rank 2 which is not: (a) finitely presented; (b) residually finite?"

Abu-Ghazalh's thesis asks it again as Question 2 of Chapter 10.

In plain words: a *free semigroup of rank 2* is the set of all nonempty words in two letters, multiplied by joining them. Split a semigroup into two parts, each closed under multiplication and each a copy of this. *Finitely presented* means that finitely many generators and equations determine all products. *Residually finite* means that any two different elements can be told apart in some finite quotient.

## What is claimed

- **(a) Yes.** Theorem 1 gives an explicit semigroup that is such a union and is not finitely presented. (It is residually finite.)
- **(b) No.** Theorem 2: every such union is residually finite.

The parts need not be ideals; the source does not ask for that.

## What is not claimed

- Nothing about free semigroups of other ranks, or three or more parts.
- No classification of all such unions.
- No claim that the result is new. That a union of two finitely presented semigroups can fail to be finitely presented was already known (Araujo et al. 2001); here both parts are free of rank 2.

## Other limits

- `check.py` tests Theorem 1 in small cases only. The [Lean proof](lean/README.md) covers both theorems, but with several steps done differently, so it does not check each written step.
- The first reviewer's three optional wording points were not applied; they are listed in [PROVENANCE.md](PROVENANCE.md).
- A known theorem says that unions of finitely presented parts are finitely presented when every product of two parts lies in one part. Our example avoids this condition; see [PRIOR-ART.md](PRIOR-ART.md).
- A sentence in the literature would make (b) look trivial, but it is misquoted. See "The Golubov trap" in [PRIOR-ART.md](PRIOR-ART.md). The proof does not use it.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of both theorems, with what it does not cover
- [PROVENANCE.md](PROVENANCE.md): who did what, which text was reviewed, changes after review
- [PRIOR-ART.md](PRIOR-ART.md): the search for earlier work
- `SHA256SUMS`: checksums of the other files, taken **with LF line endings**. If your copy has Windows (CRLF) line endings, convert it to LF first; then run `sha256sum -c SHA256SUMS`
- `checks/`: `check.py` with its output in `check.out.txt`. Run `python check.py`; plain Python, a few seconds at most.

## Background and credit

- The question: Abu-Ghazalh and Ruskuc, [arXiv:1205.6169](https://arxiv.org/abs/1205.6169).
- The "balanced" case (defined by eight equations between words of length 2): N. H. Abu-Ghazalh, *Finiteness conditions for unions of semigroups*, PhD thesis, St Andrews 2013, [hdl 10023/3687](https://research-repository.st-andrews.ac.uk/handle/10023/3687), Chapter 6. The thesis finds exactly six, all finitely presented and residually finite. The question is repeated in Chapter 10, Question 2.
- Non-finitely-presented unions of two finitely presented parts: I. M. Araujo, M. J. J. Branco, V. H. Fernandes, G. M. S. Gomes and N. Ruskuc, *On generators and relations for unions of semigroups*, [Semigroup Forum 63 (2001), 49-62](https://doi.org/10.1007/s002330010053), Example 3.4.
- A union of two residually finite parts that is not residually finite: R. Gray and N. Ruskuc, [arXiv:1003.3176](https://arxiv.org/abs/1003.3176), Example 5.6.
