# A set that has, and arises as, a minimal additive complement but lies in no co-minimal pair

*Work in progress. AI-written and AI-reviewed; not peer reviewed; novelty not established. The Theorem is [Lean-verified](lean/README.md). Label: **full resolution of Q3 (candidate)**. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md).*

## Main weaknesses

- **The journal version of the question has not been read.** It could word the question differently or answer it. The source appeared in [J. Number Theory 247 (2023) 15-34](https://doi.org/10.1016/j.jnt.2022.12.001). Only the ScienceDirect preview could be read, so we worked from arXiv version 2.
- **Several papers from 2025-26 were seen only as previews or titles** (listed in [PRIOR-ART.md](PRIOR-ART.md)). One of them could contain an earlier answer.
- **Novelty is not established.** We found no earlier answer in the sources listed; that is all.
- **No human check.** The written proof had one review by the same model family as the writer and one by a different family. No human mathematician has checked it, or checked that the Lean statement matches the question.

## The published question

A. Burcroff and N. Luntzlara, *Sets arising as minimal additive complements in the integers*, [arXiv:2006.12481v2](https://arxiv.org/abs/2006.12481), Section 6, third question (called Q3 here):

> "Does there exist a single set of integers that both arises as and has a minimal additive complement but is not part of a co-minimal pair?"

In plain words: C is a *complement* to W if every integer is an element of C plus an element of W. It is a *minimal* complement if no element of C can be left out. Then W *has* a minimal complement and C *arises as* one. C and W form a *co-minimal pair* if each is a minimal complement to the other. A set in a co-minimal pair both has and arises as a minimal complement; the question is whether the reverse can fail.

## What is claimed

**Yes.** The set

C = {0, 2, 4, 6, ...} ∪ {-1, -5, -9, -13, ...}

has a minimal complement and arises as one, **but it is in no co-minimal pair** (part 3 of the Theorem in [proof.md](proof.md)). Part 3 is the claim of this note.

## What is not claimed

- **Parts 1 and 2 are supporting facts, not new results.** Part 1 (C has a minimal complement) is covered by Theorem 1 of Chen and Yang (2012). Part 2 (C arises as one) is related to Proposition 2 of Zhou, arXiv:2010.12162; that result assumes a finite set where ours is infinite, so an explicit proof is kept.
- **The narrower question just before Q3 stays open here**: whether an *eventually periodic* set (bounded below, in the source's sense) can have the same property. C is unbounded in both directions.
- Nothing is claimed about the other questions in Section 6 of the source.

## Files

- [proof.md](proof.md): full proof, about a page
- [lean/](lean/README.md): Lean proof of all three parts, with what it does not cover
- [PROVENANCE.md](PROVENANCE.md): who did what, reviewed version, changes after review
- [PRIOR-ART.md](PRIOR-ART.md): the search for earlier work
- `checks/`: [check.py](checks/check.py) and its [output](checks/check.out.txt). It tests parts 1 and 2 on the integers from -200 to 200 (`python check.py`, plain Python, seconds). **It does not test part 3**, which rests on the written proof and the Lean proof.
- [SHA256SUMS](SHA256SUMS): checksums of the files above

## Background and credit

The question, and the remark that a co-minimal pair gives both properties: Burcroff and Luntzlara. Minimal complements: Nathanson. Part 1: Chen and Yang. Related to part 2: Zhou. Co-minimal pairs, and a weaker separation (a set that has a minimal complement but never arises as one): Biswas and Saha, [arXiv:1906.05837](https://arxiv.org/abs/1906.05837), Lemma 2.1.
