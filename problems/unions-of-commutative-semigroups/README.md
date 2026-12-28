# Finite unions of finitely generated commutative semigroups are finitely presented and residually finite

*Work in progress. AI-written and AI-reviewed; not peer reviewed; novelty not established. Both answers to Question 5.1 are [Lean-verified](lean/README.md); no human has checked that the Lean statement matches the question. Label: **claimed full answer to Question 5.1 (candidate)**. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md).*

## Main weaknesses

- **AI review only.** The writer and both first reviewers are the same model family (Claude). A final review by a different model family (GPT Sol, gpt-6.2-sol, 28 December 2026, medium effort) found no substantive gap in the packaged proof and suggested a few clarifying sentences that are not applied (see [provenance](PROVENANCE.md)). It is AI review, not peer review. No human mathematician has checked the proof. The Lean proof covers Theorems 1 and 5, not Corollaries 2 and 3.
- **The published journal version of the source has not been read.** It could word the question differently or answer it. We read arXiv version 2 and the authors' own version in the St Andrews repository; both carry the same date and the same question.
- **Novelty is not established.** We found no earlier answer in the sources listed; that is all. The proofs are short and use only classical tools, so an earlier proof under another name is a real possibility.
- Code search: covered by the search for the [companion note on Question 5.2](../unions-of-two-free-semigroups-rank-two/README.md) of the same paper (no earlier answer found; 7 narrow code hits for the arXiv number, all opened); see [PRIOR-ART.md](PRIOR-ART.md).

## The published question

N. Abu-Ghazalh and N. Ruskuc, *On disjoint unions of finitely many copies of the free monogenic semigroup*, [arXiv:1205.6169v2](https://arxiv.org/abs/1205.6169), Section 5 (journal: [Semigroup Forum 87 (2013) 243-256](https://doi.org/10.1007/s00233-013-9468-9)):

> "Question 5.1. Is it true that every semigroup which is a finite disjoint union of finitely generated commutative semigroups is necessarily: (a) finitely presented; (b) residually finite?"

In plain words: a semigroup is cut into finitely many pieces, each closed under multiplication, commutative and finitely generated. Elements of different pieces need not commute. *Finitely presented* means that finitely many generators and finitely many equations describe it. *Residually finite* means that any two different elements stay different in some finite quotient.

## What is claimed

Let S be a semigroup that is a union of finitely many finitely generated commutative subsemigroups (disjoint or not).

- **Theorem 1 answers (a): S is finitely presented.** It says nothing about residual finiteness.
- **Theorem 5 answers (b): S is residually finite.** It says nothing about presentations, and does not use Theorem 1.

Both hold for every finite number of pieces, with no further hypothesis. Question 5.1 has only the parts (a) and (b), and disjoint unions are a special case, so **the two theorems together cover every case of Question 5.1 as printed in arXiv version 2: yes to both parts.**

Two consequences of Theorem 1 are also written out:

- **Corollary 2:** every congruence on S is finitely generated, and every quotient of S is finitely presented.
- **Corollary 3** (Question 5.3 of the same paper): every subsemigroup of a finite disjoint union of copies of the free monogenic semigroup is finitely presented.

## What is not claimed

- Nothing about pieces that are not finitely generated, or not commutative, or about infinitely many pieces.
- Nothing new for one piece: that is the classical case (Redei, Malcev).
- No algorithm and no bound on the number of equations or on the size of the finite quotients.

## Files

- [proof.md](proof.md): full proofs. Part A: Theorem 1 and its corollaries. Part B: Theorem 5. Its status line was written before the Lean proof
- [lean/](lean/README.md): Lean proof of Theorems 1 and 5, with what it does not cover
- [PROVENANCE.md](PROVENANCE.md): who did what, reviewed versions, changes after review
- [PRIOR-ART.md](PRIOR-ART.md): the search for earlier work

Apart from the Lean proof there is no check program in this folder. The review of Theorem 5 included a reviewer's own run on all 121 associative tables of order 2 and 3 (with and without an adjoined identity) and on a few named examples, all passing; the run is not included here, and it says little about the stability step, because stability is automatic in finite semigroups. Theorem 1 was not tested by computer.

## Background and credit

- The question, and both answers when every piece is a copy of the free monogenic semigroup: Abu-Ghazalh and Ruskuc.
- One piece: Redei (finitely presented) and Malcev (residually finite), as credited in the source.
- Two pieces: we found no separate earlier treatment, apart from the source's own case.
- Pieces that are groups: finite presentability follows from Ruskuc (1999) and residual finiteness from Golubov (1975), both as quoted in Abu-Ghazalh's thesis.
- "Band" unions, where every product of two pieces lies in a single piece: finite presentability is credited to Araujo, Branco, Fernandes, Gomes and Ruskuc (2001).
- Schutzenberger groups as a tool for residual finiteness: Gray and Ruskuc, [arXiv:1003.3176](https://arxiv.org/abs/1003.3176).
- Used in the proofs: Dickson's lemma, Redei's theorem, B. H. Neumann's theorem on groups covered by finitely many subgroups, and residual finiteness of finitely generated virtually abelian groups.
