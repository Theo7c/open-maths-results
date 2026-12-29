# Cylindrical electrical networks: when are two equivalent, and how do the responses fit together?

*Work in progress, 29 December 2026. AI-written and AI-reviewed. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

T. Lam and P. Pylyavskyy, *Inverse problem in cylindrical electrical networks*, [arXiv:1104.4998v1](https://arxiv.org/abs/1104.4998v1) (SIAM J. Appl. Math. 72 (2012)), Conjecture 6.3, three of its parts (pp. 20 and 21):

> **(1′)** Any cylindrical electrical network can be transformed using local electrical transformations (those in Section 2.2 and the electrical R-matrix) into a critical cylindrical electrical network.

> **(2′)** Any two cylindrical electrical networks G and G′ with the same universal response matrices are connected by local electrical equivalences. Furthermore, if G and G′ are both critical, then only star-triangle transformations, and electrical R-matrix transformations are needed.

> **(5′)** The space X of universal response matrices of cylindrical electrical networks has an infinite stratification by X = ⊔C_i where each C_i ≃ ℝ^{d_i}\_{>0} × ℝ^{e_i}\_{≥0} is a semi-closed cell that can be obtained as the set of universal response matrices for a fixed critical network with varying edge weights.

## What is claimed

**The first sentence of (2′) is false as written.** A network with 5 edges and one with 4 edges have the same universal response, and the source's moves never connect them, as long as all conductances stay positive ([NOTE.md](NOTE.md), Theorem 1).

The other results are partial. They depend on how "critical" is read, and most need one or both of these:

- **(H)**: every component of the network meets the boundary. The source does not assume this.
- **(C)**: our separate claimed proof of [part (3′)](../cylindrical-networks-conductance-recovery/README.md), also work in progress.

**Readings.** *(A)*: in the universal cover no wire crosses itself and two wires cross at most once. We think the source means this. *(B)*: wires cross as few times as their paths round the cylinder allow.

| Part | Claim | Needs | Where |
|---|---|---|---|
| (2′), first sentence | false | nothing more | NOTE.md, Theorem 1 |
| (2′), second sentence | false under (B) | nothing more | NOTE.md §1 |
| (2′), second sentence | true under (A) | (H), (C) | NOTE.md, Theorems 2 and 3 |
| (1′) | false under (A) | (C) | NOTE.md §1, Corollary |
| (1′) | true under (B) | (H) | [NOTE2.md](NOTE2.md), Theorem 7 |
| (1′) with one added move, "absorption" | true under (A) | (H) | NOTE2.md, Lemma 5 and Theorem 8 |
| (2′), first sentence, with absorption added | true | (H), (C) | NOTE2.md, Theorem 9 |
| (5′), boundary vertices fixed, at least one present | true under (A), as a disjoint union of cells | (H), (C) | NOTE2.md, Prop. 11; [NOTE3.md](NOTE3.md), Theorem 13 |

Follow-up results, not asked in the source, all needing (H) and (C):

- No bounded number of loops is enough for absorption, and the exact number needed is found ([NOTE4.md](NOTE4.md), Theorem 20; [NOTE6.md](NOTE6.md), Theorem 28).
- The closure of a cell is a finite union of cells (NOTE4.md, Theorem 17). The closure order is graded by dimension but not Eulerian ([NOTE5.md](NOTE5.md), Theorem 22 and Prop. 24).
- That order is given by rank conditions ([NOTE7.md](NOTE7.md), Theorem 36).

## What is not claimed

- **Not a full answer to Conjecture 6.3.** Nothing is claimed without (H) or (C) where the table lists them.
- If moves through networks with *negative* conductances were allowed, the two networks of the counterexample would be connected. We read the conjecture as being about positive networks.
- The introduction of the source (p. 2) states (1′) more loosely, as "electrically equivalent to" a critical network. If that only means "has the same universal response", it is not refuted; under (H) it is true, and that statement is Kenyon's.
- (5′) under reading (B) is not treated. The source does not define "stratification" or a topology on X; we use entrywise convergence and a decomposition into disjoint pieces.
- The journal version of the source was not read.
- That any of this is new.

## Files

- [NOTE.md](NOTE.md) to [NOTE7.md](NOTE7.md): working notes with the proofs. Start with NOTE.md; its §1 is the counterexample and can be checked by hand
- [checks/](checks/README.md): numerical checks of some steps

Some "open" remarks in the notes were taken up later:

| Marked open in | Taken up in |
|---|---|
| NOTE.md §4, items (i) to (iv) | NOTE2.md, NOTE3.md |
| NOTE2.md §5, homeomorphism in (5′) | NOTE3.md, Theorem 13 |
| NOTE3.md, frontier condition | NOTE4.md, Theorem 17 |
| NOTE4.md §2, grading and rank order | NOTE5.md, Theorem 22; NOTE7.md, Theorem 36 |
| NOTE5.md §4, NOTE6.md §5, rank order | NOTE7.md, Prop. 32 and Theorem 36 |

## Background and credit

- **R. Kenyon**, [arXiv:1203.1256](https://arxiv.org/abs/1203.1256), Theorem 5.1, stated first, with a sketch, that every network has the response of one without lenses. What is claimed here for NOTE2.md, Theorem 8, is a complete proof under (H) and an explicit move.
- **T. Lam**, [arXiv:1402.6261](https://arxiv.org/abs/1402.6261) and [arXiv:1406.5671](https://arxiv.org/abs/1406.5671), and **J. Alman, C. Lian and B. Tran**, [arXiv:1309.2697](https://arxiv.org/abs/1309.2697): the disc versions of the results on closures, grading and rank order.
- **H.-C. Chang, A. Cossarini and J. Erickson**, [arXiv:1707.04683](https://arxiv.org/abs/1707.04683), §4.1: the version of NOTE2.md, Theorem 7, without conductances and for closed wires only.
- **T. Lam and P. Pylyavskyy**, [arXiv:1008.1949](https://arxiv.org/abs/1008.1949), Section 8: radii of closed wires, and cells of the same shape for oriented networks.
- **E. Marberg**, [arXiv:1709.07996](https://arxiv.org/abs/1709.07996): a related but different order (see [prior art](PRIOR-ART.md)).
- **D. Jekel**, *Annular Plate Networks* (University of Washington REU report, 2013): removing lenses on the annulus.
