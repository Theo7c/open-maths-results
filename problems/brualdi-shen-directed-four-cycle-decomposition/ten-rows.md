# Directed 4-cycles in Eulerian orientations of K_{10,n}

**AI-assisted and computer-assisted work in progress, 27 December 2026. Not checked by a human mathematician, not peer reviewed. [Formalised in Lean 4](ten-rows/lean-d8/README.md), but the certificate evaluation there uses `native_decide`, so it trusts Lean's compiler and is not a purely kernel-checked proof. Novelty is not established and no priority is claimed.** This is a partial case of the Brualdi-Shen problem; the general case (all m and n) is not proved here.

## Claim

**Theorem (computer-assisted).** For every even n, the arcs of every Eulerian orientation of K_{10,n} can be partitioned into directed 4-cycles.

It follows from a slightly more general statement about eight rows.

**D(8).** Let W be any matrix with 8 rows, entries +1 or -1, every row sum 0 and every column sum in {-2, 0, 2}. Then one can delete two entries of the majority sign from each column with non-zero sum (and none from other columns), with equally many +1 and -1 deleted entries in every row, so that the remaining entries split into alternating rectangles (two rows, two columns, signs `+-` / `-+`).

## Reduction from D(8) to ten rows

A tiling of a 10 by n matrix by alternating rectangles, with all line sums 0, is the same as a partition of the arcs into directed 4-cycles. Choose two rows a and b. The other eight rows form a matrix W as in D(8): each row sum is 0, and column j of W has sum minus (a_j + b_j), which is -2, 0 or 2. Take the deletions and tiling of W given by D(8).

- **Columns where a_j and b_j differ.** Nothing is deleted from W there. Since rows a and b both sum to 0, there are as many columns with (a_j, b_j) = (+1, -1) as with (-1, +1). Pair them: each pair is a rectangle on rows a and b.
- **Columns where a_j = b_j = t.** Two entries of sign -t were deleted from W. Every row r of W has as many deleted +1 as deleted -1 entries, so pair them: (r, j) with (r, k), of opposite signs. Then column k has a_k = b_k = -t. Draw an edge between columns j and k for each such pair. Every column of this kind has degree 2, and edges join columns of opposite t, so the graph is a union of even cycles (double edges allowed). Colour the edges of each cycle alternately a and b. An edge jk of colour a, coming from row r, gives the alternating rectangle on rows r, a and columns j, k; similarly for b. Each of (a, j) and (b, j) is used exactly once.

Together with the tiling of W this tiles all ten rows.

## How D(8) is proved

Write a column as v = (s, w_1, ..., w_8) with s = -(w_1 + ... + w_8)/2. There are 182 column types. In each column, match every +1 unit to a -1 unit, where the extra coordinate s counts as two units of its sign when non-zero. Treat s as a ninth row. For each pair of these nine rows, the **net** is the number of matched paths one way minus the number the other way. A set of columns has a solution when matchings can be chosen whose nets sum to zero. Then paths in opposite directions pair into rectangles (they lie in different columns). A path between the ninth row and an ordinary row is a deletion in that row, so zero net there means equally many +1 and -1 deletions: this is exactly D(8).

Column order does not matter; the eight ordinary rows can be permuted and all signs can be reversed.

Suppose some balanced multiset A of columns has no solution and take one of least width. The certificate excludes it using:

- **Z.** No proper non-empty part of A sums to zero (otherwise both parts are smaller and balanced).
- **R.** A contains no submultiset G of more than one column that can be replaced by a single column t with the same sum, where every attainable net of t is also attainable by G. Solve the smaller balanced array and use a matching of G with the net chosen for t.
- **F.** A contains no balanced submultiset with a zero-net matching. If it is all of A, that matching solves A. Otherwise its balanced complement is smaller and its solution combines with the witness.
- **S.** If an integer linear functional f is positive on the sum of a part H, then A minus H contains a column with f < 0.
- **L.** The starting sets below are numbered. Choose the least-numbered one that occurs in A, up to the symmetries; no lower-numbered one occurs anywhere in A.

Start from a column occurrence of A. At each listed state of width 1, 2 or 3, S requires an extension. The checker verifies that each possible negative type either has a Z or F reason or leads, up to symmetry, to a listed state of the next width or to one of the 259 four-column roots. Thus A contains a listed root. Choose its least root ID as in L.

In the tree for that root, each node represents a submultiset H and carries a list of types absent from the remaining columns. Child orbits use row swaps that fix every column of H and preserve the inherited exclusions. If any child orbit occurs among the remaining columns, take the first such orbit and relabel its chosen occurrence to the child representative. The earlier orbits are absent, as required by that child's exclusions. If no child orbit occurs, S requires a negative type outside the inherited exclusions and child orbits, and the checker verifies a Z, R, F or L reason excluding each such type. This closes the leaves and proves by induction that no root tree can occur under its exclusions.

The Rust search program produces certificates. The Python checker validates the certificate steps with integer arithmetic and uses SHA-256 digests to identify shared headers and memoize checked witness records. The proof uses the checker and the argument above.

## Reproduce

Python 3, standard library only. The 259 certificate files (about 105 MB) are attached to the repository release [`d8-certificates-20261227`](https://github.com/Theo7c/open-maths-results/releases/tag/d8-certificates-20261227) as `d8-certificates.tar`, SHA-256 `d2de234f82e76f09f56087af53f0b3a6d9f15a7022a82031e30b9b06cd6e013e`.

Download `d8-certificates.tar` into `ten-rows/`, check its SHA-256 against the value above, and run the following commands there.

    mkdir certs
    tar -xf d8-certificates.tar -C certs
    (cd certs && sha256sum -c --quiet ../certificates.sha256)
    python3 check_all_v3.py certs

Run without `-O`. Success ends with `ALL 259 ROOTS PASS => D(8) VERIFIED for all n` and exit code 0. Expect roughly 10 to 20 minutes on a desktop processor, one core.

## Checking and limits

- A full run of all 259 files with the earlier driver (`check_all_v2.py`, fresh, no saved results) passed: 1,022,353 sets checked. The same `check_tree_v2.py` is used by the published driver.
- One AI review by a different model family (GPT) re-derived the reduction, regenerated the 259 starting sets independently, checked the checker line by line, rejected 20 damaged certificates, and verified a small sample of trees and witnesses. Its verdict was "holds with fix": the earlier driver could trust saved results. `check_all_v3.py` removes that feature. The review did not run the full check, did not verify every tree independently, and did not read the text of this page.
- A second GPT review then read this page (commit `1137cf1`), re-derived the reduction from eight rows to ten, and ran the released checker on the released files: all 259 passed. Its verdict was "holds with fix" for the page wording only (the rules R and F, how the trees cover all extensions, and the download step). Its replacement wording is now in the text above.
- The [Lean formalisation](ten-rows/lean-d8/README.md) re-implements the checker rules and reads the same certificates. It was written by the same model family (Claude), so it is not an independent human or cross-family implementation. It was built from the released certificates; its final theorems trust Lean's compiler through `native_decide`.
- No human review.

## Related work

- This repository's [K_{8,n} note](README.md) (Lean-verified) covers part size 8 only.
- D. Li and B. Wang, [arXiv:2612.27174v2](https://arxiv.org/abs/2612.27174v2), Theorem 1.3, prove exact decomposition when m <= 6 or n >= 2m^7. For m = 10 that covers n in {2, 4, 6} (parts exchanged) and n >= 20,000,000. Their path pairing and net cancellation ideas precede this note's use of them.
- R. Del Valle Vega, [EJGTA 3 (2015)](https://ejgta.org/index.php/ejgta/article/view/108), treats the balanced case m = n, which includes K_{10,10}. We did not verify its statement or proof.
- Problem: R. Brualdi and J. Shen, [doi:10.1006/jctb.2001.2094](https://doi.org/10.1006/jctb.2001.2094); earlier asymptotic bounds by R. Yuster, [arXiv:math/0310411](https://arxiv.org/abs/math/0310411).

A targeted search found no public proof of the all-n statement for K_{10,n}. The search was limited, so this does not establish priority.

## Credit and reuse

Research coordinated by **Theo7c**; argument, programs and review are AI-assisted (Claude and GPT models). Text: CC BY 4.0. Code and certificates: Apache 2.0. Reports of a gap, a counterexample or earlier literature are welcome.
