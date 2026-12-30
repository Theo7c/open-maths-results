# Strong shift equivalence of 2 × 2 matrices: a determinant band, and one explicit pair

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer-reviewed; novelty and priority are not established. Research coordinated by Theo7c. See [licensing](../../LICENSE.md).*

## Main result: the band 3t < -det <= 4t

For every trace t >= 1, two nonnegative 2 × 2 integer matrices with trace t and 3t < -det <= 4t that are similar over Z are strong shift equivalent over Z+. See the [note](band-3t-4t.md), the [Lean proof](lean-band/README.md) (AI-written, [reviewed by GPT](reviews/review-gpt-sol-lean-band.md), no human review), its [provenance](BAND-3T-4T-PROVENANCE.md) and the [prior art](BAND-3T-4T-PRIOR-ART.md).

This is one band only. [Another contributor's Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/382907) of the full primitive 2 × 2 problem awaits review of its statement; if confirmed, it covers this band.

## One explicit pair

*26 December 2026. AI-assisted; independently AI-reviewed and checked by exact integer arithmetic. Not Lean-verified. See [provenance](PROVENANCE.md).*

**Statement.** The matrices

    A = [[1,2],[7,3]]   and   B = [[2,3],[5,2]]

are strong shift equivalent over the nonnegative integers Z+. An explicit chain of 10 elementary steps is given below.

This part covers exactly this one pair. See [Scope](#scope) before quoting it.

**Definition.** Two square matrices C, D over Z+ are *elementary* strong shift equivalent if C = RS and D = SR for some (possibly rectangular) matrices R, S over Z+. *Strong shift equivalence* (SSE) is the existence of a finite chain of such steps.

## The certificate

C_1 = A. For each i, C_i = R_i S_i and S_i R_i = C_(i+1). The last product is S_10 R_10 = B. Matrices are lists of rows. The sizes of C_1, ..., C_10, B are 2, 3, 3, 4, 4, 4, 4, 4, 3, 3, 2.

| i | C_i | R_i | S_i |
|---|---|---|---|
| 1 | `[[1,2],[7,3]]` | `[[0,0,1],[1,1,0]]` | `[[2,1],[5,2],[1,2]]` |
| 2 | `[[1,1,2],[2,2,5],[2,2,1]]` | `[[0,1,0],[1,1,0],[0,0,1]]` | `[[1,1,3],[1,1,2],[2,2,1]]` |
| 3 | `[[1,2,3],[1,2,2],[2,4,1]]` | `[[1,2,1,2],[0,2,1,2],[0,1,2,4]]` | `[[0,0,1],[0,0,1],[1,0,0],[0,1,0]]` |
| 4 | `[[0,1,2,4],[0,1,2,4],[1,2,1,2],[0,2,1,2]]` | `[[3,0,2,1],[3,0,2,1],[0,1,1,2],[0,0,1,2]]` | `[[0,0,0,1],[1,0,0,0],[0,0,1,0],[0,1,0,1]]` |
| 5 | `[[0,0,1,2],[3,0,2,1],[0,1,1,2],[3,0,3,3]]` | `[[1,0,0,2],[2,3,0,1],[0,0,1,2],[3,3,0,3]]` | `[[0,0,1,0],[1,0,0,0],[0,1,1,0],[0,0,0,1]]` |
| 6 | `[[0,0,1,2],[1,0,0,2],[2,3,1,3],[3,3,0,3]]` | `[[0,1,2,0],[0,0,1,1],[3,1,1,2],[3,0,0,3]]` | `[[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,0,0,1]]` |
| 7 | `[[0,0,1,1],[3,1,1,2],[3,0,0,3],[3,1,2,3]]` | `[[0,0,1,1],[2,1,1,2],[3,0,0,3],[2,1,2,3]]` | `[[1,0,0,0],[1,1,0,0],[0,0,1,0],[0,0,0,1]]` |
| 8 | `[[0,0,1,1],[2,1,2,3],[3,0,0,3],[2,1,2,3]]` | `[[1,0,0],[0,1,0],[0,0,1],[0,1,0]]` | `[[0,0,1,1],[2,1,2,3],[3,0,0,3]]` |
| 9 | `[[0,1,1],[2,4,2],[3,3,0]]` | `[[1,1,0],[2,2,2],[0,0,3]]` | `[[0,0,1],[0,1,0],[1,1,0]]` |
| 10 | `[[0,0,3],[2,2,2],[3,3,2]]` | `[[3,0],[2,2],[2,3]]` | `[[0,0,1],[1,1,0]]` |
| end | `[[2,3],[5,2]]` = B | | |

The same data is in [certificate.json](certificate.json).

## How to verify

The 20 matrix products are the whole proof. They can be checked by hand, or with Python 3 (standard library only):

    python verify_sse_chain.py

The script checks all sizes, that every entry is a nonnegative integer, every product R_i S_i = C_i and S_i R_i = C_(i+1), and both endpoints literally (no transpose or relabelling). It does this for the chain written in the script and for `certificate.json`, and checks that the two agree. Success ends with a line starting `PASS` and exit code 0. A failed check prints `FAIL` and gives exit code 1.

## Method and attribution

The chain was found by **adapting a mechanism from the work of Emmanuel Jeandel**, *Combinatorial Search for Strong Shift Equivalence*, [arXiv:2609.03567](https://arxiv.org/abs/2609.03567) (2026): the k = 2 case of Theorem 3 there, whose explicit chain is on the paper's [companion page](https://members.loria.fr/EJeandel/sse.html). That chain joins [[1,3],[2,1]] to [[1,6],[1,1]]. Row and column splittings, their inverses (amalgamations) and shear moves are the standard moves listed in section 3.1 of that paper. The idea of the mechanism is not ours.

The shape of the chain here is:

- **Split** (step 3): the third column of C_3 is split as (3,2,1) = (1,0,0) + (2,2,1), which leads from size 3 to size 4.
- **Shear** (steps 4 to 7): elementary shears, up to relabelling, at size 4.
- **Merge** (step 8): rows 2 and 4 of C_8 are equal and are merged, which leads back to size 3.
- Steps 1, 2, 9 and 10 connect these to A and B.

This description is explanation only. The proof is the certificate.

## Background

Similarity over Z is a natural hypothesis here. For P = [[1,1],[3,2]], of determinant -1, one has AP = PB, so A and B are similar over Z. Both have trace 4 and determinant -11.

*Williams' problem* asks when shift equivalence implies strong shift equivalence. For primitive 2x2 matrices over Z+, similarity over Z implies shift equivalence, and whether it implies SSE is stated as open in Jeandel's paper (Problem 2). Two sufficient conditions, for A and B similar over Z, as cited in Theorem 1 of that paper:

- **Baker 1987**: det A >= -tr A.
- **Choe and Shin 1997**: det A >= -2 tr A and |det A| is not prime.

Here det A = -11, while -tr A = -4 and -2 tr A = -8. Also |det A| = 11 is prime. So **neither result applies to this pair**.

## Literature comparison

Searched on 26 December 2026, using public search terms and public pages.

**Result for the exact pair.** It appears in one source we found, as an **unsolved question**: number 475 in the list accompanying the 2000 student project of Jensen and Kristensen (below). We did not find a proof that the pair is SSE, or a proof that it is not, in the sources listed. We did not find the class (trace 4, determinant -11) discussed anywhere else in them.

| Source | What it covers | This pair, or trace 4 and det -11? |
|---|---|---|
| O. Lund Jensen and E. Kristensen, *Strong shift equivalence of 2x2 matrices*, student project, University of Copenhagen, July 2000. [Archived site](https://web.archive.org/web/20040811214602/http://www.math.ku.dk/ma/kurser/symbolskdynamik/) and [list of unsolved questions](https://web.archive.org/web/20040816215303/http://www.math.ku.dk/ma/kurser/symbolskdynamik/unsolved.txt) | All 2x2 matrices with single-digit entries: invariants, and a search using 2x2 factors. 496 questions left unsolved | **Yes, as unsolved.** Entry "475 - 1" is 1273, 3721, 1723, 3271 and entry "475 - 2" is 2352, 2532 (abcd means [[a,b],[c,d]]). So A and B were in two groups that the invariants used did not separate and the search did not join |
| O. Lund Jensen, *Symbolic dynamic systems and their invariants*, Master's thesis, University of Copenhagen, 2002. [Archived site](https://web.archive.org/web/20070612053151/http://www.math.ku.dk/symbdyn/welcome.html) | Database of irreducible 2x2 matrices with entry sum at most 25, with a search extended to 3x3 matrices of entry sum at most 15 | A and B (entry sums 13 and 12) are within its stated range. The original site is offline and its query results are not archived, so **we could not see what it recorded for this pair**. Text searches of the thesis did not find the pair |
| S. Eilers and I. Kiming, *On some new invariants for shift equivalence for shifts of finite type*, J. Number Theory 132 (2012), 502-510, [arXiv:0809.2713](https://arxiv.org/abs/0809.2713) | A computable invariant that can disprove SSE, tested on the database above | Range includes the pair. The paper prints only a few examples, and this pair is not among them. It reports that some questions remain unanswered, without listing them |
| E. Jeandel, [arXiv:2609.03567](https://arxiv.org/abs/2609.03567) (2026), and [companion data](https://members.loria.fr/EJeandel/sse.html) | Baker's matrices for k <= 10 and k = 12; the families of Theorem 3; [[1,n],[2,1]] and [[1,2n],[1,1]] for odd n < 50 with four exceptions; Ashley's 8x8 matrix | No. The numerical 2x2 examples have trace 2, and no member of the Theorem 3 families has trace 4 and determinant -11 (checked outside this release). Source of the method used here |
| K. A. Baker, *Strong shift equivalence of 2x2 matrices of non-negative integers*, Ergodic Theory Dynam. Systems 3 (1983), 501-508 | Positive 2x2 matrices, similar over Z, with determinant >= 0 | Not covered (determinant is negative). Abstract and citations only |
| K. A. Baker, *Strong shift equivalence and shear adjacency of nonnegative square integer matrices*, Linear Algebra Appl. 93 (1987), 131-147 | det >= -tr, as cited by Jeandel; shear adjacency | Not covered by that theorem. Full text not seen, so we cannot exclude a mention among its examples |
| G. H. Choe and S. Shin, *Strong shift equivalence of 2 by 2 non-negative integral matrices*, Mathematika 44 (1997), 302-312 | Similar over Z, -2 tr <= det < -tr, with \|det\| not prime | Not covered, on both conditions. Abstract only |
| M. Boyle, *Open problems in symbolic dynamics*, Contemp. Math. 469 (2008), 69-118 | Survey. Asks whether 2x2 matrices that are shift equivalent over Z+, with determinant less than -1, must be SSE | This pair is an instance of that question. The pair itself was not found in the text |
| M. Boyle and S. Schmieding, *Symbolic dynamics and the stable algebra of matrices*, [arXiv:2006.01051](https://arxiv.org/abs/2006.01051) | Survey, including Baker's 1983 theorem | Not found |
| M. Boyle, K. H. Kim and F. W. Roush, *Path methods for strong shift equivalence of positive matrices*, [arXiv:1209.5096](https://arxiv.org/abs/1209.5096) | SSE of positive matrices by path methods | Not found |
| K. L. Merdy, *Arbitrary-Lag Obstruction to Positive Strong Shift Equivalence over Z+[t] and the Polynomial Baker Problem*, [Zenodo preprint](https://doi.org/10.5281/zenodo.22838469) (2026) | Baker's matrices over Z+[t]. Its abstract says it does not decide any integer case | No. Abstract only |

**Limits of the search.** It is not exhaustive. Search engines handle literal matrices poorly. The full texts of both Baker papers and of Choe and Shin were not read. "Not found" for the two surveys, the path-methods paper and the thesis means an automated search of extracted text, not a full reading. The 2002 database could not be queried, and its relevant entry is unknown. Unpublished or unindexed work would be missed. We make **no assertion of novelty**, only that we did not find a resolution in the sources listed.

## Scope

- **One pair only**: [[1,2],[7,3]] and [[2,3],[5,2]].
- This is **not** a proof that similar 2x2 matrices over Z+ are always SSE. That question is not settled here.
- This is **not** a proof of any statement in the Left to Solve registry. In particular it does not prove hypothesis H2 of the reduction `similar-2x2-implies-sse.R1`. H2 is a universal statement about a whole range of matrices; this pair is a single instance in that range.
- The chain is **not claimed to be minimal** (neither in step count nor in intermediate matrix size).
- No novelty or priority is claimed.
- This certificate has not been formally verified in Lean. The [band result](band-3t-4t.md) has been, but it does not cover this pair: for trace 4 the band is 12 < -det <= 16, and here -det = 11.
