# Prior art

28 December 2026. A bounded search, not a novelty finding. "Nothing found" does not mean "new".

**Outcome.** No earlier proof of the conjecture in general, stated or implied, found in what could be opened. One family of star-shaped cases already follows from Widom's 1969 theorems (below). One work that matters could not be read.

| Source | What it has, and why it is not an answer |
|---|---|
| [arXiv:2312.12992](https://arxiv.org/abs/2312.12992) | states the conjecture as open; intervals, stars, connected quadratic preimages |
| Papers citing it (OpenAlex, Semantic Scholar) | real-line sets, a circular arc, Jordan regions, algorithms; judged mostly by title, none seen to treat trees |
| H. Widom, Adv. Math. 3 (1969), 127-232, read 28 December 2026 (sections on Chebyshev polynomials and arcs) | see below: curves and arcs that do not touch; no branched sets directly, but one star family follows by symmetry |
| [Totik](https://www.math.u-szeged.hu/pot/7Chebyshevongeneralsets.pdf), 2014 | liminf > 1 only |
| Totik-Varga, 2015, as quoted in [arXiv:2411.14175](https://arxiv.org/abs/2411.14175) | a bound, not the constant 2 |
| [arXiv:2608.13445](https://arxiv.org/abs/2608.13445) | a single analytic Jordan arc |
| [arXiv:2509.22588](https://arxiv.org/abs/2509.22588) | closed curves, not trees |
| [arXiv:2608.17321](https://arxiv.org/abs/2608.17321), arXiv 2602.05428 and other recent listings | real sets, circular arcs, Jordan regions, Riemann surfaces |
| AI and open-problem repositories; [BoundlessResearch PR 1464](https://github.com/BoundlessResearch/OpenProblems/pull/1464) | the last posts the conjecture and marks it open |
| DataCite, Zenodo, Palomar, Hexagon, aiXiv | no proof seen (titles and snippets) |

**Widom 1969.** Read from a supplied copy (text layer, with page images for pages 205, 210 and 211).

- His sets are finitely many mutually exterior Jordan curves and arcs of class C^{2+} (pages 136 and 204). A tree with a branch point is neither, and cutting it into arcs makes the arcs meet. So P^{-1}([-2,2]) with a branch point is outside his hypotheses.
- Section 11, page 205: that an arc doubles the constant is stated as a conjecture ("nothing but conjectures"), which he proves only for unions of real intervals. For the interval, M_n = 2 C^n is classical.
- Theorem 11.4, page 210: for C^{2+} curves and arcs and a weight that is bounded above, upper semicontinuous and log-integrable, M_n <= (2 + o(1)) C^n mu_n. For a single smooth arc with weight 1 this gives limsup <= 2.
- Theorem 11.5, page 211: the asymptotics of the weighted sup norms for real intervals, with a Riemann integrable weight bounded away from zero. Remarks after it and at the end of section 12 say the lower bound his method gives for arcs has a factor smaller than 2.
- Corollary 11.3 and section 12 (Theorem 12.3) give Faber and orthogonal polynomial asymptotics, not the Chebyshev constant.
- For our sets: E is connected with connected complement. If it is a single arc, every critical point of P is simple with value -2 or 2, and then P is an affine Chebyshev polynomial and E is a segment (our inference). Otherwise E has a branch point or a crossing, so the theorems do not apply to E directly.
- **They do apply through symmetry to one family** (noticed by the reviewer of this comparison; same-family, Claude): E = {z : z^m in I}, where m >= 2 and I = [c-2, c+2] with |c| <= 2. Uniqueness gives T_n(z) = z^l q(z^m) with n = km + l, 0 <= l < m, so ||T_n||_E is a weighted Chebyshev norm on I with weight |x|^a, a = l/m, and the integral of log|x| against the equilibrium measure of I is 0. Theorem 11.4 gives limsup <= 2. Theorem 11.5 gives liminf >= 2: directly if a = 0, and for a > 0 with the weight min(|x|^(a-1), K) applied to x q(x), then K to infinity.
- The family contains symmetric stars (already credited) and also off-centre ones, including Shabat cases such as P = z^9 + 3z^6 - 2, where E = {z^3 in [-3,1]}. We did not check whether the source covers these separately. We know of no such reduction for general trees.

**Also tried on 28 December 2026.** One web search for MathOverflow and Math.SE threads on the conjecture: none found. One request to Semantic Scholar for citing papers: refused (429), not retried.

**Not opened or not searched.**

- **G. Alpan, "Lower Bounds for Extremal Polynomials" (2026), doi 10.1007/978-3-031-93279-3_18:** not read (publisher error 503; no open copy found). Only an abstract was seen, describing a survey and a Cantor-set result. **This is the main remaining risk, for the lower bound.**
- The journal version of the source: the open-access final text was read in the 31 December 2026 review (no longer a gap).
- Known only through what other papers say about them: Peherstorfer and Steinbauer (2001), Thiran and Detaille, Totik (Acta Math. 2001), Totik and Varga (2015), and papers of Andrievskii.
- Recent arXiv listings were not gone through one by one: the arXiv search service refused the requests (429). OpenAlex, DataCite and web searches were used instead.
- GitHub code search was narrowed to the paper number, "Shabat polynomial" and one title phrase; broader phrases were searched in repositories and issues only. Of 127 code hits for "Shabat polynomial", the 100 the search tool can list were all opened: none mentions the source paper or its authors' conjecture (one file contains the unrelated physics term "Widom scaling"). The other 27 were not reachable. A later code search for "Widom factors" (43 hits) and its issue hits (8) were all opened: feeds, seminar lists and work on other sets (real sets, circular arcs, lemniscatic arcs, Riemann surfaces); no proof of the conjecture seen. Long files were searched by keyword, not read through. A last check on 28 December, 23:28 UTC: the paper number has 13 code hits (the author's publication page, a list of abstracts, and data tables that contain the digits by chance), and "Shabat Chebyshev Widom" has none in repositories or issues; that phrase was not searched in code. The listing in BoundlessResearch still shows the conjecture as open.
- MathOverflow was not properly searched; a local mirror search was incomplete; Google Scholar and MathSciNet were not available.
