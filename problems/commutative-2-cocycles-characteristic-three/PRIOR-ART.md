# Prior art and earlier-work checks (28 and 30 December 2026)

Summary: **no earlier proof or disproof of the full Conjecture 3.3 was found in the sources listed. One earlier partial result was found. This does not establish that the result is new.**

## Earlier partial result

google-deepmind/formal-papers, `PaperLib/Algebra/Lie/DeltaDerivation/SpecialLinear.lean`, theorem `deltaDerivationSubmodule_inv_two_eq_span_id` (in the public history since 4 December 2026): over any field with 2 ≠ 0 and for n >= 3, every 1/2-derivation of sl_n is scalar.

In characteristic 3, -1 = 1/2. If 3 does not divide n, the trace form on sl_n is nondegenerate, so a commutative 2-cocycle has the form tr(D(x)y) with D a 1/2-derivation, and hence is a multiple of tr(xy). So Conjecture 3.3 for sl_n, n >= 3 not divisible by 3, is a short corollary. This deduction is ours; the file does not mention the conjecture. We read the statement and hypotheses but did not compile the file. It does not cover sl_n or psl_n with 3 dividing n, or types B, C, D, E, F, G. Whether other files of that repository cover more was not fully checked. Its file `Lie/Cohomology/CommutativeTwoCocycle.lean` treats characteristic 0 only.

## Added 30 December 2026 (release review)

- Ansari and Almotairi, AIMS Mathematics 11 (2026) 41777-41807 (https://doi.org/10.3934/math.20261604), Corollary 7.7: Lie antiderivations of full matrix algebras of size n >= 3 in characteristic 3 are X -> cX + k tr(X) I. When 3 does not divide n this gives both clauses for sl_n. It overlaps the special-linear cases above and does not treat n divisible by 3 or the other types.
- The normalised integral invariant form is earlier work: Garibaldi, Vanishing of trace forms in low characteristics (https://msp.org/ant/2009/3-5/ant-v3-n5-p03-s.pdf), Definition 3.1 and section 4.3, crediting Gross-Nebe; Lemma 5.2 covers its integrality for SL_9/mu_3.
- Further searches (all Semantic Scholar citing titles, selected nearby results, GitHub issues and pull requests) found no earlier general resolution. Most citing papers were not read in full.

## What was checked

- **The source.** arXiv:0907.4780v7 and the author's website copy of 26 December 2020: a conjecture in both. The later survey arXiv:1608.05863 does not mention it.
- **Dzhumadil'daev, "Algebras with skew-symmetric identity of degree 3"** (J. Math. Sci. 161 (2009) 11-30): sections 6.2-6.4 read in an archived author copy. In characteristic 3 it shows that invariant forms are cocycles, and that sl(2) has a 5-dimensional space of cocycles. It cites the classical case for characteristic other than 2 and 3.
- **Dzhumadil'daev and Bakirova, Russian Math. Surveys 63:4 (2008) 776-777**, the announcement of their 2009 paper: read in full. Theorem 1 assumes characteristic other than 2 and 3.
- **arXiv:1907.03690**, section 4, describes the 2009 paper as covering "characteristic > 2". We take this as loose wording: in characteristic 3 the invariant form is a nonzero cocycle, and the 2008 theorem excludes 3.
- **Citing papers.** Lists from Semantic Scholar (31 titles) and OpenCitations, and a zbMATH search: no title concerns characteristic 3. The characteristic assumed was checked in the text of 0907.2034, 1108.5950, 1307.1858, 2509.14695, 2604.26115 and 2611.17683, and several more were searched for the term: no result on this question. The others were seen by title only.
- **Related work.** arXiv:2610.25056 (Hom-Lie structures on simple Lie algebras) assumes characteristic other than 2 and 3. Filippov's 1999 theorem on 1/2-derivations needs 1/6 in the ground ring, according to secondary sources, so it does not apply in characteristic 3.
- **Deposits, registries and forums.** DataCite, Hexagon, Palomar, conjectures.io, the front page of mathdiscoveries.org, MathOverflow and Mathematics Stack Exchange, and general web searches: nothing relevant.
- **Public collections of AI-written mathematics.** About twenty repositories were searched in full text on their default branch, and six larger ones by file path only: nothing relevant.
- **GitHub repositories, issues and pull requests**, by arXiv number, phrase and author name: nothing on this conjecture.

GitHub code search (28 Dec 2026, complete: every search answered; the two wide phrases "commutative 2-cocycles" and "Zusmanovich cocycles" were searched in repositories and issues only, not in code). Every hit opened:
- A Lean file on commutative 2-cocycles in a public formal-papers repository (`CommutativeTwoCocycle.lean` and its annotation file) cites this paper. It proves the nonzero sl(2) witness over any nontrivial commutative ring (characteristic 3 included) and the vanishing statement over algebraically closed fields of characteristic zero. Its general vanishing theorem is in characteristic zero.
- The TeX source of An, Tan and Yan, *Structure of non-solvable cyclic metric Lie algebras* (arXiv:2509.14695), sits in a paper corpus. It calls these forms "commutative 2-cocycles". Its general setting assumes characteristic other than 2 and 3, a Levi decomposition and complete reducibility; its main classification is over the real or complex numbers. Characteristic 3 is not treated.
- Hits by number for "0907.4780" (data files, logs and benchmarks) are digit-string coincidences. The issue and pull-request hits for "commutative 2-cocycle(s)" are on other topics: group-cohomology and Lazard symmetric 2-cocycle lemmas in Lean, central extensions of groups, a MathOverflow formalisation review on twisted group algebras, and paper-feed and review-site lists.
- Result: no answer to Conjecture 3.3 found on GitHub. This does not show the problem is open.

## Not opened or not searched

- Dzhumadil'daev and Bakirova, "Simple two-sided anti-Lie-admissible algebras", J. Math. Sci. 161 (2009) 31-36: the full text could not be opened. Only its 2008 announcement was read, plus the abstract through a search summary; both exclude characteristics 2 and 3.
- Filippov's 1999 paper: original not read.
- Most citing papers beyond their titles. The OpenAlex list was not available, and Google Scholar gave no readable results.
- The contents of the larger AI-mathematics repositories (searched by path only, and some file lists were cut off), branches other than the default, and PDFs inside repositories. A few collections were not searched at all, and one was no longer available.
- Prove2Me: the page could not be read.
- MathSciNet.
