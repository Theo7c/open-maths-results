# Results in detail

Every note in this repository, with its exact claim, how it was checked and what stays open. For a short overview see the [front page](../README.md).

**No human mathematician has checked any of these notes.** They are AI-assisted and not peer reviewed. Only the statements marked as Lean-verified have been formally checked. Novelty is not established and no priority is claimed.

## All notes

| Note | Claim | Catalogue ID ([Left to Solve](https://lefttosolve.com)) | Relation to the catalogue entry |
|---|---|---|---|
| [Random projection products](../problems/mo-485413-large-power/README.md) | ordered limit, below | [`mo-485413-large-power`](https://lefttosolve.com/p/mo-485413-large-power) | **full registry statement, [Lean-verified](../problems/mo-485413-large-power/lean/README.md)** |
| [Ritz-value sine bound, k = 3](../problems/g-knyazev-argentati-sine/README.md) | sine bound for 3-dimensional subspaces | [`g-knyazev-argentati-sine`](https://lefttosolve.com/p/g-knyazev-argentati-sine) | **partial**, [Lean-verified](../problems/g-knyazev-argentati-sine/lean/README.md): the entry asks for every k |
| [Ritz-value sine bound, at most one sign change](../problems/g-knyazev-argentati-sine/one-sign-change.md) | every k, for selected changes that change sign at most once in index order; the full sum (m = k), and m <= 2 without any sign condition, are Lean-verified | [`g-knyazev-argentati-sine`](https://lefttosolve.com/p/g-knyazev-argentati-sine) | **partial**: full sum [Lean-verified](../problems/g-knyazev-argentati-sine/lean-one-sign-change/README.md), sums of the one or two largest changes [Lean-verified](../problems/g-knyazev-argentati-sine/lean-top-two/README.md), other selected partial sums paper-reviewed by AI only; the entry asks for every sign pattern |
| [Ritz-value sine bound, up to three changes](../problems/g-knyazev-argentati-sine/three-changes.md) | every k: the sum of the m largest changes, for m <= 3 | [`g-knyazev-argentati-sine`](https://lefttosolve.com/p/g-knyazev-argentati-sine) | **partial**: [Lean-verified](../problems/g-knyazev-argentati-sine/lean-three-changes/README.md) for m <= 3 and every k; the entry asks for every m <= k |
| [Directed 4-cycles, part size 8](../problems/brualdi-shen-directed-four-cycle-decomposition/README.md) | every Eulerian orientation of K_{8,n}, n even, decomposes into directed 4-cycles (computer-assisted) | [`brualdi-shen-directed-four-cycle-decomposition`](https://lefttosolve.com/p/brualdi-shen-directed-four-cycle-decomposition) | **partial**: the entry asks for all m and n |
| [Directed 4-cycles, part size 10](../problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows.md) | every Eulerian orientation of K_{10,n}, n even, decomposes into directed 4-cycles (computer-assisted) | [`brualdi-shen-directed-four-cycle-decomposition`](https://lefttosolve.com/p/brualdi-shen-directed-four-cycle-decomposition) | **partial**, reviewed by AI only, [formalised in Lean](../problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows/lean-d8/README.md) using `native_decide`: the entry asks for all m and n |
| [Floating-body homothety, symmetric plane](../problems/floating-body-homothety-conjecture/README.md) | centrally symmetric planar single-level homothety implies ellipse | [`floating-body-homothety-conjecture`](https://lefttosolve.com/p/floating-body-homothety-conjecture) | **partial**, [Lean-verified](../problems/floating-body-homothety-conjecture/lean/README.md): the entry asks for all dimensions |
| [Floating-body homothety, three symmetric classes](../problems/floating-body-homothety-conjecture/symmetric-classes.md) | single-level homothety implies ellipsoid for three classes of highly symmetric bodies in dimensions 4 and up | [`floating-body-homothety-conjecture`](https://lefttosolve.com/p/floating-body-homothety-conjecture) | **partial**, paper-reviewed by AI, not Lean-verified |
| [Floating-body homothety, cube symmetry](../problems/floating-body-homothety-conjecture/cube-symmetry-wider-range.md) | dimension 3: single-level homothety with ratio between 0.296 and 3/4 implies ball for bodies with all symmetries of a cube (computer-assisted) | [`floating-body-homothety-conjecture`](https://lefttosolve.com/p/floating-body-homothety-conjecture) | **partial**, paper-reviewed by AI, not Lean-verified: other ratios stay open |
| [Floating-body homothety, dimension 3](../problems/floating-body-homothety-conjecture/three-dimensional-wider-range.md) | centrally symmetric bodies, dimension 3: single-level homothety with ratio between 0.440 and 0.722, or cut-off volume between 6.3% and 18.59%, implies ellipsoid (computer-assisted); [extended](../problems/floating-body-homothety-conjecture/three-dimensional-extended-range.md) to ratios 0.390 to 0.760, cut-off volume 6.3% to 21.49% | [`floating-body-homothety-conjecture`](https://lefttosolve.com/p/floating-body-homothety-conjecture) | **partial**, paper-reviewed by AI, not Lean-verified: other ratios and dimensions stay open |
| [Strong shift equivalence: one trace-4 pair](../problems/similar-2x2-implies-sse/README.md) | explicit ten-step certificate for two nonnegative integer matrices | [`similar-2x2-implies-sse`](https://lefttosolve.com/p/similar-2x2-implies-sse) | **one instance only**, exact integer check and AI-reviewed; not a registry proof or Lean-verified |
| [Strong shift equivalence, band 3t < -det <= 4t](../problems/similar-2x2-implies-sse/band-3t-4t.md) | for every trace t, similar nonnegative 2x2 integer matrices with 3t < -det <= 4t are SSE (computer-assisted for t <= 21) | [`similar-2x2-implies-sse`](https://lefttosolve.com/p/similar-2x2-implies-sse) | **partial**, [Lean-verified](../problems/similar-2x2-implies-sse/lean-band/README.md): the entry asks for every determinant |
| [Discrete Lane–Emden, two solutions](../problems/discrete-lane-emden-critical-exponent-zd/README.md) | at least two positive fast-decaying solutions for exponents just below the Sobolev exponent, d >= 3 | [`discrete-lane-emden-critical-exponent-zd`](https://lefttosolve.com/p/discrete-lane-emden-critical-exponent-zd) | **related partial result**, paper-reviewed by AI, not Lean-verified: the entry asks a different question |
| [Caputo potential from one spectrum, order 9/5](../problems/caputo-one-spectrum-order-nine-fifths/README.md) | a nonzero potential with the same complex Dirichlet spectrum as zero | AIM problem 397 (MColbrook/AIM), not Left to Solve | **preliminary solution claim**, submitted to AIM ([issue 321](https://github.com/MColbrook/AIM/issues/321), [pull request 322](https://github.com/MColbrook/AIM/pull/322)), not accepted or checked by AIM; checked in Lean (see its VERIFICATION.md), reviewed only by AI (GPT, Gemini and Claude Opus 5.6, the last from the same family as the author), not peer reviewed |
| [Mojallal Question 6.3: zero-forcing forts](../problems/mojallal-2026-q63-zero-forcing-forts/README.md) | a 43-vertex graph with Z = Z* = 3 and ft = 1, hence 2 ft < Z | [arXiv:2612.08785v1, Question 6.3](https://arxiv.org/html/2612.08785v1#S6.Thmtheorem3) (not a registry entry) | **counterexample to the full stated question**, [Lean-verified](../problems/mojallal-2026-q63-zero-forcing-forts/lean/ZF63Main.lean); AI review only, no established novelty |
| [Robin eigenvalue and the disc](../problems/robin-disc-conjecture/README.md) (work in progress) | thin triangles beat the disc for area times first Robin eigenvalue with parameter α/perimeter, for every α < 0 and 0 < α < 21.2997 | [arXiv:1811.05573v2](https://arxiv.org/abs/1811.05573v2), Section 1, and [arXiv:1905.07658](https://arxiv.org/abs/1905.07658), Conjecture D (not a registry entry) | **claimed counterexample** to the conjecture as stated; α = 1 is [Lean-verified](../problems/robin-disc-conjecture/lean/README.md), the rest is paper-reviewed by AI |
| [Constant Neumann data](../problems/constant-neumann-data-2211-15110/README.md) (work in progress) | convex sectors and other convex domains violate both conjectures of the source (computer-assisted at some steps) | [`arxiv-2211.15110`](https://lefttosolve.com/p/arxiv-2211.15110) | **claimed counterexamples** to the conjectures as worded in arXiv v2; paper-reviewed by AI, not Lean-verified; the entry's formal Lean statement is a different one and is not addressed |
| [Biorderable weakly branch group](../problems/biorderable-weakly-branch-group/README.md) (work in progress) | a countable biorderable weakly branch group exists on every rooted tree whose vertices on each level have the same finite number, at least two, of children | [arXiv:2612.40770v1](https://arxiv.org/abs/2612.40770v1), Question 7; also listed at [Is It Solved](https://isitsolved.com/posed) (no Left to Solve entry found) | **claimed answer (yes)** to the question as worded; the group is not finitely generated; paper-reviewed by AI, not Lean-verified |
| [Cubic with a three-factor second iterate](../problems/newly-reducible-cubic-three-factors/README.md) (work in progress) | an explicit irreducible cubic f over Q for which f(f(x)) is a product of three distinct irreducible cubics | [arXiv:2008.01222v1](https://arxiv.org/abs/2008.01222v1), Question 1.9 (the Left to Solve entry [`arxiv-2008.01222`](https://lefttosolve.com/p/arxiv-2008.01222) is a different statement from the same paper) | **claimed answer (yes)**; f has fractional coefficients and is not monic; can be checked by multiplying out; paper-reviewed by AI, not Lean-verified |
| [Stable norms on real matrices](../problems/goldberg-stable-norms-real-matrices/README.md) (work in progress) | a norm on real n × n matrices is stable if and only if it is spectrally dominant, for every n | M. Goldberg, [Electron. J. Linear Algebra 17 (2008) 359–375](https://doi.org/10.13001/1081-3810.1269), Section 3 (Left to Solve not searched for it) | **claimed proof** of the conjecture as worded; the constant is far from sharp; paper-reviewed by AI, not Lean-verified |
| [Colouring graphs with no long path or diamond](../problems/pt-diamond-free-additive-chromatic-bound/README.md) (work in progress) | for every t ≥ 4 there is a constant c_t with χ ≤ ω + c_t for every {P_t, diamond}-free graph | [arXiv:2611.03083v1](https://arxiv.org/abs/2611.03083v1), Problem 1.4 (no Left to Solve entry under the paper's number) | **claimed answer (yes)**; existence only, the constant is enormous; paper-reviewed by AI, not Lean-verified |
| [Uniform witness families, d = 2s − 1](../problems/uniform-witness-families-boundary-case/README.md) (work in progress) | for each fixed s ≥ 2, W_{2s−1,s}(n) = binom(n−1, 2s−1) for all sufficiently large n | [arXiv:2606.24776v1](https://arxiv.org/abs/2606.24776v1), "Some remarks" (no Left to Solve entry under the paper's number) | **claimed answer** (the bound cannot be exceeded for infinitely many n); no explicit threshold for n; paper-reviewed by AI, not Lean-verified |

Rows 1, 2, 3 and 5 concern three entries that were listed as open, with no verified solution, when checked on 25 December 2026. For the floating-body entry, the all-dimensional statement and statement-only PR were checked on 26 December. We have not submitted these notes to that catalogue. Two separate Lean pieces on strong shift equivalence by us were merged there on 26 December: a reduction ([PR 376123](https://github.com/lefttosolve2/open-math-agents/pull/376123)) and a proof of one of its two subproblems ([PR 377416](https://github.com/lefttosolve2/open-math-agents/pull/377416)). Neither settles the entry. **Update, 26 December:** an independent proof of the random-projection entry by another author, @pankajarm, has since been merged there ([PR 375137](https://github.com/lefttosolve2/open-math-agents/pull/375137)), followed by another by @mjkang-estrella ([PR 373732](https://github.com/lefttosolve2/open-math-agents/pull/373732)); we claim no catalogue credit for it.

## Problem by problem

### 1. Random projection products

**Assumptions.** v_1, ..., v_d are independent, uniformly random unit vectors in real d-dimensional space, and A = (I - v_d v_d^T) ... (I - v_1 v_1^T).

**Claim.** With probability 1 - O(d^(-1/4) (log d)^(1/2)), A has a simple real eigenvalue in (0, 1) strictly larger in modulus than every other eigenvalue. Consequently

    lim (d -> infinity) limsup (s -> infinity) Pr( tr(A^s) < ||A^s||_F^2 ) = 0.

**Verification.** The iterated-limsup conclusion, which matches the full registry statement, is independently [verified in Lean](../problems/mo-485413-large-power/lean/README.md). The rate assertion in that paper note (exponent 1/4, for the eigenvalue statement) is not formally verified; the explicit rate below is.

**Explicit rate (new, 26 December 2026; [Lean-verified](../problems/mo-485413-large-power/lean-rate/README.md)).** Write F(d) for the limsup over s of the probability above. A separate [rate note](../problems/mo-485413-large-power/rate.md) proves, for every d >= 1,

    F(d) <= 4.7 * 10^6 * (1 + log d) * d^(-1/2).

The bound is below 1, and so says something, only from about d = 10^16.5. No published explicit rate was found, but the search was limited and novelty is not established. See the [rate provenance](../problems/mo-485413-large-power/RATE-PROVENANCE.md).

**Exact asymptotic order (new, 26 December 2026; [Lean-verified](../problems/mo-485413-large-power/lean-sharp-rate/README.md)).** A further [note](../problems/mo-485413-large-power/sharp-rate.md) proves that, as d -> infinity,

    d * F(d) -> 1/4 - (2/9) sqrt(pi e / 2) erfc(1/sqrt(2)) = 0.10429...

and that F(d) lies between c/d and C/d for every d >= 3, with constants c, C > 0 that the proof does not make explicit. The limit gives no numerical bound at a particular d; the explicit rate above does. Novelty is not established. See its [provenance](../problems/mo-485413-large-power/SHARP-RATE-PROVENANCE.md).

**All powers together (new, 26 December 2026; paper only, reviewed by AI, not Lean-verified).** A further [note](../problems/mo-485413-large-power/uniform-power.md) proves that the probability above tends to 0 uniformly over all powers s >= 2:

    sup (s >= 2) Pr( tr(A^s) < ||A^s||_F^2 ) -> 0 as d -> infinity.

It gives no rate. The theorem excludes s = 1; its behavior is not proved in this note. Novelty is not established. See its [provenance](../problems/mo-485413-large-power/UNIFORM-POWER-PROVENANCE.md).

**All powers at once, with a rate (new, 27 December 2026; reviewed by AI; the upper bound is [Lean-verified](../problems/mo-485413-large-power/lean-uniform-power-rate/README.md), with a different argument for section 7 of the note).** A further [note](../problems/mo-485413-large-power/uniform-power-rate.md) proves that, for some absolute constant C and all sufficiently large d, with probability at least 1 - C/d the same sample satisfies

    tr(A^s) >= ||A^s||_F^2 for every integer s >= 2.

With the asymptotic note above, both the supremum over s >= 2 of the failure probabilities and the probability of a failure at some s >= 2 are of exact order 1/d. The constant C and the starting dimension are not explicit, the limit constant 0.10429... belongs to F(d) only, and nothing is claimed for s = 1. This is not the registry limit, which other authors have already proved there. Novelty is not established. See its [provenance](../problems/mo-485413-large-power/UNIFORM-POWER-RATE-PROVENANCE.md).

**Limits.** The order of the limits matters, except in the last two notes. The explicit constants are large, so the explicit bound says nothing useful for small d. The exponents 1/4 and 1/2 are not optimal, by the asymptotic note.

### 2. Ritz-value sine bound, dimension 3

**Assumptions.** A is a d x d Hermitian matrix with d >= 3; X and Y are 3-dimensional subspaces with principal angles theta_1 >= theta_2 >= theta_3; s_j is the j-th largest minus the j-th smallest eigenvalue of A (zero when j > d/2).

**Claim.** For m = 1, 2, 3, the sum of the m largest absolute changes in the Ritz values of A is at most s_1 sin theta_1 + ... + s_m sin theta_m.

**Verification.** The k = 3 specialization for every ambient dimension and all m <= 3 is independently [verified in Lean](../problems/g-knyazev-argentati-sine/lean/README.md). This Lean result claims nothing for k >= 4. This is one case of a conjecture of Knyazev and Argentati. Relevant chapters of Zhu's 2012 dissertation have now been checked; we did not find this exact k=3 case. The literature search is not exhaustive and novelty remains unestablished; see the note for precise references.

**Every k, at most one sign change (new, 26 December 2026; paper-reviewed by AI; the full sum, m = k, is [Lean-verified](../problems/g-knyazev-argentati-sine/lean-one-sign-change/README.md), selected partial sums are not, apart from the case m <= 2 below).** A separate [note](../problems/g-knyazev-argentati-sine/one-sign-change.md) proves the inequality, for every k, for each selection of Ritz values whose changes, read in index order, change sign at most once. In particular the inequalities for m = 1 and m = 2 hold for every k; the case m = 1 was already known, and the case in which all selected changes have one sign also follows from a lemma in a November 2026 preprint by Y. Fang (cited in the note). That note leaves selections with two or more sign changes open for k >= 4 and m >= 3; the next one settles m = 3. Neither proves the conjecture. Novelty is not established. See its [provenance](../problems/g-knyazev-argentati-sine/ONE-SIGN-CHANGE-PROVENANCE.md).

**Every k, the two largest changes, in Lean (new, 26 December 2026).** The bound for m = 1 and m = 2, for every k and every ambient dimension, is now [Lean-verified](../problems/g-knyazev-argentati-sine/lean-top-two/README.md) with no condition on the signs. This checks a range the note above already covers on paper; it is not a new range. It does not prove the conjecture.

**Every k, up to three changes (new, 26 December 2026; paper-reviewed by AI; the bound for m <= 3 is [Lean-verified](../problems/g-knyazev-argentati-sine/lean-three-changes/README.md)).** A further [note](../problems/g-knyazev-argentati-sine/three-changes.md) proves the inequality for three selected changes with alternating signs, for every k, using the k = 3 case. With the one-sign-change note this gives the conjectured bound for m = 1, 2, 3 and every k. Selections of four or more changes with two or more sign changes stay open. Novelty is not established. See its [provenance](../problems/g-knyazev-argentati-sine/THREE-CHANGES-PROVENANCE.md).

### 3. Directed 4-cycle decomposition, part size 8

**Claim.** Every Eulerian orientation of K_{8,n}, for even n, admits an arc partition into directed 4-cycles. The proof uses a finite invariant checked in 960 exact cases; the supplied certificate and two checkers make this step reproducible. Gemini and GPT separately reviewed the written argument.

**Limits.** This is a computer-assisted result for one fixed part size only, not the full Brualdi-Shen conjecture; the size-8 theorem has been [formally verified in Lean](../problems/brualdi-shen-directed-four-cycle-decomposition/lean/README.md), but it has not been human-peer-reviewed. No earlier proof of the all-even-n size-8 case was found in the sources examined, but novelty remains unestablished. See the [note and prior-art record](../problems/brualdi-shen-directed-four-cycle-decomposition/README.md).

**Part size 10 (new, 27 December 2026; computer-assisted, reviewed by AI only).** A further [note](../problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows.md) proves the same for K_{10,n}, n even. It is [formalised in Lean](../problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows/lean-d8/README.md) using `native_decide`, which trusts Lean's compiler as well as its kernel. Novelty is not established.

### 4. Floating-body homothety, centrally symmetric plane

**Claim.** A centrally symmetric planar convex body homothetic to its floating body at a single positive cap area below half its area is an ellipse. The proof uses chord midpoints, regularity bootstrapping and an osculating-quadratic-form argument. **This is not a new statement:** a proposed proof was already public in [a repository of A. Vázquez Velasco](<https://github.com/aadrianvv/kiwi-math-slopdrop/blob/af7a17066e2aec48f0e4e1a80a6aaf4683909334/research/floating-homothety-higher/PLANAR-ALL.md>) on 14 December 2026, which we found only after release (that repository was no longer online on 28 December 2026; [details](../problems/floating-body-homothety-conjecture/PROVENANCE.md#earlier-public-work-found-after-release)).

**Three symmetric classes, dimensions 4 and up (new, 26 December 2026; paper-reviewed by AI, not Lean-verified).** A separate [note](../problems/floating-body-homothety-conjecture/symmetric-classes.md) proves the same conclusion for bodies invariant under certain products of orthogonal groups (**a statement containing this one was already public** in [the same repository](<https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/projects/convex-floating-body-rigidity/BLOCKS.md>), no longer online on 28 December 2026), and for bodies of real or complex k x 2 matrices invariant under left multiplication by O(k) or U(k). The regularity it needs is proved in a [companion note](../problems/floating-body-homothety-conjecture/symmetric-classes-regularity.md), following a recent preprint by A. Stancu.

**Cube symmetry, dimension 3 (new, 26 December 2026; computer-assisted, paper-reviewed by AI, not Lean-verified).** A [first note](../problems/floating-body-homothety-conjecture/cube-symmetry.md) and a [second one widening its range](../problems/floating-body-homothety-conjecture/cube-symmetry-wider-range.md) together prove that a body in dimension 3 with all symmetries of a cube is a ball if its floating body is a copy scaled by a ratio between 0.296 and 3/4, or if the cut-off volume is between 10.5% and 24% of the whole. Other ratios stay open.

**Dimension 3, no symmetry beyond K = -K (new, 26 December 2026; computer-assisted, paper-reviewed by AI, not Lean-verified).** A [first note](../problems/floating-body-homothety-conjecture/three-dimensional-range.md) and a [second one widening its range](../problems/floating-body-homothety-conjecture/three-dimensional-wider-range.md) together prove that a centrally symmetric body in dimension 3 is an ellipsoid if its floating body, at one cut-off volume, is a copy scaled by a ratio between 0.440 and 0.722, or if the cut-off volume is between 6.3% and 18.59% of the whole. A [third note](../problems/floating-body-homothety-conjecture/three-dimensional-extended-range.md) (27 December 2026) extends this to ratios 0.390 to 0.760 and cut-off volumes 6.3% to 21.49%. Other values stay open. Novelty is not established. See the [provenance](../problems/floating-body-homothety-conjecture/PROVENANCE.md#three-dimensional-wider-range-note).

**One step in Lean (new, 27 December 2026).** A [separate package](../problems/floating-body-homothety-conjecture/lean-twocap/README.md) checks one step used in dimension 3, the two-cap exclusion, for five listed ranges. It takes equal cap volume as a hypothesis and uses `native_decide`, so it trusts Lean's compiler. It is not a verified theorem about floating bodies or ellipsoids, and does not extend the range above.

**Limits.** The planar result covers only the centrally symmetric planar case. The theorem is [verified in Lean](../problems/floating-body-homothety-conjecture/lean/README.md), by a variant of the paper argument. The manuscript has been independently AI-reviewed, not human-peer-reviewed. No novelty or priority is claimed, and an earlier public proposed proof exists. [Read the note and review provenance](../problems/floating-body-homothety-conjecture/README.md).

### 5. Strong shift equivalence: one trace-4 pair

**Claim.** The two matrices `[[1,2],[7,3]]` and `[[2,3],[5,2]]` are strong shift equivalent over the nonnegative integers. The [certificate](../problems/similar-2x2-implies-sse/README.md) gives ten elementary factorisation steps, independently checked with exact integer arithmetic and reviewed by Gemini.

**Limits.** One pair only, not a general SSE result or a proof of a registry entry. The exact pair appeared as an unsolved question in the 2000 Copenhagen project; a later database is unavailable, so novelty is not established. Not human-peer-reviewed or Lean-verified.

**Band 3t < -det <= 4t (26 December 2026; Lean-verified 28 December).** A separate [note](../problems/similar-2x2-implies-sse/band-3t-4t.md) proves that for every trace t >= 1, any two nonnegative 2x2 integer matrices with trace t and 3t < -det <= 4t that are similar over Z are strong shift equivalent over Z+. The theorem is [verified in Lean](../problems/similar-2x2-implies-sse/lean-band/README.md) with standard axioms only and no assumed inputs; that Lean proof is AI-written and awaits independent review. [Another contributor's Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/382907) of the full entry was accepted by Left to Solve on 27 December and awaits review of its statement; if it is right, it contains this band. In the paper proof, traces t >= 22 are handled on paper; t <= 21 by an exact finite computer census. Standalone check scripts are included; ten census values rest on the cited Jeandel theorem. The paper proof uses the k = 3 case of Jeandel's Theorem 3 and restates inputs from earlier unpublished working notes. It covers one band of determinants only and does not settle the catalogue entry. Two independent GPT 6.2 Sol reviews are AI reviews, not human peer review; the second review's fixes were applied verbatim and not re-reviewed. The [prior-art search](../problems/similar-2x2-implies-sse/BAND-3T-4T-PRIOR-ART.md) was bounded and novelty is not established. See its [provenance](../problems/similar-2x2-implies-sse/BAND-3T-4T-PROVENANCE.md).

### 6. Discrete Lane–Emden equation: two solutions near the Sobolev exponent

**Claim (new, 26 December 2026; paper-reviewed by AI, not Lean-verified).** For d >= 3 and every exponent p below p_c = (d+2)/(d-2) and close enough to it, -Lap u = u^p on the lattice Z^d has at least two positive fast-decaying solutions that are not images of each other under lattice symmetries. Garay and Novoa's solutions have supremum tending to zero; the [note](../problems/discrete-lane-emden-critical-exponent-zd/two-solutions.md) constructs a second family whose supremum stays bounded below.

**Limits.** Existence just below p_c (Garay–Novoa) and the strict Sobolev-constant comparison used in the proof (He–Ji) are earlier results and are credited. The note does not determine for which exponents solutions exist, so it does not settle the catalogue entry. Two GPT 6.2 Sol reviews and one Gemini 4 Neon review are AI reviews, not human peer review. The [prior-art search](../problems/discrete-lane-emden-critical-exponent-zd/PRIOR-ART.md) was bounded and novelty is not established. See its [provenance](../problems/discrete-lane-emden-critical-exponent-zd/PROVENANCE.md).

### 7. Caputo potential from one spectrum, order 9/5

**Claim (new, 27 December 2026).** At order 9/5 there is a continuous real potential, not identically zero, with the same complex Dirichlet spectrum as the zero potential, multiplicities included. So one spectrum does not determine the potential for every order between 1 and 2. This is AIM problem 397.

**Verification.** All 19 statements are [checked in Lean](../problems/caputo-one-spectrum-order-nine-fifths/VERIFICATION.md) with the three standard axioms. The Lean proof here is a tidied second version of 28 December 2026; AIM's Comparator accepted it on our own machine. Reviewed only by AI. Two AI reviews of the full package sent to AIM, which has the [first version](https://github.com/Theo7c/open-maths-results/tree/aim397-v1-20261227/problems/caputo-one-spectrum-order-nine-fifths), found no fault in the proof; both sampled or skipped some files.

**Status and limits.** "Solution claimed", submitted to AIM as [issue 321](https://github.com/MColbrook/AIM/issues/321) and [pull request 322](https://github.com/MColbrook/AIM/pull/322), which holds the written proof, the review reports and the check logs. AIM has not accepted or checked it. It is an existence proof: no formula for the potential, and no failure of uniqueness at any other order. Novelty is not established. See the [folder page](../problems/caputo-one-spectrum-order-nine-fifths/README.md).

### 8. Mojallal Question 6.3: zero-forcing forts

**Claim (28 December 2026).** A finite simple graph on 43 vertices has ordinary and fractional zero-forcing numbers both 3 and maximum disjoint fort packing 1, so it refutes the proposed lower bound ft >= Z/2 when Z* = Z. See the [complete counterexample package](../problems/mojallal-2026-q63-zero-forcing-forts/README.md).

**Verification and limits.** The kernel-checked core Lean statements use propext, Classical.choice and Quot.sound only, no native compiler trust. The ordered-field statement was not separately compiled with Mathlib reals; connectedness is checked by a script, not part of the formal theorem. Independent GPT and Gemini AI reviews; no human peer review, no novelty or minimum-order claim. The December 13 connected-sums work attains equality and leaves the strict question open; the bounded prior-art search found no earlier exact answer.

### 9. Robin eigenvalue and the disc (work in progress)

**Claim (28 December 2026).** For a bounded convex planar domain with area A and perimeter L, let F(α) = A λ₁(α/L), with λ₁ the first Robin eigenvalue. The conjecture says that the disc minimises F for every real α. At α = 1 the triangle 0 < x < 1, |y| < x/100 has F ≤ 0.70 and the disc has F > 0.92. More generally thin triangles beat the disc for every α < 0 and every 0 < α < α* ≈ 21.2997, and for 0 < α ≤ 1/25 the infimum is exactly α/2. See the [note](../problems/robin-disc-conjecture/disproof.md).

**Verification and limits.** The α = 1 counterexample is [checked in Lean](../problems/robin-disc-conjecture/lean/README.md) with the three standard axioms; the formal statement has not been independently reviewed. The rest was reviewed by Gemini and GPT models only. α ≥ α* is not settled here. The case α < 0 is not claimed as new. The conjecture is not in the printed version of the first source.

### 10. Constant Neumann data (work in progress)

**Claim (28 December 2026).** Both conjectures of Huang, Li, Li and Yao, as worded in arXiv:2211.15110v2, are false. Some convex circular sectors with kappa_1 = mu_2 give limit 0 where Conjecture 1 asks for at least P^2/(2A), and some give equality although they are not on the proposed list. Conjecture 2 fails for convex domains with exactly one line of symmetry. See the [proof](../problems/constant-neumann-data-2211-15110/proof.md).

**Verification and limits.** Computer-assisted at some steps, with exact or interval arithmetic. Reviewed by Gemini and GPT models only; not Lean-verified. The wording in the printed article was not checked, and the second conjecture depends on how "even modes" is read; the [folder page](../problems/constant-neumann-data-2211-15110/README.md) explains this.

### 11. Biorderable weakly branch group (work in progress)

**Claim (28 December 2026).** Question 7 of arXiv:2612.40770v1 asks whether a biorderable branch or weakly branch group exists. On every rooted tree whose vertices on each level have the same finite number, at least two, of children, there is a countable biorderable weakly branch group of automorphisms. See the [proof](../problems/biorderable-weakly-branch-group/proof.md).

**Verification and limits.** Reviewed by AI models only (GPT, Kimi and GLM); not Lean-verified. The group is not finitely generated, and no finitely generated example is given. That no branch group is biorderable is [another project's result](https://github.com/Infinilux/xiaoti-kuangzuo), not ours, not checked by us and not used in the proof. The search for earlier work was limited; see [prior art](../problems/biorderable-weakly-branch-group/PRIOR-ART.md).

### 12. Cubic with a three-factor second iterate (work in progress)

**Claim (28 December 2026).** Question 1.9 of arXiv:2008.01222v1 asks for a rational cubic f whose second iterate is newly reducible with three distinct factors of degree 3. The cubic f(x) = −(8/21)(9x³ − 126x² + 581x − 896) is one. See the [proof](../problems/newly-reducible-cubic-three-factors/proof.md).

**Verification and limits.** Two separate exact programs confirm the factorisation. Reviewed by AI models only (Gemini and Kimi); not Lean-verified. f has rational, not integer, coefficients and is not monic. Nothing is said about integer or monic examples, or about how many exist. The search for earlier work was limited; see [prior art](../problems/newly-reducible-cubic-three-factors/PRIOR-ART.md).

### 13. Stable norms on real matrices (work in progress)

**Claim (28 December 2026).** A norm on real n × n matrices is stable if and only if it is spectrally dominant, for every n. This is a conjecture going back to Goldberg, Guralnick and Luxemburg (2003), restated by Goldberg in 2008. The complex case is due to Friedland and Zenger (1984). See the [proof](../problems/goldberg-stable-norms-real-matrices/proof.md).

**Verification and limits.** Reviewed by AI models only (GPT, Gemini and Kimi); not Lean-verified. The proof relies on the Kreiss matrix theorem. The numerical script is only an illustration. The full texts of the 2003 paper and of a 2005 survey were not read. The search for earlier work was limited; see [prior art](../problems/goldberg-stable-norms-real-matrices/PRIOR-ART.md).

### 14. Colouring graphs with no long path or diamond (work in progress)

**Claim (28 December 2026).** Problem 1.4 of arXiv:2611.03083v1 asks, for every t ≥ 8, whether some constant c_t gives χ(G) ≤ ω(G) + c_t for every {P_t, diamond}-free graph G. It does, for every t ≥ 4, and P_t can be replaced by any linear forest. See the [proof](../problems/pt-diamond-free-additive-chromatic-bound/proof.md).

**Verification and limits.** Reviewed by AI models only (GPT and Kimi); not Lean-verified. The proof relies on a theorem of Gyárfás. The best constant stays open, and the stronger bound χ ≤ max{c, ω} is a separate question that is not claimed. Two surveys were not read in full. The search for earlier work was limited; see [prior art](../problems/pt-diamond-free-additive-chromatic-bound/PRIOR-ART.md).

### 15. Uniform witness families, d = 2s − 1 (work in progress)

**Claim (28 December 2026).** The source leaves open whether W_{2s−1,s}(n) > binom(n−1, 2s−1) can hold for some fixed s ≥ 2 and infinitely many n. It cannot: for each fixed s ≥ 2, equality holds for all sufficiently large n. See the [proof](../problems/uniform-witness-families-boundary-case/proof.md).

**Verification and limits.** Reviewed by AI models only (GPT and GLM); two small additions made after the last review were checked only by Claude, the same family as the author. Not Lean-verified. No explicit threshold for n is given, and one is needed: for s = 2 equality fails at n = 7. The search for earlier work was limited; see [prior art](../problems/uniform-witness-families-boundary-case/PRIOR-ART.md).
