> The ranked table of results is on the [front page](../README.md). This page keeps the longer summaries and the log of additions.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/banner-dark.svg">
  <img src="../assets/banner-light.svg" alt="Open maths results. AI-written proofs, checked where we can. The drawing shows an ellipse with chords that each cut off the same area, wrapping around a smaller copy of the ellipse." width="100%">
</picture>

Proofs and partial results on seventy-seven open problems, written by AI and coordinated by [Theo Coates](https://github.com/Theo7c). Many are checked by the proof assistant [Lean](https://lean-lang.org).

[**Results in detail**](RESULTS.md) · [Who checked what](../PROVENANCE.md) · [Report a mistake](https://github.com/Theo7c/open-maths-results/issues/new) · [Cite](../CITATION.cff)

> [!IMPORTANT]
> **No human mathematician has checked this work.** It is not peer reviewed, it may contain errors, and we do not claim that any result is new.

## Results

Listed by how much we think each question matters, **if the result holds and is new**. That ordering is our own AI-assisted judgement, not a mathematician's assessment, and it says nothing about which proofs are more likely to be correct. Below, "what is shown" means what we claim.

- [Start here](#start-here): 5 results, one of them in our sister repository
- [Further results of substance](#further-results-of-substance): 31
- [Smaller questions](#smaller-questions): 29
- [Small notes](#small-notes): 11
- [Narrow result, probably overtaken](#narrow-result-probably-overtaken): 1

## Start here

These are the five we would most like a mathematician or physicist to check. Four claim to settle a published question; the Ritz-value bound settles only part of one. The spin-S result is in our sister repository and is not counted in the total above.

### [Clamped plates on positively curved manifolds](../problems/clamped-plate-positive-ricci/README.md)

- **The question.** Which clamped shape has the lowest fundamental vibration frequency? On a positively curved manifold, Kristály proved that a spherical cap is optimal for sufficiently large volume fractions in dimensions four and above. Can the size restriction be removed? [Source, Theorem 1.3](https://arxiv.org/abs/2204.11455).
- **What is claimed.** An arbitrary open region on a closed connected smooth manifold of dimension n ≥ 4 with Ric ≥ n−1 has first clamped-plate eigenvalue at least that of a round spherical cap occupying the same fraction of its manifold. Equality, including removal of sets of zero H²-capacity, is described in the problem note.
- **How.** Different dimension and volume ranges use rearrangement, geometric comparison and certified interval computations. The method of one part adapts work of Dai, Sun and Zhang. [Proof map](../problems/clamped-plate-positive-ricci/PROOF-MAP.md).
- **Limits.** Computer-assisted AI-written candidate, not Lean or human checked. Several earlier AI reviews found errors; repairs and some reruns are recorded, not every certificate has been independently replayed. No novelty claim. [Checks](../problems/clamped-plate-positive-ricci/CHECKS.md).

### [Caputo potential from one spectrum](../problems/caputo-one-spectrum-order-nine-fifths/README.md)

[![Lean](../assets/status-lean.svg)](../problems/caputo-one-spectrum-order-nine-fifths/VERIFICATION.md)

- **The question.** A vibrating-system model with a fractional derivative has an unknown function inside it, the potential. Does the list of its natural frequencies (one Dirichlet spectrum) determine that function? [Jin and Rundell (2012)](https://arxiv.org/abs/1204.2475) studied this numerically, and [AIM problem 397](https://github.com/MColbrook/AIM/blob/29860350ae22fb3bd104cc0ba0c1051a9219b537/problems/397-can-one-dirichlet-spectrum-determine-a-caputo-potential.md) records that they conjectured it does.
- **What is shown.** It does not, at least at order 9/5: a nonzero continuous potential has exactly the same spectrum as the zero potential. One such order is enough to answer the question as AIM states it.
- **Limits.** Claimed only. [Submitted to AIM](https://github.com/MColbrook/AIM/pull/322) on 27 December and awaiting review. Other orders are not addressed, and there is no formula for the potential. [Related work](../problems/caputo-one-spectrum-order-nine-fifths/RELATED-WORK.md).

### [Tilted CHSH robust self-testing](../problems/tilted-chsh-robust-self-testing/README.md)

[![Lean](../assets/status-lean.svg)](../problems/tilted-chsh-robust-self-testing/lean/REPORT.md)

- **The question.** In a Bell test, a score close to the quantum maximum should mean that the shared quantum state is close to the ideal one. Coopmans, Kaniewski and Schaffner conjectured an explicit linear bound for the tilted CHSH test ([arXiv:1902.00870v4](https://arxiv.org/abs/1902.00870v4), Conjecture 1).
- **What is claimed.** The conjectured bound, for every tilt α in [0, 2): every finite-dimensional state, pure or mixed, with any two-outcome measurements.
- **Limits.** Lean checks the whole claim. Infinite-dimensional systems are not covered. No human has checked the proof, or that the Lean statement matches the source.

### [Ritz-value sine bound](../problems/g-knyazev-argentati-sine/README.md)

[![Lean](../assets/status-lean.svg)](../problems/g-knyazev-argentati-sine/lean-three-changes/README.md) · *partial result*

- **The question.** Numerical software estimates eigenvalues from a smaller subspace. How much can the estimates change when the subspace is rotated? Knyazev and Argentati conjectured a sharp bound ([2010](https://arxiv.org/abs/math/0701784), Conjecture 2.1).
- **What is shown.** The bound for the three largest changes, in every dimension.<sup>6</sup>
- **Limits.** Four or more changes stay open in general.

### [Spin-S quantum XY model: Ginibre-type inequalities](https://github.com/Theo7c/open-science-results/blob/main/results/spin-s-xy-ginibre-inequalities/README.md)

[![Lean](../assets/status-lean.svg)](https://github.com/Theo7c/open-science-results/blob/main/results/spin-s-xy-ginibre-inequalities/lean/README.md) · *work in progress* · in our sister repository, [open science results](https://github.com/Theo7c/open-science-results)

- **The question.** In the quantum XY model of magnetism, does strengthening the couplings along one axis always raise the correlations along that axis and lower those along the other? Pearce and Monroe proved inequalities of this kind for spin 1/2 and conjectured the key step for every spin (*J. Phys. A* 12, L175, 1979, last paragraph).
- **What is shown.** A claimed proof for every spin S, for ferromagnetic couplings at every positive temperature, on finite systems.
- **Limits.** Lean checks the key inequality for every spin and the finite-system results, not infinite systems or zero temperature. No human has checked the proof, or that the Lean statement matches the question. Nothing is claimed about infinite systems or phase transitions. The spin-1/2 inequalities were already known, and Benassi, Lees and Ueltschi obtained a spin-1 inequality in the ground state.

## Further results of substance

### [Metric lines with few distances](../problems/chen-chvatal-bounded-distances-sharp/README.md)

[![Lean](../assets/status-lean.svg)](../problems/chen-chvatal-bounded-distances-sharp/lean/REPORT.md)

- **The question.** Chen and Chvátal conjectured that n points in any metric space give at least n different "lines", unless one line contains them all. Aboulker and coauthors conjectured that when only a fixed number of distances occur there are at least order n to the power 4/3 lines ([arXiv:1412.8283](https://arxiv.org/abs/1412.8283), Conjecture 1.3).
- **What is shown.** Yes, for every fixed number of distances, with any real values. It improves our [earlier bound](../problems/chen-chvatal-bounded-distances-exponent/README.md) of order n to the power 12/11.
- **Limits.** The general Chen–Chvátal conjecture stays open, and the best dependence on the number of distances is not found. Written and reviewed by AI only; no claim of novelty.

### [Touching balls just above twice the dimension](../problems/erdos-1084-contacts-just-above-2d/README.md)

[![Lean](../assets/status-lean.svg)](../problems/erdos-1084-contacts-just-above-2d/lean/REPORT.md)

- **The question.** Pack equal balls in many dimensions without overlap. How many pairs can touch? Erdős asked this in general ([problem #1084](https://www.erdosproblems.com/1084)); here there are just over twice as many balls as dimensions.
- **What is shown.** The exact maximum for 2d+j balls when j is at least 4 and small compared with the square root of the dimension d, and examples showing the same formula fails when j is about √(2d).
- **Limits.** A partial result, not a solution of the problem. The values for each fixed j and large d were claimed earlier by others; what is added is an explicit growing range, the examples and the Lean check. Written and reviewed by AI only.

### [Lines when every distance is 1, 2 or 3](../problems/chen-chvatal-distances-one-two-three/README.md)

[![Lean](../assets/status-lean.svg)](../problems/chen-chvatal-distances-one-two-three/README.md) · *partial result*

The Chen–Chvátal conjecture (described above) in the case where every distance between two points is 1, 2 or 3. Large spaces of this kind were already known to satisfy it; this note covers every size. It is a special case, not the conjecture. Checked in Lean; written and reviewed by AI only.

### [Fourier zeros and the second eigenvalue](../problems/fourier-zeros-second-eigenvalue-dimension-six/README.md)

A 2009 conjecture said that for a convex, centrally symmetric domain, the nearest real zero of the Fourier transform of its shape is never farther out than the square root of its second Dirichlet eigenvalue. This note gives a candidate counterexample in dimension 6. It shows that such a body exists without writing one down, the margin is extremely small, and nothing is claimed for other dimensions. Written proof, AI review only, no Lean proof. (Benguria, Levitin and Parnovski, [arXiv:0801.1617](https://arxiv.org/abs/0801.1617), Conjecture 2.3.)

### [How long are the queues inside a network switch?](../problems/switch-queue-scaling/README.md)

[![Lean](../assets/status-lean.svg)](../problems/switch-queue-scaling/lean/REPORT.md)

- **The question.** A switch with n inputs and n outputs can connect each port to only one other at a time, so packets wait. Shah, Tsitsiklis and Zhong conjectured that with the best scheduling the total wait grows essentially in proportion to n divided by the spare capacity ([2011](https://doi.org/10.1007/s11134-011-9234-1)).
- **What is shown.** That growth rate holds up to logarithms, for every pattern of independent random arrivals, when the best schedule may use the arrival rates. For uniform traffic a lower bound of the same order, without the logarithms, is also proved.
- **Limits.** Checked in Lean and reviewed by AI; no human has checked it. Nothing about the MaxWeight rule, and the constant is far too large for practical use. It may not be new.

### [Stable norms on real matrices](../problems/goldberg-stable-norms-real-matrices/README.md)

[![Lean](../assets/status-lean.svg)](../problems/goldberg-stable-norms-real-matrices/lean/README.md)

- **The question.** A norm on matrices is *stable* if, after one fixed rescaling, no power of any matrix in the unit ball grows without limit. Which norms are stable? For complex matrices [Friedland and Zenger answered this in 1984](../problems/goldberg-stable-norms-real-matrices/PRIOR-ART.md). The real case was conjectured by Goldberg, Guralnick and Luxemburg (2003) and restated by [Goldberg in 2008](https://doi.org/10.13001/1081-3810.1269).
- **What is shown.** The same answer holds for real matrices of every size: a norm is stable exactly when it is never smaller than the spectral radius.
- **Limits.** The constant is far from sharp. The 2003 paper and a [2005 survey](https://doi.org/10.1016/j.laa.2005.02.018) have not been read in full, so an earlier proof could be there.

### [Floating bodies](../problems/floating-body-homothety-conjecture/README.md)

[![Part Lean](../assets/status-part.svg)](../problems/floating-body-homothety-conjecture/lean/README.md) <sup>2</sup>

- **The question.** Cut every cap of a fixed volume off a convex body; what remains is its floating body. If that is a scaled copy of the original, must the body be an ellipsoid? The question goes back to work of Schütt and Werner in the 1990s.
- **What is shown.** In the plane, yes for centrally symmetric shapes. In 3D, yes for centrally symmetric bodies when the scaling ratio is between 0.390 and 0.760 ([computer-assisted note](../problems/floating-body-homothety-conjecture/three-dimensional-extended-range.md), not in Lean).<sup>2</sup>
- **Limits.** The plane result [had already been proposed publicly by someone else](../problems/floating-body-homothety-conjecture/PROVENANCE.md#earlier-public-work-found-after-release). Other ratios and most higher-dimensional cases stay open.

### [Robin eigenvalue and the disc](../problems/robin-disc-conjecture/README.md)

[![Lean](../assets/status-lean.svg)](../problems/robin-disc-conjecture/lean/REPORT.md)

- **The question.** Among convex shapes, is the disc always the one with the smallest first Robin eigenvalue, scaled by perimeter? Freitas and Laugesen conjectured so ([arXiv v2, 2019](https://arxiv.org/abs/1811.05573v2)).
- **What is shown.** No: thin triangles beat the disc.<sup>3</sup>
- **Limits.** The conjecture is not in the printed journal version of that paper.

### [Constant Neumann data](../problems/constant-neumann-data-2211-15110/README.md)

[![Lean](../assets/status-lean.svg)](../problems/constant-neumann-data-2211-15110/lean/REPORT.md) <sup>5</sup>

- **The question.** Huang, Li, Li and Yao posed two conjectures about an equation with constant boundary data ([arXiv](https://arxiv.org/abs/2211.15110v2), published in *Math. Ann.* 2024).
- **What is shown.** Both are false as worded: a narrow circular sector breaks the first, a 2×1 rectangle the second.<sup>5</sup>
- **Limits.** The second relies on the loose wording and follows from the source's own rectangle result. The note's wider results are on paper only.

### [Directed 4-cycles](../problems/brualdi-shen-directed-four-cycle-decomposition/README.md)

[![Lean](../assets/status-lean.svg)](../problems/brualdi-shen-directed-four-cycle-decomposition/lean/README.md) <sup>1</sup>

- **The question.** Orient the edges of a complete bipartite graph so that every vertex has as many arrows in as out. Can the arrows always be split into directed 4-cycles? Brualdi and Shen conjectured so in [2002](https://doi.org/10.1006/jctb.2001.2094).
- **What is shown.** Yes when one side has 8 or 10 vertices, whatever the even size of the other.<sup>1</sup>
- **Limits.** Two sizes only; the general conjecture stays open.

### [Random projection products](../problems/mo-485413-large-power/README.md)

[![Lean](../assets/status-lean.svg)](../problems/mo-485413-large-power/lean/README.md)

- **The question.** Yaroslav Bulatov asked about an inequality for products of random projections ([MathOverflow, 2025](https://mathoverflow.net/questions/485413)); does its failure probability vanish in high dimensions?
- **What is shown.** Yes, and the probability falls like 0.10429…/d.
- **Limits.** Others have also proved the limit itself; the sharp rate is the further step here.

### [Directional hulls for planes through a line](../problems/directional-hulls-planes-through-a-line/README.md)

[![Part Lean](../assets/status-part.svg)](../problems/directional-hulls-planes-through-a-line/lean/REPORT.md) · *work in progress*

- **The question.** Take a finite set of points in 3D and a chosen set of directions, and form the hull using only functions that are convex along those directions. Can that hull always be described by polynomial inequalities? Meroni and Raiță asked this for finitely many planes of directions through one line ([arXiv:2509.07541v2](https://arxiv.org/abs/2509.07541v2), Question 1).
- **What is shown.** Yes, with pieces of degree at most 2.
- **Limits.** Lean checks the case of exactly three planes; any finite number of planes is a paper proof. It does not cover the lamination hull or other sets of directions.

### [Atomic algebras of exponential Puiseux monoids](../problems/puiseux-monoid-algebras-atomic/README.md)

[![Lean](../assets/status-lean.svg)](../problems/puiseux-monoid-algebras-atomic/lean/README.md)

- **The question.** Take all sums of powers of one positive rational number. If each splits into unsplittable pieces, does the same hold for polynomials with those sums as exponents? Gotti conjectured yes ([arXiv:1801.06779v4](https://arxiv.org/abs/1801.06779v4), Conjecture 4.11). [A 2026 paper](https://arxiv.org/abs/2612.21246v1) proved many cases and asked a related question (Question 4.2).
- **What is shown.** Yes to both, over every field.
- **Limits.** The argument is short, so an earlier proof we missed is a real possibility.

### [Lipschitzian matrices](../problems/lipschitzian-matrices-block-property/README.md)

[![Lean](../assets/status-lean.svg)](../problems/lipschitzian-matrices-block-property/lean/README.md)

- **The question.** In a linear complementarity problem, does a small change in the data move the solutions by at most a fixed multiple? Matrices for which it does are called Lipschitzian. Murthy, Parthasarathy and Sriparna found a necessary sign pattern, property (B), and conjectured that it is also sufficient ([1998](https://doi.org/10.1137/S0895479896313814), after Theorem 3.2).
- **What is shown.** Yes, property (B) is sufficient, for matrices of every size.
- **Limits.** A [2020 survey](https://doi.org/10.1007/s10479-018-2939-3) of this area could not be opened and may already record an answer. The proof does not depend on it.

### [When flat overrings are only localizations](../problems/krull-domain-flat-overrings-class-group/README.md)

[![Lean](../assets/status-lean.svg)](../problems/krull-domain-flat-overrings-class-group/lean/README.md)

- **The question.** A Krull domain is a ring with a well-behaved theory of divisors, and its class group measures how far it is from unique factorisation. If every element of that group has finite order, then every flat overring comes from simply inverting some elements. Is the reverse true? Epstein and Shapiro raised this converse in [2015](https://arxiv.org/abs/1501.03411v4), and [Zafrullah asked it](https://lohar.com/researchpdf/Flat%2004.pdf) for all Krull domains in a later note.
- **What is shown.** No. Over every field there is a Krull domain with class group ℤ in which every flat overring is a localization.
- **Limits.** The example is not Noetherian, and the reverse for all Noetherian domains stays open. The note proves it for some of them, on paper only. No human has checked the proof, or that the Lean statement matches the question. Five papers on related rings were known by title only; other close papers were keyword-searched, not read in full.

### [Idempotent matrices and Bezout domains](../problems/salce-zanardo-idempotent-bezout/README.md)

[![Lean](../assets/status-lean.svg)](../problems/salce-zanardo-idempotent-bezout/README.md)

Some matrices can be written as a product of "idempotents" (matrices unchanged by squaring). Salce and Zanardo conjectured that a number system where this is always possible for non-invertible 2×2 matrices must be a Bezout domain. This note gives a candidate example showing that it need not be. Checked in Lean; found and reviewed by AI only. (Linear Algebra Appl. 452 (2014), Open problem 7(4).)

### [Treewidth of two graph products](../problems/treewidth-strong-versus-cartesian-products/README.md)

[![Lean](../assets/status-lean.svg)](../problems/treewidth-strong-versus-cartesian-products/lean/README.md)

- **The question.** Treewidth measures how far a graph is from being a tree. The strong product of two graphs has all the edges of their Cartesian product, and more. Can its treewidth still be only a constant factor larger? Hickingbotham and Wood asked this in [2021](https://arxiv.org/abs/2110.00721v1), and Kaul asked it again in [2026](https://arxiv.org/abs/2607.16778v1).
- **What is shown.** Yes: it is at most 16 times larger, and pathwidth is at most 4 times larger.
- **Limits.** Graphs must have at least one vertex. The constants are not optimised. No human has checked the proof, or that the Lean statement matches the question. One GitHub code search for earlier work timed out and could not be run.

### [Comparing sets with yes-or-no order tests](../problems/boolean-dimension-boolean-lattice/README.md)

[![Lean](../assets/status-lean.svg)](../problems/boolean-dimension-boolean-lattice/lean/README.md)

- **The question.** Rank all subsets of an n-element set in several different orders. How many orders are needed so that, for any two sets, the relative order of the pair in each ranking decides whether one contains the other? Briański, Hodor, La, Micek and Michno asked in [2023](https://arxiv.org/abs/2307.16671v2) how this number, the Boolean dimension, grows with n. They expected slower than linear growth.
- **What is shown.** It grows linearly: at least about 0.0126 n orders are needed, and the authors showed that ⌈5n/6⌉ are enough.
- **Limits.** Lean checks the linear growth, the figure 0.0126 and the simpler upper bound n; the sharper bound ⌈5n/6⌉ is the authors' and is not checked in Lean. No human has checked the proof, or that the Lean statement matches the question. It is a short step from a [2019 paper](https://doi.org/10.4230/LIPIcs.CCC.2019.14) by Chattopadhyay, Lovett and Vinyals, whose method does the main work. The exact constant stays open.

### [An entropy inequality for two quantum systems](../problems/tsallis-partial-subadditivity/README.md)

[![Lean](../assets/status-lean.svg)](../problems/tsallis-partial-subadditivity/lean/README.md)

- **The question.** Tsallis entropy is a family of entropies, one for each number q, that measure how mixed a quantum state is. Besenyei and Petz conjectured an inequality comparing the entropy of a pair of systems with that of its two parts, weighted by any positive operator on one part ([2013](https://doi.org/10.1016/j.laa.2013.03.035), inequality (8)). Ileri and Demir proved the case q = 2 in [2022](https://doi.org/10.7153/oam-2022-16-23) and called the other q > 1 the main problem left.
- **What is shown.** A claimed proof for every real q > 1, in all finite dimensions.
- **Limits.** The 2013 paper does not write the range of q beside the inequality; q > 1 is our reading of it. The Lean proof goes partly by a different route from the written one. No human has checked either, or that the Lean statement matches the question. One related report could not be read.

### [Colouring graphs with no long path or diamond](../problems/pt-diamond-free-additive-chromatic-bound/README.md)

[![Lean](../assets/status-lean.svg)](../problems/pt-diamond-free-additive-chromatic-bound/lean/README.md)

- **The question.** Can graphs that avoid a long induced path and the diamond be coloured with only a fixed number of colours more than their largest clique needs? [Problem 1.4 of a 2026 paper](https://arxiv.org/abs/2611.03083v1).
- **What is shown.** Yes, for every path length. Earlier general bounds multiplied the clique size rather than adding to it.
- **Limits.** The added constant is enormous, and the best one is unknown.

### [An algebra of permutation patterns](../problems/bishuffle-algebras-noetherian/README.md)

[![Paper](../assets/status-paper.svg)](../problems/bishuffle-algebras-noetherian/PROVENANCE.md) · *work in progress*

- **The question.** Khoroshkin (2026) built an algebra out of all permutations, in which one permutation divides another when it appears inside it as a pattern. Some ideals of this algebra need infinitely many generators. Does that stop once we divide by any nonzero ideal that is unchanged when positions or values are permuted? [The paper conjectures yes](https://arxiv.org/abs/2611.29782v1) (Conjecture 3.10) and proves part of it.
- **What is shown.** A claimed proof of the conjecture, in characteristic 0 as in the paper.
- **Limits.** Paper proof only, reviewed by AI. An earlier public note by T. Correia has a partial result on the first open case. Nothing is claimed in positive characteristic.

### [Planes with exactly three points](../problems/three-point-planes-rank-4-gammoids/README.md)

[![Lean](../assets/status-lean.svg)](../problems/three-point-planes-rank-4-gammoids/lean/README.md)

- **The question.** Take finitely many points in space, not all in one plane. Must some plane contain exactly three of them? Not always: if the points lie on two lines that never meet, with at least three on each, no plane does. Geelen, Gerards and Whittle [guessed](https://arxiv.org/abs/2611.20960v2) (Conjecture 3.2) that this is the only exception when the points come from disjoint paths in a directed network, a structure called a rank-4 gammoid.
- **What is shown.** The conjecture is true, for finite networks.
- **Limits.** No human has checked the proof, or that the Lean statement matches the conjecture. The main counting inequality of the written proof was already published by Chen and Li, and its second lemma follows from a 2006 result of Lenchner and Brönnimann. For points in space in general there are other exceptions.

### [A curve that polynomials never fit perfectly](../problems/jordan-curve-widom-factors-above-one/README.md)

[![Lean](../assets/status-lean.svg)](../problems/jordan-curve-widom-factors-above-one/lean/REPORT.md)

- **The question.** Take a closed curve in the plane and, for each degree, the polynomial with leading coefficient 1 that stays smallest on it. The *Widom factor* compares its size with the least value any set of that size allows, so it is never below 1. For smooth curves it tends to 1. Is there a closed curve without self-crossings on which it stays above 1 by a fixed amount for all large degrees? Rubin asked this in a survey ([arXiv:2411.14175v2](https://arxiv.org/abs/2411.14175v2), Problem 5.5).
- **What is shown.** A claimed proof that there is: the Julia set of z² + c, for every c with 0 < |c| ≤ 0.096.
- **Limits.** Reviewed by AI only; no human has checked it. The proved gap above 1 is tiny, about 0.00001 at best. The first version of the survey said that such curves were known; the second dropped this. The original texts of Stawiska (1996) and Xiao and Qiu (2010) were not read, so an earlier answer could be there.

### [Smallest polynomials on tree-shaped sets](../problems/widom-factors-shabat-preimages/README.md)

[![Lean](../assets/status-lean.svg)](../problems/widom-factors-shabat-preimages/lean/REPORT.md)

- **The question.** For a set in the plane and each degree, take the polynomial with leading coefficient 1 that stays smallest on the set. The *Widom factor* compares its size with the least value any set of that size allows. On a line segment it is always 2. Christiansen, Eichinger and Rubin conjectured that it tends to 2 for certain tree-shaped sets, the preimages of a segment under Shabat polynomials ([arXiv:2312.12992](https://arxiv.org/abs/2312.12992), Section 7, Conjecture 1).
- **What is shown.** A claimed proof of the conjecture, for a slightly larger class of polynomials, checked in Lean.
- **Limits.** Checked in Lean and reviewed by AI only. No rate of convergence is given. The authors had proved some cases, and one star-shaped family already follows from work of Widom (1969). A 2026 survey chapter by Alpan on lower bounds was not read, so part of the answer could be there.

### [How accurate can a fast Fourier kernel be?](../problems/nufft-kernel-aliasing-rate/README.md)

[![Lean](../assets/status-lean.svg)](../problems/nufft-kernel-aliasing-rate/lean/REPORT.md)

- **The question.** A fast Fourier transform for unevenly spaced points first spreads each point with a short bump, the kernel. The error shrinks exponentially as the kernel gets wider. Barnett conjectured the best possible exponent ([arXiv:2001.09405v2](https://arxiv.org/abs/2001.09405v2), Conjecture 15).
- **What is shown.** A claimed proof that some kernels beat it, for every oversampling factor σ > 1, with one bound for every problem size. At σ = 2 the exponent is at least 3.2% larger.
- **Limits.** AI-reviewed only. Lean checks the two bounds by a different construction from the written proof. The best exponent is not found, and nothing is claimed about practical widths or speed. Papers citing the source were checked mostly by title, so an earlier answer could exist.

### [Near optimal colouring and linear forests](../problems/near-optimal-colouring-linear-forests/README.md)

[![Lean](../assets/status-lean.svg)](../problems/near-optimal-colouring-linear-forests/lean/README.md)

- **The question.** A family of graphs is near optimal colourable if the number of colours needed is at most the largest clique size, or a fixed constant if that is greater. For which forests H does this hold for graphs with no induced H and no induced K<sub>n</sub> minus an edge (n ≥ 4)? Ju and Huang asked this ([arXiv:2303.18003v2](https://arxiv.org/abs/2303.18003v2), Problem 1; [2025 paper](https://doi.org/10.1016/j.dam.2025.01.042), Problem 2).
- **What is shown.** Exactly when H is a disjoint union of paths, each on at most 8 vertices.
- **Limits.** The constants are not computed. Several cases were already known, including every forest that is not a union of paths.

### [Splitting tournaments into trails of chosen lengths](../problems/near-regular-tournament-trail-decompositions/README.md)

[![Paper](../assets/status-paper.svg)](../problems/near-regular-tournament-trail-decompositions/PROVENANCE.md) · *work in progress*

- **The question.** In a tournament every two players meet once, and an arrow points from winner to loser. Suppose the number of players is even and their win counts differ by at most one. Can the arrows always be split into directed trails of any lengths we choose, as long as there are enough trails and the lengths add up? Not always. Beshirov and co-authors asked whether the share of tournaments where it works [tends to 1](https://arxiv.org/abs/2612.36766v1) (Problem 5.2).
- **What is shown.** A claimed proof that it does: the share of exceptions shrinks exponentially fast in the number of players.
- **Limits.** Paper proof only, reviewed by AI. The exact rate is not found, and nothing is said about any particular small number of players.

### [Forbidden backedge graphs](../problems/backedge-graphs-minimal-tournaments/README.md)

[![Lean](../assets/status-lean.svg)](../problems/backedge-graphs-minimal-tournaments/lean/README.md)

- **The question.** Order the players of a tournament and draw an edge for each game won by the later player. Fix a pattern B on at least three ordered points. Are there infinitely many minimal tournaments that show B in every order (minimal: removing any player breaks this)? [A 2026 paper](https://arxiv.org/abs/2611.36340v1) conjectured so (Conjecture 6.1).
- **What is shown.** Yes, for every B.
- **Limits.** For complete and empty B the statement was already known. The authors' second conjecture, for unordered graphs, stays open.

### [Counting bipartite graphs inside triangle-free graphs](../problems/bipartite-diameter-four-triangle-free/README.md)

[![Lean](../assets/status-lean.svg)](../problems/bipartite-diameter-four-triangle-free/lean/README.md)

- **The question.** Take a fixed bipartite graph H. Among triangle-free graphs on n vertices, which contain the most copies of H? Grzesik, Győri, Salia and Tompkins conjectured in 2023 ([Electronic Journal of Combinatorics 30(1) (2023), P1.51](https://doi.org/10.37236/11329), Conjecture 3) that complete bipartite graphs do, up to lower-order terms, when no two vertices of H are more than 4 steps apart.
- **What is shown.** A claimed proof of that conjecture.
- **Limits.** No human has checked that the Lean statement matches the conjecture. The authors had already proved it when some vertex of H is within 2 steps of every other, and a 1994 theorem of Sidorenko gives the main step there too. Four older papers by Leontovich and Sidorenko were not read.

### [Solving a linear system after a small change](../problems/modified-sherman-morrison-instability/README.md)

[![Lean](../assets/status-lean.svg)](../problems/modified-sherman-morrison-instability/lean/README.md)

- **The question.** The Sherman–Morrison formula updates the solution of a linear system when the matrix changes by a rank-one term, but rounding errors can spoil it. Hashemi and Nakatsukasa studied a modified version that did well in all their tests. Is it always stable? [Their 2026 paper](https://arxiv.org/abs/2609.12266v1) leaves both forward and backward stability open.
- **What is shown.** No, for the usual solver, Gaussian elimination with partial pivoting: 3×3 examples where both kinds of stability fail.
- **Limits.** Worst-case examples, not typical ones. No human has checked the proof, or that the Lean statement matches the question. The algorithm goes back to Govaerts (1991), who already saw large errors in numerical tests, and [a closely related 1990 paper](../problems/modified-sherman-morrison-instability/PRIOR-ART.md) has not been read. Other solvers stay open.

### [Uniform witness families, d = 2s − 1](../problems/uniform-witness-families-boundary-case/README.md)

[![Lean](../assets/status-lean.svg)](../problems/uniform-witness-families-boundary-case/lean/README.md)

- **The question.** A question about the largest possible family of sets, left open as a boundary case by [Xu (2026)](https://arxiv.org/abs/2606.24776v1).
- **What is shown.** For large n the largest family has the same size as all sets through one point.
- **Limits.** Large n only, with no explicit threshold.

### [Algebras generated by two given ones](../problems/embedding-algebras-two-generating-subalgebras/README.md)

[![Lean](../assets/status-lean.svg)](../problems/embedding-algebras-two-generating-subalgebras/lean/README.md)

- **The question.** Can every algebra of limited size be placed inside one generated by copies of two chosen algebras? [Bergman (2020), Question 16](https://arxiv.org/abs/2011.01448v1). Bokut' proved related results with three or more algebras in 1976.
- **What is shown.** Yes for every nonzero algebra.
- **Limits.** The Lean proof of the main case takes a different route from the written one. No human has checked either, or that the Lean statement matches the question.

## Smaller questions

Recent side questions, short extensions or related results.

| Problem | What is shown | Answers the question? | Checked by |
| :--- | :--- | :--- | :--- |
| **[Zero-forcing forts, Mojallal Q6.3](../problems/mojallal-2026-q63-zero-forcing-forts/README.md)** | A 43-vertex graph has Z = Z* = 3 and fort number 1, strictly below Z/2. | **Yes, a counterexample to the stated universal question.** Novelty not established | [![Lean](../assets/status-lean.svg)](../problems/mojallal-2026-q63-zero-forcing-forts/lean/ZF63Main.lean) |
| **[Biorderable weakly branch group](../problems/biorderable-weakly-branch-group/README.md)**  | A biorderable weakly branch group exists. The first example is countable but not finitely generated; a [second note](../problems/finitely-generated-biorderable-weakly-branch-group/README.md) gives one generated by three elements. | **Claimed**, for Question 7 of [arXiv:2612.40770v1](https://arxiv.org/abs/2612.40770v1). The question does not ask for finite generation; that is our addition | [![Lean](../assets/status-lean.svg)](../problems/biorderable-weakly-branch-group/lean/README.md) <sup>4</sup> |
| **[Cubic with a three-factor second iterate](../problems/newly-reducible-cubic-three-factors/README.md)**  | An explicit cubic f is irreducible over the rationals, while f(f(x)) is a product of three different irreducible cubics. | **Claimed**, for Question 1.9 of [arXiv:2008.01222v1](https://arxiv.org/abs/2008.01222v1). The coefficients are fractions; integer examples are not discussed | [![Lean](../assets/status-lean.svg)](../problems/newly-reducible-cubic-three-factors/lean/README.md) |
| **[Rado valuations from flag matroid rank sums](../problems/flag-matroid-rank-sums-rado/README.md)**  | If a weighted sum of the rank functions of a flag matroid is a Rado valuation for one choice of positive weights, it is one for every choice. | **Claimed**, for Conjecture 3.18 of N. Vaduthala, [arXiv:2611.18989v1](https://arxiv.org/abs/2611.18989v1) | [![Lean](../assets/status-lean.svg)](../problems/flag-matroid-rank-sums-rado/lean/README.md) |
| **[A minimal complement in no co-minimal pair](../problems/minimal-complement-no-co-minimal-pair/README.md)**  | The set {0, 2, 4, ...} ∪ {−1, −5, −9, ...} has a minimal additive complement and is one itself, but it is in no co-minimal pair. | **Claimed (yes)**, for the third question in Section 6 of Burcroff and Luntzlara, [arXiv:2006.12481v2](https://arxiv.org/abs/2006.12481v2). The journal version (2023) was not read | [![Lean](../assets/status-lean.svg)](../problems/minimal-complement-no-co-minimal-pair/lean/README.md) |
| **[Power means under weak log-majorization](../problems/power-mean-weak-log-majorization/README.md)**  | For Lim–Pálfia power means of negative order, P<sub>t</sub>(A<sup>p</sup>)<sup>1/p</sup> grows, in the weak log-majorization order, as p > 0 decreases. | **Claimed**, for the inequality left open in Remark 3.11 of [arXiv:2307.15315v1](https://arxiv.org/abs/2307.15315v1). S. Kim announced the resulting convergence, without a proof, in 2023. The Lean proof and the written proof are different arguments | [![Lean](../assets/status-lean.svg)](../problems/power-mean-weak-log-majorization/lean/README.md) |
| **[Nonelementary inclusive variety of bands](../problems/nonelementary-inclusive-variety-of-bands/README.md)**  | A class of idempotent semigroups, defined by one inclusion with an infinite right-hand side, cannot be described by first-order sentences. | **Claimed**, for Problem 6.7 of *Lyapin's Notebook*, [arXiv:2604.04763v1](https://arxiv.org/abs/2604.04763v1) | [![Lean](../assets/status-lean.svg)](../problems/nonelementary-inclusive-variety-of-bands/lean/README.md) |
| **[Unions of two free semigroups of rank 2](../problems/unions-of-two-free-semigroups-rank-two/README.md)**  | A disjoint union of two copies of the free semigroup of rank 2 need not be finitely presented, but it is always residually finite. | **Claimed**, for both parts of Question 5.2 of Abu-Ghazalh and Ruškuc, [arXiv:1205.6169v2](https://arxiv.org/abs/1205.6169v2). Two related papers (2001 and 2020) were not read in full | [![Lean](../assets/status-lean.svg)](../problems/unions-of-two-free-semigroups-rank-two/lean/README.md) |
| **[Topologies on the full transformation monoid](../problems/no-perfect-locally-compact-transformation-monoid/README.md)**  | Take all maps from an infinite set to itself, with composition. No locally compact T<sub>1</sub> topology that makes composition continuous is free of isolated points. | **Claimed**, for Question 6.5 of [arXiv:1809.04590v2](https://arxiv.org/abs/1809.04590v2). The source had already settled the sizes of uncountable cofinality | [![Lean](../assets/status-lean.svg)](../problems/no-perfect-locally-compact-transformation-monoid/lean/README.md) |
| **[Varieties of anticommutative algebras](../problems/anticommutative-varieties-nilpotent-free-algebra/README.md)**  | Some class of anticommutative algebras has a nilpotent free algebra on n generators, for a given n ≥ 2, yet contains finitely generated algebras that are not nilpotent. | **Claimed**, for Question 4.3 of [arXiv:2209.02770v2](https://arxiv.org/abs/2209.02770v2). Question 4.2 of the same paper stays open | [![Lean](../assets/status-lean.svg)](../problems/anticommutative-varieties-nilpotent-free-algebra/lean/README.md) |
| **[Strong inner inverses](../problems/strong-inner-inverses-bergman-q11-q12/README.md)**  | Bergman listed relations between a ring element and a partial inverse of it, and asked which can hold without the others. The claimed answer is any subset. A second example is given for another of his questions, which [another project](https://github.com/vtejdn/yin-math-research/blob/5372d5b160102561c2f3ee8da614cf7314ed1367/mathematics/claims/Yin_C_A2110_v1.md) answered first. | **Claimed**, for Question 12 of [arXiv:1611.00972v2](https://arxiv.org/abs/1611.00972v2). Question 11 was answered earlier elsewhere, with a stronger example | [![Lean](../assets/status-lean.svg)](../problems/strong-inner-inverses-bergman-q11-q12/lean/README.md) |
| **[Doubling the numbers in DP-colouring](../problems/dp-colouring-multiplication-counterexample/README.md)**  | For every a ≥ 3 some graph is (a,1)-DP-colourable but not (2a,2)-DP-colourable. For a = 3 it has 121 vertices. | **Claimed (no)**, for Question 4 of Dominik, Kaul and Mudrock, [arXiv:1910.03416v4](https://arxiv.org/abs/1910.03416v4). For a ≥ 11568 the answer already follows from a November 2026 method of Hu and Li | [![Lean](../assets/status-lean.svg)](../problems/dp-colouring-multiplication-counterexample/lean/README.md) |
| **[Conductances of cylindrical networks](../problems/cylindrical-networks-conductance-recovery/README.md)** <br>*work in progress* | For critical canonical electrical networks on a cylinder, measurements at the boundary that record winding determine the conductances, up to a known symmetry for one kind of crossing. | **Claimed**, for part (3′) only of Conjecture 6.3 of [arXiv:1104.4998v1](https://arxiv.org/abs/1104.4998v1). The other parts are not treated | [![Paper](../assets/status-paper.svg)](../problems/cylindrical-networks-conductance-recovery/PROVENANCE.md) |
| **[Equivalent networks on a cylinder](../problems/cylindrical-networks-equivalence-and-strata/README.md)** <br>*work in progress* | If two electrical networks on a cylinder look the same from the boundary, can standard local changes turn one into the other? Not always: a 5-edge and a 4-edge network give a counterexample. | **Partly**, for parts (1′), (2′) and (5′) of Conjecture 6.3 of [arXiv:1104.4998v1](https://arxiv.org/abs/1104.4998v1): the first sentence of (2′) is claimed false; the other claims need extra assumptions | [![Paper](../assets/status-paper.svg)](../problems/cylindrical-networks-equivalence-and-strata/PROVENANCE.md) |
| **[Delaunay triangulations and spread](../problems/delaunay-complexity-spread-higher-dimensions/README.md)** | A Delaunay triangulation joins nearby points into a mesh. How large can it get for a given ratio between the largest and smallest distance? In four or more dimensions, larger than conjectured. | **Claimed: no**, the bound conjectured by Erickson in [arXiv:cs/0110030](https://arxiv.org/abs/cs/0110030) fails in every dimension from 4 up | [![Lean](../assets/status-lean.svg)](../problems/delaunay-complexity-spread-higher-dimensions/lean/REPORT.md) |
| **[Images of bilinear maps](../problems/bilinear-images-linearly-compact-spaces/README.md)**  | Must the set of values of a continuous bilinear map between linearly compact vector spaces be closed? Yes over every finite field. Over every infinite field there is a short counterexample. | **Claimed**, for Question 21 of [arXiv:1007.0223v3](https://arxiv.org/abs/1007.0223v3) (Bergman, 2011) | [![Lean](../assets/status-lean.svg)](../problems/bilinear-images-linearly-compact-spaces/lean/README.md) |
| **[Unions of commutative semigroups](../problems/unions-of-commutative-semigroups/README.md)**  | Every semigroup that is a union of finitely many finitely generated commutative subsemigroups is finitely presented and residually finite. | **Claimed (yes)**, for both parts of Question 5.1 of Abu-Ghazalh and Ruškuc, [arXiv:1205.6169v2](https://arxiv.org/abs/1205.6169v2). The journal version (2013) was not read | [![Lean](../assets/status-lean.svg)](../problems/unions-of-commutative-semigroups/lean/README.md) |
| **[Exponential sums with complex exponents: first derivative](../problems/protasov-markov-bernstein-first-derivative/README.md)** <br>*work in progress* | How large can the first derivative of a bounded sum of n decaying exponentials be? For very large n (n ≥ e<sup>10<sup>13</sup></sup>), allowing complex exponents does not raise the maximum. The same for n = 3, with computer help. | **Partly**: Conjecture 1 of Protasov, [arXiv:2209.12250v1](https://arxiv.org/abs/2209.12250v1), stays open. Not settled: 4 ≤ n < e<sup>10<sup>13</sup></sup>, and every higher derivative. The case n = 3 relies on a computer calculation | [![Paper](../assets/status-paper.svg)](../problems/protasov-markov-bernstein-first-derivative/PROVENANCE.md) |
| **[Discrete Lane–Emden equation: two solutions near the Sobolev exponent](../problems/discrete-lane-emden-critical-exponent-zd/README.md)** | On ℤ<sup>d</sup> with d ≥ 3, for every exponent close enough below the Sobolev exponent (d + 2)/(d − 2), there are at least two positive fast-decaying solutions that are not lattice-symmetry images of each other. | No: a related result. The [catalogue question](https://lefttosolve.com/p/discrete-lane-emden-critical-exponent-zd) asks whether, once one exponent allows a positive solution, every larger one does too. This does not settle that. Garay and Novoa had [already shown](https://arxiv.org/abs/2612.03397) that solutions exist just below the Sobolev exponent | [![Paper](../assets/status-paper.svg)](../problems/discrete-lane-emden-critical-exponent-zd/PROVENANCE.md) |
| **[Density and Haar measure](../problems/openly-eulerian-sets-density-zero/README.md)** | Some sets of integers have density 0 although their closure in the profinite integers has measure as close to 1 as you like. The same holds over every global Dedekind domain. | **Claimed**, for (Q2) of [arXiv:2009.04229v6](https://arxiv.org/abs/2009.04229v6). The stronger of its two forms seems to be answered implicitly by an example of [Araújo](https://arxiv.org/abs/2602.24031) | [![Lean](../assets/status-lean.svg)](../problems/openly-eulerian-sets-density-zero/lean/README.md) |
| **[The trace of the canonical module](../problems/trace-canonical-module-annihilator-ext/README.md)** | For a Cohen–Macaulay local ring, the trace of the canonical module need not be the annihilator of the Ext modules suggested in a published question. There are counterexamples in dimension 1, and normal ones in dimensions 5 and 6. | **Claimed**, for both parts of Question 2.16 of [arXiv:2005.02263v2](https://arxiv.org/abs/2005.02263v2). The smallest dimension of a normal counterexample is not settled | [![Lean](../assets/status-lean.svg)](../problems/trace-canonical-module-annihilator-ext/lean/REPORT.md) <sup>11</sup> |
| **[Optimality of random sketches](../problems/optimality-of-random-orthonormal-sketches/README.md)** | A published conjecture says that three standard randomised matrix methods have the best possible worst-case error for the data they use. Two of its three parts are true. The third, on Nyström approximation, is false in general, with the exact cases where it holds. | **Claimed**, for Conjecture 7.1 of [arXiv:2605.19096v2](https://arxiv.org/abs/2605.19096v2): partly true, partly false | [![Lean](../assets/status-lean.svg)](../problems/optimality-of-random-orthonormal-sketches/lean-c-d/REPORT.md) |
| **[Interpolation by matrices](../problems/pinkus-matrix-interpolation/README.md)** | When is there a matrix of a given positive type that sends some given vectors to other given vectors? A 2004 paper conjectured a simple test for two types. For P-matrices the test works for two vectors but not in general. For strictly totally positive matrices its failure was already known; the note lists the cases where it works. | **Claimed**, for the conjectures in Sections 4 and 5 of [Pinkus (2004)](https://doi.org/10.13001/1081-3810.1138): both false in general. For Section 4 that was known before | [![Lean](../assets/status-lean.svg)](../problems/pinkus-matrix-interpolation/lean/REPORT.md) <sup>10</sup> |
| **[Nilpotent matrices as torsion plus nilpotent](../problems/nilpotent-as-torsion-plus-nilpotent/README.md)**  | A nilpotent n × n matrix over any field is the sum of a matrix of finite order and a matrix N with N<sup>k</sup> = 0 (k ≥ 2) exactly when its rank is at least n/k. | **Claimed (yes)**, for Open Question 2 of [arXiv:2301.06106v2](https://arxiv.org/abs/2301.06106v2). The authors had proved k = 2 and positive characteristic. Older papers on matrix completion (such as Cravo 2009, Takahashi 1996 and Zaballa 1987) were not read and could already contain the rest | [![Lean](../assets/status-lean.svg)](../problems/nilpotent-as-torsion-plus-nilpotent/lean/README.md) |
| **[Finite abelian groups as absolute centers](../problems/finite-abelian-groups-absolute-centers/README.md)**  | The absolute center of a group is the set of elements that no symmetry of the group moves. For every finite abelian group G there is one finite group whose absolute center is G, and the absolute centers of its subgroups are, up to isomorphism, exactly the subgroups of G. | **Claimed (yes)**, for the conjecture at the end of Section 1 of [arXiv:2310.12372v1](https://arxiv.org/abs/2310.12372v1). The authors had proved it for cyclic groups, and Brescia had announced the first part. Brescia's 2025 preprint was not found; it could already contain the full answer | [![Lean](../assets/status-lean.svg)](../problems/finite-abelian-groups-absolute-centers/lean/README.md) |
| **[Few subdirect products of infinite non-periodic semigroups](../problems/subdirect-products-non-periodic-semigroups/README.md)** <br>*work in progress* | Are there infinite non-periodic semigroups U and V such that U × V has only countably many subdirect products up to isomorphism? Yes: an infinite simple group M with an element of infinite order, for which M × M has exactly two. | **Claimed (yes)**, for the first question in Question 4.1 of Clayton, Reilly and Ruškuc, [arXiv:2311.04994v3](https://arxiv.org/abs/2311.04994v3), reading “non-periodic” as “has an element of infinite order” | [![Paper](../assets/status-paper.svg)](../problems/subdirect-products-non-periodic-semigroups/PROVENANCE.md) |
| **[Connected inseparable sets from average degree](../problems/connected-inseparable-sets-average-degree/README.md)** | For k ≥ 3, every non-empty graph of average degree at least 2k−3 has a (<k)-inseparable set of at least k vertices inducing a connected subgraph. This answers the average-degree half of a 2013 question; the minimum-degree half stays open. | **Partial answer** (average-degree half only), for Problem 1 of Carmesin, Diestel, Hamann and Hundertmark, [arXiv:1305.4557](https://arxiv.org/abs/1305.4557). Most of the method is J. Devine's ([arXiv:2612.22879v1](https://arxiv.org/abs/2612.22879v1)); novelty not established | [![Lean](../assets/status-lean.svg)](../problems/connected-inseparable-sets-average-degree/lean/REPORT.md) |
| **[Evenly spread points and percolation](../problems/sub-poisson-percolation-high-dimension/README.md)** <br>*work in progress* | Put a ball round every point of a random set. Do points spread more evenly than fully random ones always need smaller balls to form an endless cluster? In all large enough dimensions, no: one such set needs larger balls. | **Claimed (no, in large dimensions)**, for the question in the concluding remarks of Błaszczyszyn and Yogeshwaran, [arXiv:1112.2227v2](https://arxiv.org/abs/1112.2227v2). The plane is not answered, and no explicit dimension is given | [![Paper](../assets/status-paper.svg)](../problems/sub-poisson-percolation-high-dimension/PROVENANCE.md) |
| **[Vibrating triangles and trapezoids](../problems/neumann-perimeter-triangles-trapezoids/README.md)** <br>*work in progress* | Among convex shapes of given perimeter, does the 2 × 1 rectangle have the largest second positive Neumann eigenvalue (a vibration frequency)? A computer-assisted proof shows that no triangle or trapezoid beats it. | **Partly**: triangles and trapezoids only, for section 4 of Bogosel, Henrot and Michetti, [arXiv:2402.04117](https://arxiv.org/abs/2402.04117). The conjecture for all convex shapes stays open | [![Paper](../assets/status-paper.svg)](../problems/neumann-perimeter-triangles-trapezoids/PROVENANCE.md) |

## Small notes

Leftover cases of mostly known results, and questions about one narrow definition or family. They are here because we think the questions are small, not because we doubt the proofs.

| Problem | What is shown | Answers the question? | Checked by |
| :--- | :--- | :--- | :--- |
| **[Character degrees of unitriangular groups](../problems/minimal-degrees-unitriangular-supercharacters/README.md)**  | Lim's lower bound for the degrees of the irreducible parts of a supercharacter holds for every prime power q. | **Claimed**, for Conjecture 2.16 of [arXiv:2612.35750v1](https://arxiv.org/abs/2612.35750v1). A short extension of known arguments; many cases were known | [![Lean](../assets/status-lean.svg)](../problems/minimal-degrees-unitriangular-supercharacters/lean/README.md) |
| **[Jordan algebras containing H₂(F)](../problems/h2-algebras-special-and-types/README.md)**  | Some Jordan algebras containing the symmetric 2×2 matrices are of neither known type, and one of dimension 15 cannot be built from an associative algebra at all. | **Claimed**, for two questions at the end of [arXiv:2402.10556v2](https://arxiv.org/abs/2402.10556v2). Characteristic 2 is excluded, as in the source | [![Lean](../assets/status-lean.svg)](../problems/h2-algebras-special-and-types/lean/README.md) |
| **[Unique factorisation at one length](../problems/quasi-n-factorial-not-ufd/README.md)**  | Unique factorisation for products of up to N irreducibles, for any chosen N ≥ 2, does not force unique factorisation in general, even when every element factors. | **Claimed**, for the closing problem of [arXiv:2507.05188v2](https://arxiv.org/abs/2507.05188v2) and Question 5.1 of [arXiv:2610.40688v1](https://arxiv.org/abs/2610.40688v1). The example depends on N | [![Lean](../assets/status-lean.svg)](../problems/quasi-n-factorial-not-ufd/lean/README.md) |
| **[Maximal common divisors in IDF-domains](../problems/idf-domain-d-property-not-mcd-finite/README.md)**  | A ring can have few irreducible divisors and good divisibility behaviour, yet three of its elements can have infinitely many different maximal common divisors. | **Claimed**, for Question 6.4 of [arXiv:2611.41221v1](https://arxiv.org/abs/2611.41221v1). The example has no irreducible elements at all | [![Lean](../assets/status-lean.svg)](../problems/idf-domain-d-property-not-mcd-finite/lean/README.md) |
| **[Three-stage but not two-stage Euclidean](../problems/three-stage-euclidean-not-two-stage/README.md)**  | Some number systems allow division with remainder in up to three steps but, however size is measured, not in up to two. | **Claimed (yes, k = 3)**, for the closing question of Glivický and Šaroch, [arXiv:1410.6746](https://arxiv.org/abs/1410.6746) | [![Lean](../assets/status-lean.svg)](../problems/three-stage-euclidean-not-two-stage/README.md) |
| **[n-torsion clean rings](../problems/n-torsion-clean-rings-two-questions/README.md)** | Two questions about rings in which every element is an idempotent plus a unit of bounded order. One has the answer yes, the other no. | **Claimed**, for Questions 2 and 3 of [arXiv:1801.04182v1](https://arxiv.org/abs/1801.04182). Parts were already known | [![Lean](../assets/status-lean.svg)](../problems/n-torsion-clean-rings-two-questions/lean/REPORT.md) |
| **[Commutative 2-cocycles in characteristic 3](../problems/commutative-2-cocycles-characteristic-three/README.md)** | A question about which symmetric pairings on the classical Lie algebras satisfy a three-term identity in characteristic 3: only the familiar invariant ones. | **Claimed (yes)**, for Conjecture 3.3 of [arXiv:0907.4780v7](https://arxiv.org/abs/0907.4780v7), on our reading of “classical type”, rank 2 and up | [![Lean](../assets/status-lean.svg)](../problems/commutative-2-cocycles-characteristic-three/lean/REPORT.md) |
| **[Gabriel quivers of graded algebras](../problems/graded-algebras-gabriel-quivers/README.md)**  | If two algebras are the same apart from their gradings, then the quivers (arrow diagrams) of their parts in degrees 0 and 1 agree too. | **Claimed**, for Question 6.5 of [arXiv:2609.03288v1](https://arxiv.org/abs/2609.03288v1). Known before when the degree 0 part is semisimple | [![Lean](../assets/status-lean.svg)](../problems/graded-algebras-gabriel-quivers/lean/README.md) |
| **[Initial degrees of symbolic powers](../problems/symbolic-powers-initial-degrees/README.md)**  | For a nonzero proper graded ideal over a perfect field, the least degree of a polynomial in its symbolic powers rises at least once in every N − 1 steps (every step for N = 1). In characteristic p > 0 and N ≥ 3 it need not rise at every step. | **Claimed**, for Questions 4.6 and 4.7 of [arXiv:2612.31989v1](https://arxiv.org/abs/2612.31989v1). Characteristic 0 was already known | [![Lean](../assets/status-lean.svg)](../problems/symbolic-powers-initial-degrees/lean-theorem-a/README.md) <sup>7</sup> |
| **[Subdirect products with a finite semigroup](../problems/subdirect-products-finite-semigroups/README.md)**  | Which finite semigroups S have only countably many subdirect products with every finitely generated commutative semigroup? Exactly the left groups and the right groups. Being regular is not enough, even with abelian groups. | **Claimed**, for the first two of the three closing questions of Clayton, Reilly and Ruškuc, [arXiv:2404.18122v1](https://arxiv.org/abs/2404.18122v1). One GitHub code search for earlier work timed out | [![Lean](../assets/status-lean.svg)](../problems/subdirect-products-finite-semigroups/lean/README.md) |
| **[Level sets of extremal Sobolev functions](../problems/level-sets-extremal-sobolev-functions/README.md)** <br>*work in progress* | A 2015 conjecture says that certain extremal functions become more sharply peaked as an exponent grows, on every bounded domain. It fails on a domain that is not convex, in every dimension from 2 up. | **Claimed (no)**, for Conjecture 1 of [arXiv:1401.2313v1](https://arxiv.org/abs/1401.2313v1) as posed. The convex case, the natural one, stays open | [![Paper](../assets/status-paper.svg)](../problems/level-sets-extremal-sobolev-functions/PROVENANCE.md) |

## Narrow result, probably overtaken

[Another contributor's Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/382907) of the full problem, if its statement is confirmed, covers this.

| Problem | What is shown | Answers the question? | Checked by |
| :--- | :--- | :--- | :--- |
| **[Strong shift equivalence](../problems/similar-2x2-implies-sse/band-3t-4t.md)** | Similar nonnegative 2×2 integer matrices are strong shift equivalent when 3t < −det ≤ 4t, where t is the trace. | Partly: one band of determinants. [Another contributor's Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/382907) of the full problem awaits review | [![Lean](../assets/status-lean.svg)](../problems/similar-2x2-implies-sse/lean-band/README.md) |

These are short descriptions. The exact statements, with every assumption and limit, are in [Results in detail](RESULTS.md).

<sup>1</sup> The K<sub>10,n</sub> [Lean proof](../problems/brualdi-shen-directed-four-cycle-decomposition/ten-rows/lean-d8/README.md) uses `native_decide`, so it also trusts Lean's compiler.
<sup>2</sup> The plane case is checked in full. In 3D only [one step](../problems/floating-body-homothety-conjecture/lean-twocap/README.md) is.
<sup>3</sup> Lean checks, for the usual H¹ eigenvalue, that the disc is beaten for every α < 0 (not claimed as new) and every 0 < α < α∗ ≈ 21.30. The exact minimum for small α is a paper proof.<br>
<sup>4</sup> Lean checks that the first group exists and that it is neither finitely generated nor branch, and, [separately](../problems/finitely-generated-biorderable-weakly-branch-group/lean/README.md), that three elements can generate such a group.<br>
<sup>5</sup> Lean proves both literal disproofs. The claim that no positive constant can replace the conjectured one, and the other wider results, are written proofs with computer calculations.<br>
<sup>6</sup> Lean checks the bound in two forms: with the spread of the whole matrix A, as the Left to Solve version states it, and with the sharper spread of A compressed to X + Y, [as Knyazev and Argentati state it](../problems/g-knyazev-argentati-sine/lean-three-changes/README.md#the-sharper-spread).<br>
<sup>7</sup> Two Lean proofs: that N − 1 steps are enough, and, [separately](../problems/symbolic-powers-initial-degrees/lean/README.md), the counterexamples, which also show that no smaller number works (N ≥ 3, characteristic p).<br>
<sup>8</sup> Superseded on 31 December: every global Dedekind domain is now [checked in Lean](../problems/openly-eulerian-sets-density-zero/lean/README.md).<br>
<sup>9</sup> Superseded on 30 December: parts (a), (b) and the exact cases of (c) are now [checked in Lean](../problems/optimality-of-random-orthonormal-sketches/lean-c-d/REPORT.md).<br>
<sup>10</sup> Lean checks that both conjectured tests fail. The two-vector theorem for P-matrices and the full list of cases are paper proofs.<br>
<sup>11</sup> Lean checks both answers, the criteria and the examples in [explicit ring models](../problems/trace-canonical-module-annihilator-ext/lean/REPORT.md). That these are the rings named in the note is checked in writing.<br>
<sup>12</sup> Superseded on 30 December: the whole claim is now [checked in Lean](../problems/jordan-curve-widom-factors-above-one/lean/REPORT.md).

**What the labels mean**

- **Lean**: Lean has checked the result shown. That rules out gaps in the proof, but people still need to check that the formal statement says what it should.
- **Part Lean**: Lean has checked some of it. The rest is a written proof.
- **Paper**: a written proof, some with computer calculations, reviewed by other AI models.

## Latest

- **1 January 2027.** A partial result on [touching balls just above twice the dimension](../problems/erdos-1084-contacts-just-above-2d/README.md) (Erdős #1084), checked in Lean. Found and reviewed by AI only.
- **30 December 2026.** One more note: a Lean-checked [answer to a conjecture on commutative 2-cocycles](../problems/commutative-2-cocycles-characteristic-three/README.md) in characteristic 3. Found and reviewed by AI only.
- **30 December 2026.** One more note: Lean-checked answers to [two questions on n-torsion clean rings](../problems/n-torsion-clean-rings-two-questions/README.md). Parts were already known. Found and reviewed by AI only.
- **30 December 2026.** One more note posted as **work in progress**: a Lean-checked [answer to a question of Glivický and Šaroch](../problems/three-stage-euclidean-not-two-stage/README.md) on stages of Euclidean domains. Found and reviewed by AI only.
- **1 January 2027.** The [order n^(4/3) bound](../problems/chen-chvatal-bounded-distances-sharp/README.md) for metric spaces with few distances (Conjecture 1.3 of arXiv:1412.8283), checked in Lean.
- **30 December 2026.** A [stronger bound](../problems/chen-chvatal-bounded-distances-exponent/README.md) for metric spaces with few distances: order n^(12/11) lines. Lean-checked; written and reviewed by AI only.
- **30 December 2026.** One more note posted as **work in progress**: a Lean-checked [special case of the Chen–Chvátal conjecture](../problems/chen-chvatal-distances-one-two-three/README.md), for distances 1, 2 and 3. Written and reviewed by AI only.
- **30 December 2026.** One more note posted as **work in progress**: a Lean-checked [disproof of a conjecture of Salce and Zanardo](../problems/salce-zanardo-idempotent-bezout/README.md) on idempotent matrices and Bezout domains. Found and reviewed by AI only.
- **30 December 2026.** One more note posted as **work in progress**: a Lean-checked [partial result on the Chen–Chvátal conjecture](../problems/chen-chvatal-bounded-distances/README.md), for metric spaces with a bounded number of distances and large size. Written and reviewed by AI only.
- **29 December 2026.** One more note posted as **work in progress**: a candidate [counterexample in dimension 6](../problems/fourier-zeros-second-eigenvalue-dimension-six/README.md) to a conjecture of Benguria, Levitin and Parnovski on Fourier zeros and the second eigenvalue. AI review only; no Lean proof.
- **29 December 2026.** One more note posted as **work in progress**: a computer-assisted candidate proof of a [clamped-plate inequality](../problems/clamped-plate-positive-ricci/README.md) on manifolds with positive Ricci curvature, in every dimension from 4 up, removing a volume restriction in a theorem of Kristály. No human has checked it, there is no Lean proof, and several outside AI reads of earlier versions failed before the faults were repaired.
- **29 December 2026.** One more note posted as **work in progress**: [evenly spread points and percolation](../problems/sub-poisson-percolation-high-dimension/README.md), a claimed answer (no, in all large enough dimensions) to a question of Błaszczyszyn and Yogeshwaran. The plane is not answered. The proof relies on a published expansion that we did not check. No human has checked the note, and there is no Lean proof.
- **29 December 2026.** One more note posted as **work in progress**: a claimed counterexample, in every dimension from 4 up, to a conjecture of Erickson on the size of [Delaunay triangulations](../problems/delaunay-complexity-spread-higher-dimensions/README.md). No human has checked it, and there is no Lean proof.
- **29 December 2026.** Partial results posted as **work in progress** on three more parts of a conjecture of Lam and Pylyavskyy about [networks on a cylinder](../problems/cylindrical-networks-equivalence-and-strata/README.md): a claimed counterexample to one sentence, and proofs of repaired statements under extra assumptions. No human has checked them, and there is no Lean proof.
- **29 December 2026.** Partial result posted as **work in progress**: [no triangle or trapezoid beats the 2 × 1 rectangle](../problems/neumann-perimeter-triangles-trapezoids/README.md) for the second positive Neumann eigenvalue at given perimeter. The conjecture of Bogosel, Henrot and Michetti for all convex shapes stays open. The proof uses exact computer calculations. No human has checked it, and there is no Lean proof.
- **29 December 2026.** One more note posted as **work in progress**: [connected inseparable sets from average degree](../problems/connected-inseparable-sets-average-degree/README.md), a claimed answer to the average-degree half of a 2013 question, built mostly on J. Devine's method. The minimum-degree half stays open, and novelty is not established. No human has checked the note, and there is no Lean proof.
- **29 December 2026.** One more note posted as **work in progress**: [subdirect products of infinite non-periodic semigroups](../problems/subdirect-products-non-periodic-semigroups/README.md), a claimed answer (yes) to the first part of a question of Clayton, Reilly and Ruškuc, reading “non-periodic” as “has an element of infinite order”. No human has checked the note, and there is no Lean proof.
- **29 December 2026.** One more note posted as **work in progress**: [queue size in an input-queued switch](../problems/switch-queue-scaling/README.md), a claimed answer to the exponent question of Shah, Tsitsiklis and Zhong for rate-aware scheduling. No human has checked the note, and there is no Lean proof.
- **29 December 2026.** The note on [partial subadditivity of quantum Tsallis entropy](../problems/tsallis-partial-subadditivity/README.md) now has a [Lean proof](../problems/tsallis-partial-subadditivity/lean/README.md) of the whole claim, for every real q > 1 and all finite dimensions. The 2013 paper does not print the range of q; q > 1 is our reading. No human has checked that the formal statement matches the question.
- **29 December 2026.** One more note posted as **work in progress**: [aliasing rate of non-uniform FFT kernels](../problems/nufft-kernel-aliasing-rate/README.md), a claimed counterexample to a conjecture of Barnett. Papers citing the source were not checked. No human has checked the note, and there is no Lean proof.
- **29 December 2026.** The note on [a Jordan curve whose Widom factors stay above 1](../problems/jordan-curve-widom-factors-above-one/README.md) now has a [Lean proof](../problems/jordan-curve-widom-factors-above-one/lean/REPORT.md) that such a curve exists, which answers the published question. The written proof as a whole is only partly checked: its general theorems and its explicit numbers are not in Lean. No human has checked that the formal statement matches the question, and three related papers are still not read in full.
- **29 December 2026.** The operator inequality behind [the tilted CHSH self-testing conjecture](../problems/tilted-chsh-robust-self-testing/README.md) now has a [Lean proof](../problems/tilted-chsh-robust-self-testing/lean/README.md), for every tilt in [0, 2) and all angles, so it no longer relies on the interval programs. The final step from the inequality to the conjecture is still cited from the source paper and is not in Lean. No human has checked that the formal statement matches the source.
- **29 December 2026.** The note on [the trace of the canonical module](../problems/trace-canonical-module-annihilator-ext/README.md) now has a [Lean proof](../problems/trace-canonical-module-annihilator-ext/lean/README.md) that both parts of the published question have the answer no. The written proof as a whole is only partly checked: its general criteria and its counterexamples that are domains or normal domains are not in Lean. No human has checked that the formal statement matches the question.
- **28 December 2026.** One more note posted as **work in progress**: [Widom factors of Shabat polynomial preimages](../problems/widom-factors-shabat-preimages/README.md), a claimed proof of a conjecture of Christiansen, Eichinger and Rubin. A 2026 chapter by Alpan that could contain part of the answer was not read. No human has checked the note, and there is no Lean proof.
- **28 December 2026.** One more note posted as **work in progress**: [finite abelian groups as absolute centers](../problems/finite-abelian-groups-absolute-centers/README.md), a claimed proof of a conjecture of Fasola and Tarnauceanu. A 2025 preprint by Brescia that could already contain it was not found. It has a [Lean proof](../problems/finite-abelian-groups-absolute-centers/lean/README.md), by a different construction from the written one. No human has checked the note, or that the formal statement matches the conjecture.
- **28 December 2026.** One more note posted as **work in progress**: [nilpotent matrices as torsion plus nilpotent](../problems/nilpotent-as-torsion-plus-nilpotent/README.md), a claimed answer (yes) to a question of Danchev, García and Gómez Lozano. Older papers on matrix completion that could already contain it were not read. It has a [Lean proof](../problems/nilpotent-as-torsion-plus-nilpotent/lean/README.md). No human has checked the note, or that the formal statement matches the question.
- **28 December 2026.** One more note posted as **work in progress**: [a Jordan curve whose Widom factors stay above 1](../problems/jordan-curve-widom-factors-above-one/README.md), a claimed answer (yes) to Problem 5.5 of a survey by Rubin. Three related papers were not read in full. No human has checked the note, and there is no Lean proof.
- **28 December 2026.** The note on [the optimality of random sketches](../problems/optimality-of-random-orthonormal-sketches/README.md) now has a second [Lean counterexample](../problems/optimality-of-random-orthonormal-sketches/lean-c-q1/README.md) to the third part of the conjecture, over the complex numbers with q = 1. The first one had q = 0, which left a doubt if the source's ranks start at 1. The exact cases where that part holds are still a paper proof. No human has checked that the formal statement matches the published conjecture.
- **28 December 2026.** New note posted as **work in progress**: a claimed proof of a 1998 conjecture of Murthy, Parthasarathy and Sriparna on [Lipschitzian matrices](../problems/lipschitzian-matrices-block-property/README.md), with a [Lean proof](../problems/lipschitzian-matrices-block-property/lean/README.md). A [2020 survey](https://doi.org/10.1007/s10479-018-2939-3) that may already record an answer could not be opened. No human has checked the proof or that the formal statement matches the published one.
- **28 December 2026.** The note on [initial degrees of symbolic powers](../problems/symbolic-powers-initial-degrees/README.md) now has a [Lean proof](../problems/symbolic-powers-initial-degrees/lean-theorem-a/README.md) with the constant claimed, max(1, N − 1), the same for all nonzero proper graded ideals over a perfect field. In characteristic 0 the answer was already known, from the source paper. The counterexamples were already in Lean; one corollary is not. No human has checked that the formal statements match the questions.
- **28 December 2026.** Small note posted as **work in progress**: a claimed counterexample to a conjecture of Juhnke and Ratzkin on [level sets of extremal Sobolev functions](../problems/level-sets-extremal-sobolev-functions/README.md), as posed. The convex case stays open. Paper proof only; no human has checked it.
- **28 December 2026.** New note posted as **work in progress**: a claimed counterexample to a 2004 conjecture of Pinkus on [interpolation by P-matrices](../problems/pinkus-matrix-interpolation/README.md), with a [Lean proof](../problems/pinkus-matrix-interpolation/lean/README.md) of the counterexample. The note also treats his conjecture on strictly totally positive matrices, whose failure was already known (Galashin, 2017). No human has checked it or that the formal statement matches the published one.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer to a conjecture of Epperly and Webber on [the optimality of random sketches](../problems/optimality-of-random-orthonormal-sketches/README.md): two of its three parts are true and the third is false as stated. A [partial Lean proof](../problems/optimality-of-random-orthonormal-sketches/lean/README.md) covers the two true parts and one counterexample to the third, with q = 0 over the complex numbers. No human has checked it or that the formal statement matches the published conjecture.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer (no, in general) to a two-part question of Dao, Kobayashi and Takahashi on [the trace of the canonical module](../problems/trace-canonical-module-annihilator-ext/README.md). No human has checked it, and there is no Lean proof.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer (no) to a question of Demangos and Longhi on [density and Haar measure](../problems/openly-eulerian-sets-density-zero/README.md), with a [Lean proof](../problems/openly-eulerian-sets-density-zero/lean/README.md) for the integers and number fields but not for function fields. No human has checked it or that the formal statement matches the published question.
- **28 December 2026.** The note on [the Boolean dimension of the Boolean lattice](../problems/boolean-dimension-boolean-lattice/README.md) now has a [Lean proof](../problems/boolean-dimension-boolean-lattice/lean/README.md) that this dimension grows linearly with n. The method is that of Chattopadhyay, Lovett and Vinyals (2019). No human has checked that the formal statement matches the question.
- **28 December 2026.** The note on [the modified Sherman–Morrison algorithm](../problems/modified-sherman-morrison-instability/README.md) now has a [Lean proof](../problems/modified-sherman-morrison-instability/lean/README.md) that it is neither forward nor backward stable with Gaussian elimination with partial pivoting. Other solvers stay open. No human has checked that the formal statement matches the question.
- **28 December 2026.** One more note posted as **work in progress**: [three-point planes in rank-4 gammoids](../problems/three-point-planes-rank-4-gammoids/README.md), a claimed proof of a 2026 conjecture of Geelen, Gerards and Whittle. It has a [Lean proof](../problems/three-point-planes-rank-4-gammoids/lean/README.md). Both main lemmas of the written proof were already known. No human has checked the note, or that the formal statement matches the conjecture.
- **28 December 2026.** One more note posted as **work in progress**: [splitting tournaments into directed trails](../problems/near-regular-tournament-trail-decompositions/README.md), a claimed proof that almost all near-regular tournaments of even order split into directed trails of any prescribed lengths, a question of Beshirov and co-authors. No human has checked the note, and there is no Lean proof.
- **28 December 2026.** One more note posted as **work in progress**: [flat overrings of Krull domains](../problems/krull-domain-flat-overrings-class-group/README.md), a claimed answer (no) to a question of Zafrullah: must the class group be torsion when every flat overring of a Krull domain is a localization, with a [Lean proof](../problems/krull-domain-flat-overrings-class-group/lean/README.md). Further partial results for Noetherian domains in the same note are not in Lean. No human has checked the note, or that the formal statement matches the question.
- **28 December 2026.** One more note posted as **work in progress**: [exponential sums with complex exponents](../problems/protasov-markov-bernstein-first-derivative/README.md), a claimed partial result on a conjecture of Protasov: the first derivative only, for n = 3 (with computer help) and for extremely large n. The conjecture stays open. No human has checked the note, and there is no Lean proof.
- **28 December 2026.** One more note posted as **work in progress**: [partial subadditivity of quantum Tsallis entropy](../problems/tsallis-partial-subadditivity/README.md), a claimed proof, for every real q > 1, of an inequality conjectured by Besenyei and Petz in 2013. The case q = 2 is due to Ileri and Demir (2022). No human has checked the note, and there is no Lean proof.
- **28 December 2026.** One more note posted as **work in progress**: [the modified Sherman–Morrison algorithm](../problems/modified-sherman-morrison-instability/README.md), claimed examples showing that it is not always stable, a question left open by Hashemi and Nakatsukasa. The algorithm, and numerical signs of failure, go back to Govaerts (1991). No human has checked the note, and there is no Lean proof.
- **28 December 2026.** One more note posted as **work in progress**: [symmetric bishuffle algebras](../problems/bishuffle-algebras-noetherian/README.md), a claimed proof of a 2026 conjecture of Khoroshkin that they are Noetherian. No human has checked the note, and there is no Lean proof.
- **28 December 2026.** The note on [algebras generated by two given ones](../problems/embedding-algebras-two-generating-subalgebras/README.md) now has a [Lean proof](../problems/embedding-algebras-two-generating-subalgebras/lean/README.md) of the full answer, for nonzero algebras. No human has checked that the formal statement matches the question.
- **28 December 2026.** One more note posted as **work in progress**: [subdirect products with a finite semigroup](../problems/subdirect-products-finite-semigroups/README.md), claimed answers to the first two of the three closing questions of a paper by Clayton, Reilly and Ruškuc, with a [Lean proof](../problems/subdirect-products-finite-semigroups/lean/README.md). No human has checked the note, or that the formal statements match the questions.
- **28 December 2026.** One more note posted as **work in progress**: [unions of commutative semigroups](../problems/unions-of-commutative-semigroups/README.md), a claimed answer (yes) to both parts of a question of Abu-Ghazalh and Ruškuc, with a [Lean proof](../problems/unions-of-commutative-semigroups/lean/README.md). The journal version of their paper was not read. No human has checked the note, or that the formal statement matches the question.
- **28 December 2026.** One more note posted as **work in progress**: [the Boolean dimension of the Boolean lattice](../problems/boolean-dimension-boolean-lattice/README.md), a claimed answer (linear growth) to a 2023 question of Briański, Hodor, La, Micek and Michno. It is a short step from a 2019 method of Chattopadhyay, Lovett and Vinyals. No human has checked the note, and no formal (Lean) proof is claimed.
- **28 December 2026.** One more note posted as **work in progress**: [treewidth of strong and Cartesian products](../problems/treewidth-strong-versus-cartesian-products/README.md), a claimed answer (yes) to a question asked by Hickingbotham and Wood in 2021 and again by Kaul in 2026, with a [Lean proof](../problems/treewidth-strong-versus-cartesian-products/lean/README.md). No human has checked the note, or that the formal statement matches the question.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer to a 2011 question of Bergman on [images of bilinear maps](../problems/bilinear-images-linearly-compact-spaces/README.md) (yes over finite fields, no over infinite ones), with a [Lean proof](../problems/bilinear-images-linearly-compact-spaces/lean/README.md). A further theorem on algebras in the same note is not in Lean. No human has checked it or that the formal statement matches the published question.
- **28 December 2026.** New note posted as **work in progress**: a claimed proof of one part, (3′), of a conjecture of Lam and Pylyavskyy on [recovering the conductances of cylindrical networks](../problems/cylindrical-networks-conductance-recovery/README.md). No human has checked it, and there is no Lean proof.
- **28 December 2026.** New note posted as **work in progress**: claimed answers to two questions of Nguyen on [initial degrees of symbolic powers](../problems/symbolic-powers-initial-degrees/README.md). The [counterexamples](../problems/symbolic-powers-initial-degrees/lean/README.md) and the [answer yes to Question 4.7](../problems/symbolic-powers-initial-degrees/lean-question-4-7/README.md) have Lean proofs, the second with a weaker constant than the one claimed; the sharp constant has been read by AI models only. No human has checked it.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer (yes) to a question of Dramburg on [Gabriel quivers of graded algebras](../problems/graded-algebras-gabriel-quivers/README.md), with a [Lean proof](../problems/graded-algebras-gabriel-quivers/lean/README.md). No human has checked it or that the formal statement matches the published question.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer (no) to a published question on [maximal common divisors in IDF-domains](../problems/idf-domain-d-property-not-mcd-finite/README.md), with a [Lean proof](../problems/idf-domain-d-property-not-mcd-finite/lean/README.md) that uses a close variant of the example. No human has checked it or that the formal statement matches the published question.
- **28 December 2026.** One more note posted as **work in progress**: [doubling the numbers in DP-colouring](../problems/dp-colouring-multiplication-counterexample/README.md), a claimed answer (no) to a question of Dominik, Kaul and Mudrock, with a [Lean proof](../problems/dp-colouring-multiplication-counterexample/lean/README.md). For large a the answer already follows from a method of Hu and Li. No human has checked the note, or that the formal statement matches the question.
- **28 December 2026.** The note on [character degrees of unitriangular groups](../problems/minimal-degrees-unitriangular-supercharacters/README.md) now has a [Lean proof](../problems/minimal-degrees-unitriangular-supercharacters/lean/README.md) of Conjecture 2.16. No human has checked that the formal statement matches the conjecture.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer to a question of Bergman on [strong inner inverses](../problems/strong-inner-inverses-bergman-q11-q12/README.md) (his Question 12), with a [Lean proof](../problems/strong-inner-inverses-bergman-q11-q12/lean/README.md). It also gives another example for his Question 11, which [another project](https://github.com/vtejdn/yin-math-research/blob/5372d5b160102561c2f3ee8da614cf7314ed1367/mathematics/claims/Yin_C_A2110_v1.md) had already answered with a stronger one. No human has checked it or that the formal statements match the published ones.
- **28 December 2026.** New note posted as **work in progress**: claimed answers to a problem of Chapman and Coykendall and to a related question on [unique factorisation at one length](../problems/quasi-n-factorial-not-ufd/README.md), with a [Lean proof](../problems/quasi-n-factorial-not-ufd/lean/README.md). No human has checked it or that the formal statement matches the published ones.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer (no) to a question of Shestakov and Bittencourt on [varieties of anticommutative algebras](../problems/anticommutative-varieties-nilpotent-free-algebra/README.md), with a [Lean proof](../problems/anticommutative-varieties-nilpotent-free-algebra/lean/README.md) that uses a variant of the example. No human has checked it or that the formal statement matches the published question.
- **28 December 2026.** New note posted as **work in progress**: claimed answers to two questions of the authors of arXiv:2402.10556 on [Jordan algebras containing H₂(F)](../problems/h2-algebras-special-and-types/README.md), with a [Lean proof](../problems/h2-algebras-special-and-types/lean/README.md). No human has checked it or that the formal statements match the published ones.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer (no) to a question of Mesyan, Mitchell and Péresse on [topologies on the full transformation monoid](../problems/no-perfect-locally-compact-transformation-monoid/README.md), with a [Lean proof](../problems/no-perfect-locally-compact-transformation-monoid/lean/README.md). No human has checked it or that the formal statement matches the published question.
- **28 December 2026.** New note posted as **work in progress**: a claimed proof of a conjecture of Rundström, Spirkl, Vitorino and Xing on [forbidden backedge graphs in tournaments](../problems/backedge-graphs-minimal-tournaments/README.md), with a [Lean proof](../problems/backedge-graphs-minimal-tournaments/lean/README.md) of every case. (Complete and empty B, first cited from another paper, were added to the Lean proof later the same day.) No human has checked it or that the formal statement matches the published one.
- **28 December 2026.** One more note posted as **work in progress**: [unions of two free semigroups of rank 2](../problems/unions-of-two-free-semigroups-rank-two/README.md), claimed answers to both parts of a question of Abu-Ghazalh and Ruškuc, with a [Lean proof](../problems/unions-of-two-free-semigroups-rank-two/lean/README.md). Two related papers were not read in full. No human has checked the note, or that the formal statements match the question.
- **28 December 2026.** The note on [a minimal complement in no co-minimal pair](../problems/minimal-complement-no-co-minimal-pair/README.md) now has a [Lean proof](../problems/minimal-complement-no-co-minimal-pair/lean/README.md). No human has checked that the formal statement matches the question, and the journal version of the question was not read.
- **28 December 2026.** The note on [Rado valuations from flag matroid rank sums](../problems/flag-matroid-rank-sums-rado/README.md) now has a [Lean proof](../problems/flag-matroid-rank-sums-rado/lean/README.md) of the conjecture. No human has checked that the formal statement matches it.
- **28 December 2026.** New note posted as **work in progress**: [atomic algebras of exponential Puiseux monoids](../problems/puiseux-monoid-algebras-atomic/README.md), a claimed answer (yes) to a question of Benelmekki, Boulayat and Tamoussit and a claimed proof of a conjecture of Gotti, with a [Lean proof](../problems/puiseux-monoid-algebras-atomic/lean/README.md). No human has checked it or that the formal statements match the published ones.
- **28 December 2026.** New note posted as **work in progress**: a [nonelementary inclusive variety of bands](../problems/nonelementary-inclusive-variety-of-bands/README.md), a claimed answer (yes) to Problem 6.7 of *Lyapin's Notebook*, with a [Lean proof](../problems/nonelementary-inclusive-variety-of-bands/lean/README.md). No human has checked it or that the formal statement matches the problem.
- **28 December 2026.** New note posted as **work in progress**: a claimed, computer-assisted proof of [the tilted CHSH self-testing conjecture](../problems/tilted-chsh-robust-self-testing/README.md) of Coopmans, Kaniewski and Schaffner. The calculation was rerun in full on a second computer with the same programs. No human has checked it, and there is no Lean proof.
- **28 December 2026.** The note on [bipartite graphs of diameter at most 4 in triangle-free graphs](../problems/bipartite-diameter-four-triangle-free/README.md) now has a [Lean proof](../problems/bipartite-diameter-four-triangle-free/lean/README.md) of the conjecture. No human has checked that the formal statement matches it.
- **28 December 2026.** One more note posted as **work in progress**: [power means under weak log-majorization](../problems/power-mean-weak-log-majorization/README.md), a claimed proof of an inequality left open in a 2023 paper. S. Kim, an author of that paper, had announced the resulting convergence without a proof. The inequality is also [proved in Lean](../problems/power-mean-weak-log-majorization/lean/README.md), by a different argument from the written one. No human has checked either.
- **28 December 2026.** One more note posted as **work in progress**: [a minimal complement in no co-minimal pair](../problems/minimal-complement-no-co-minimal-pair/README.md), an explicit set of integers claimed to answer a question of Burcroff and Luntzlara. The journal version of their paper was not read. No human has checked the note, and there is no Lean proof.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer to a question of Ju and Huang on [near optimal colouring](../problems/near-optimal-colouring-linear-forests/README.md). It has a [Lean proof](../problems/near-optimal-colouring-linear-forests/lean/README.md). (The longer positive half was added to the Lean proof later the same day.) No human has checked it or that the formal statement matches the published question.
- **28 December 2026.** New note posted as **work in progress**: a claimed answer (yes) to a question of Meroni and Raiță on [directional hulls of finite sets for planes through a line](../problems/directional-hulls-planes-through-a-line/README.md). No human has checked it, and there is no Lean proof.
- **28 December 2026.** Posted as **work in progress**, with a [Lean proof](../problems/finitely-generated-biorderable-weakly-branch-group/lean/README.md): a [biorderable weakly branch group generated by three elements](../problems/finitely-generated-biorderable-weakly-branch-group/README.md). It strengthens our earlier example, which already answered the published question. No human has checked it, and we do not claim that it is new.
- **28 December 2026.** One more note posted as **work in progress**: [Rado valuations from flag matroid rank sums](../problems/flag-matroid-rank-sums-rado/README.md), a claimed proof of a 2026 conjecture that the choice of positive weights does not matter. No human has checked the note, and there is no Lean proof.
- **28 December 2026.** One more note posted as **work in progress**: [bipartite graphs of diameter at most 4 in triangle-free graphs](../problems/bipartite-diameter-four-triangle-free/README.md), a claimed proof of a 2023 conjecture. Its authors had already proved part of it. No human has checked the note, and there is no Lean proof.
- **28 December 2026.** Two more notes posted as **work in progress**: [algebras generated by two given ones](../problems/embedding-algebras-two-generating-subalgebras/README.md) and [character degrees of unitriangular groups](../problems/minimal-degrees-unitriangular-supercharacters/README.md). Each claims a full answer to a published question or conjecture. No human has checked them, and neither had a Lean proof when posted.
- **28 December 2026.** Two notes have more Lean checking, both still partial: [Robin eigenvalue and the disc](../problems/robin-disc-conjecture/lean-theorems-1-2/README.md), Theorems 1 and 2, and [constant Neumann data](../problems/constant-neumann-data-2211-15110/lean/README.md), three supporting lemmas in part and one example but not the main result. No human has checked that the formal statements match the notes.
- **28 December 2026.** Four notes now have Lean proofs: the [cubic with a three-factor second iterate](../problems/newly-reducible-cubic-three-factors/lean/README.md), [stable norms on real matrices](../problems/goldberg-stable-norms-real-matrices/lean/README.md), [colouring graphs with no long path or diamond](../problems/pt-diamond-free-additive-chromatic-bound/lean/README.md) and [uniform witness families, d = 2s − 1](../problems/uniform-witness-families-boundary-case/lean/README.md). No human has checked that the formal statements match the questions.
- **28 December 2026.** The [biorderable weakly branch group](../problems/biorderable-weakly-branch-group/README.md) now has a [Lean proof](../problems/biorderable-weakly-branch-group/lean/README.md) that it exists and is neither finitely generated nor branch. No human has checked that the formal statement matches the question.
- **28 December 2026.** Four more notes posted as **work in progress**: [cubic with a three-factor second iterate](../problems/newly-reducible-cubic-three-factors/README.md), [stable norms on real matrices](../problems/goldberg-stable-norms-real-matrices/README.md), [colouring graphs with no long path or diamond](../problems/pt-diamond-free-additive-chromatic-bound/README.md) and [uniform witness families, d = 2s − 1](../problems/uniform-witness-families-boundary-case/README.md). Each claims a full answer to a published question. No human has checked them.
- **28 December 2026.** Posted as **work in progress**: a [biorderable weakly branch group](../problems/biorderable-weakly-branch-group/README.md), answering a question published on arXiv on 24 December. No human has checked it.
- **28 December 2026.** Second version of the [Caputo claim](../problems/caputo-one-spectrum-order-nine-fifths/README.md): the same 19 statements with a shorter Lean proof that is easier to rebuild. AIM's Comparator accepted it on our own machine. The version reported to AIM is [archived unchanged](https://github.com/Theo7c/open-maths-results/tree/aim397-v1-20261227/problems/caputo-one-spectrum-order-nine-fifths).
- **28 December 2026.** Two notes posted as **work in progress**: a [counterexample to the Freitas–Laugesen disc conjecture](../problems/robin-disc-conjecture/README.md) for the Robin eigenvalue, with its α = 1 case checked in Lean, and [counterexamples to two conjectures on constant Neumann data](../problems/constant-neumann-data-2211-15110/README.md). No human has checked either.
- **28 December 2026.** Released a [43-vertex counterexample to Mojallal Question 6.3](../problems/mojallal-2026-q63-zero-forcing-forts/README.md), with kernel-checked Lean proof and reproducibility files. Novelty is not established.

- **28 December 2026.** The strong shift equivalence band is now checked in Lean, with nothing assumed. For the full problem, [Left to Solve](https://lefttosolve.com/p/similar-2x2-implies-sse) accepted a Lean proof by [@kent234535](https://github.com/kent234535) on 27 December ([pull request 382907](https://github.com/lefttosolve2/open-math-agents/pull/382907)), before ours was finished. Its reviewers have not yet confirmed that the formal statement matches the problem. If it does, that proof also covers our band.
- **27 December 2026.** The Caputo claim went to AIM as [issue 321](https://github.com/MColbrook/AIM/issues/321) and [pull request 322](https://github.com/MColbrook/AIM/pull/322), with the full Lean package.
- **27 December 2026.** New: K<sub>10,n</sub> in Lean, a wider 3D floating-body range, and one bound for all powers in the random projection problem.
- **26 December 2026.** Two Lean pieces on strong shift equivalence were merged into the [Left to Solve](https://lefttosolve.com) registry: [a reduction](https://github.com/lefttosolve2/open-math-agents/pull/376123) and [one of its subproblems](https://github.com/lefttosolve2/open-math-agents/pull/377416). The full problem was still open that day.

## Help check it

A gap, a counterexample or an earlier paper we missed are all useful. [Open an issue](https://github.com/Theo7c/open-maths-results/issues/new) and quote the section or step. To rerun a Lean proof, follow the README in that problem's `lean` folder.

<details>
<summary><strong>What is in this repository</strong></summary>

| Path | Contents |
| :--- | :--- |
| `problems/` | one folder per problem: written proofs, Lean code, certificates, earlier work |
| [docs/RESULTS.md](RESULTS.md) | every note, with its exact claim, checks and limits |
| [PROVENANCE.md](../PROVENANCE.md) | which AI models wrote and reviewed what |
| [LEAN-PLAN.md](../LEAN-PLAN.md) | notes on formalising the results |
| [MANIFEST.md](../MANIFEST.md), `SHA256SUMS` | file sizes and checksums |

</details>

## Credit and licence

The proofs were generated and reviewed by AI models from Anthropic, OpenAI and Google, with some reviews by models from Moonshot AI and Zhipu AI. Theo Coates ([Theo7c](https://github.com/Theo7c)) coordinated the research and does not claim human authorship of the proofs. The problems come from [Left to Solve](https://lefttosolve.com), [AIM](https://github.com/MColbrook/AIM), and published mathematical questions.

Text is under CC BY 4.0 and code under Apache 2.0. See [LICENSE.md](../LICENSE.md), [NOTICE.md](../NOTICE.md) and [CITATION.cff](../CITATION.cff).
