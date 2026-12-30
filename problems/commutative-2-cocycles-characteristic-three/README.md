# In characteristic 3, commutative 2-cocycles on classical Lie algebras other than sl(2) are the symmetric invariant forms

*AI-written; AI reviews only; not peer reviewed; novelty not established. 28 December 2026, updated 30 December 2026. The two main theorems, their quotients and forms are checked in Lean 4. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

A. Dzhumadil'daev and P. Zusmanovich, "Commutative 2-cocycles on Lie algebras", [arXiv:0907.4780v7](https://arxiv.org/abs/0907.4780v7), J. Algebra 324 (2010), 732-748, Conjecture 3.3:

> "The space of commutative 2-cocycles on a finite-dimensional Lie algebra of classical type different from sl(2), over the field of characteristic 3, coincides with the space of symmetric bilinear invariant forms (and, hence, by Conjecture 3.2, is 1-dimensional)."

A commutative 2-cocycle on a Lie algebra L is a symmetric bilinear form φ with φ([x,y],z) + φ([z,x],y) + φ([y,z],x) = 0 for all x, y, z. In the paper, "classical type" covers the algebras given by the usual Chevalley basis construction, which need not be simple in small characteristic, and their central simple quotients. Conjecture 3.2 says that symmetric invariant forms on a central Lie algebra of classical type form a 1-dimensional space, in any characteristic.

## What is claimed

Scope: both clauses of Conjecture 3.3 for the usual split Chevalley-basis algebras of irreducible rank at least 2, their nonzero quotients, and algebras that become one of these over an extension field. Equality of the two spaces also holds on the zero quotient. Rank 1 (sl(2) and its relatives) is excluded throughout, forms included. Not all isogeny types. That these algebras are what the paper calls "classical type" is our mathematical reading of its section 3, not a Lean statement.

Let K be any field of characteristic 3, and L the Lie algebra over K given by a Chevalley basis of an irreducible root system of rank >= 2.

- **Theorem 1.** On L, and on every quotient of L, the commutative 2-cocycles are exactly the symmetric invariant bilinear forms.
- **Theorem 2.** That space is 1-dimensional for L and for every quotient of L by a proper ideal. So the clause "hence 1-dimensional" is proved here directly for these algebras, without assuming Conjecture 3.2.
- Both statements pass to forms of these algebras over non-closed fields (algebras that become one of them over the algebraic closure).

How: L is graded by the root lattice itself, not by weights modulo 3. A few instances of the cocycle equation remove every part of nonzero degree, in all types at once. What is left has degree 0, and Lemma 3.1 of the paper then gives invariance. The argument does not use the computer checks.

## What is not claimed

- **Other isogeny types.** The proof of Theorem 1 also covers them, but the dimension can differ. For example it is 2 for the Lie algebra of SL_9/μ_3 in characteristic 3. That algebra is outside the paper's definition, so it is not a counterexample to the conjecture. See the last section of [proof.md](proof.md).
- Forms over a field K that do not become one of the algebras above over an algebraic closure of K (for example Weil restrictions with [E:K] > 1): the dimension clause is not claimed for them.
- Conjecture 3.2 in characteristics other than 3.
- Lie algebras not of classical type. The paper itself shows that the statement fails for Zassenhaus algebras.
- Novelty. See [PRIOR-ART.md](PRIOR-ART.md), including the sources that could not be read.

## Files

- [lean/REPORT.md](lean/REPORT.md): the Lean proof of both theorems, for the split algebras, their quotients and forms: exact statements, and what is not formalised. The recorded check is `lean/replay-log.txt`. The auxiliary theorem `all_types` shows the hypotheses can be met, but does not prove that the base it returns has the named Cartan matrix.
- [proof.md](proof.md): the theorems and their proofs.
- [reviews/](reviews/review-gpt-sol.md): the release review of the Lean proof.
- `checks/check.py`: a pure-Python check that solves the full linear systems over F_3, without the grading used in the proof. (Its header calls the proof file PROOF.md; that is proof.md here.) Example: `python check.py A2 A2/Z G2 G2/I`. `/Z` means modulo the centre, `/I` modulo the short-root ideal of G2, and `ad` the adjoint form.
- `checks/check-output.txt`: the recorded output. Both spaces have dimension 1 for sl3, psl3, pgl3, B2, C2, G2, G2 modulo its short-root ideal, A3, B3, C3, A4, D4 and A5. For sl(2) (line A1) the dimensions are 5 and 1, so the exception shows up as expected. No other cases are recorded; in particular F4 and E6, E7, E8 were not computed. These are small cases only, and the proof does not rely on them.

## Background and credit

- The conjecture, the definition, Lemma 3.1 (commutative 2-cocycles are stable under derivations) and the observation that in characteristic 3 every symmetric invariant form is a commutative 2-cocycle come from the paper and from Dzhumadil'daev's earlier work cited there. The authors also reported computer checks for A2, B2 and G2.
- In characteristic other than 2 and 3, Dzhumadil'daev and Bakirova showed that classical simple Lie algebras other than sl(2) have no nonzero commutative 2-cocycles (Russian Math. Surveys 63:4 (2008) 776-777; J. Math. Sci. 161 (2009) 31-36).
- **Earlier partial result.** The file `PaperLib/Algebra/Lie/DeltaDerivation/SpecialLinear.lean` in google-deepmind/formal-papers proves in Lean that every 1/2-derivation of sl_n is scalar, for n >= 3 over any field with 2 ≠ 0. In characteristic 3, where -1 = 1/2, the case sl_n with n >= 3 not divisible by 3 follows in a few lines. That deduction is ours; the file does not mention the conjecture.
- **Published matrix result.** Ansari and Almotairi, [AIMS Mathematics 11 (2026) 41777-41807](https://doi.org/10.3934/math.20261604), Corollary 7.7, classifies Lie antiderivations of full matrix algebras of size n >= 3 in characteristic 3. When 3 does not divide n this also gives both clauses for sl_n, the same special-linear cases that follow from the `formal-papers` file above.
- **The invariant form.** The normalised integral Killing form and its nonzero reduction are in S. Garibaldi, [Vanishing of trace forms in low characteristics](https://msp.org/ant/2009/3-5/ant-v3-n5-p03-s.pdf), Definition 3.1 and section 4.3, who credits Gross and Nebe and standard Chevalley-basis references. His Lemma 5.2 gives the integrality on the intermediate lattice SL_9/μ_3 used in the last section of proof.md.
- **Related formal and published work (found in the GitHub search, 28 Dec 2026).** The file `PaperLib/Algebra/Lie/Cohomology/CommutativeTwoCocycle.lean` in google-deepmind/formal-papers cites this paper. It defines commutative 2-cocycles and proves in Lean the explicit nonzero cocycle on sl(2) over any nontrivial commutative ring (characteristic 3 included), and that over an algebraically closed field of characteristic 0 every commutative 2-cocycle on a finite-dimensional simple Lie algebra other than sl(2) vanishes. Its general vanishing theorem is in characteristic zero. Huihui An, Ju Tan and Zaili Yan, *Structure of non-solvable cyclic metric Lie algebras* (arXiv:2509.14695), use the same forms (as "cyclic metrics", citing the paper). Their general setting assumes a field of characteristic other than 2 and 3, a Levi decomposition and complete reducibility, and their main classification is over the real or complex numbers. They do not treat characteristic 3.
- Standard facts on root systems and Chevalley bases: Humphreys, *Introduction to Lie Algebras and Representation Theory*.

**A remark on Conjecture 3.2.** The copy of the paper on the second author's website carries a note, added on 9 May 2020, which says that symmetric invariant forms vanish on the algebras psl_pn, pgl_pn and sl_pn, and that Conjecture 3.2 should exclude them. As we read it, this does not hold for p = 3. On sl_3 the form tr(xy) is symmetric, invariant and nonzero (take x = E12, y = E21). Its radical is the scalar matrices, so it also gives a nonzero form on psl_3. This agrees with the paper's own computer check for A2. We may have misread it, and it does not affect Conjecture 3.3 or Theorem 1.
