# The Boolean dimension of the Boolean lattice is linear in n

*Work in progress, 28 December 2026. AI-written and AI-reviewed (by a model of the author's own family, then a cross-family final review by GPT 6.2 Sol). Not peer reviewed. The linear growth and the lower-bound formula are [Lean-verified](lean/README.md); no human has checked that the Lean statements match the question. Novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

**This is a short step from Chattopadhyay, Lovett and Vinyals, ["Equality alone does not simulate randomness"](https://doi.org/10.4230/LIPIcs.CCC.2019.14) (CCC 2019; "CLV").** Their rectangle-area method for Greater-Than (GT) oracles does the real work, and the linear lower bound is theirs in substance. What this note presents is the reduction from Boolean dimension to GT queries, a self-contained write-up, and an explicit constant.

## The published question

M. Briański, J. Hodor, H. La, P. Micek and K. Michno, "Boolean dimension of a Boolean lattice", [arXiv:2307.16671v2](https://arxiv.org/abs/2307.16671v2), Question 1 (label `q:bdim_lat`), with bdim(B_n) written for the paper's macro:

> What is the order of magnitude of bdim(B_n)?

The paper proves n/log(n+1) ≤ bdim(B_n) ≤ ⌈5n/6⌉ (Corollary 8, Theorem 5; log is base 2) and says in its introduction: "Actually, we tend to believe that the right order of magnitude is o(n)." Here B_n is the set of subsets of {1, …, n} ordered by inclusion. bdim is the least d for which some d linear orders and one fixed function φ: {0,1}^d → {0,1} decide every comparison.

## What is claimed

For every n ≥ 1 and every α in (1/2, log₂3 − 1), bdim(B_n) ≥ n(log₂3 − 1 − α)/log₂κ_α, where κ_α = 2/(4^α − 2). With α = 0.52 this is about 0.0126 n. With the paper's upper bound, bdim(B_n) = Θ(n). This answers the question as to order of magnitude, and the answer is not the o(n) the authors expected.

## What is not claimed

- No new method, and no new idea in communication complexity: see the credit to CLV above.
- No sharp constant. The gap between about 0.0126 and 5/6 remains, and the constant was not optimised beyond the choice of α.
- Nothing about the paper's Questions 2 and 3.
- No claim that this is new. It may be folklore among experts in communication complexity.

## Files

- [proof.md](proof.md): full proof
- [lean/](lean/README.md): Lean proof of the lower bound and of Θ(n), with what it does not cover
- [CHANGES-SINCE-REVIEW.md](CHANGES-SINCE-REVIEW.md): every difference from the frozen reviewed text
- `checks/`: check of the lemmas on the published B_6 orders. Take `orders.in` from the arXiv source of 2307.16671v2 and run `python area_check.py orders.in`. Result: all assertions pass (Lemma 7.2 splits, Lemma 7.3 bound, 2283 monochromatic final rectangles, 3^6 entries covered by 1-rectangles, sizes at most 2^6); best constant 0.01262 at α = 0.5184. Run 28 December 2026, 19:04 UTC, under 1 s, on a second machine, unchanged script, input identical to `orders.in`. At n = 6 the bound itself is vacuous, so this tests the logic, not the strength.
- The B_6 orders are the authors' data and are not included; they are not ours to relicense.

## Background and credit

- CLV: Lemmas 3.4 to 3.7 (area method, including GT oracles) and Lemma 4.9 (disjointness). Lemma 3.5 holds for GT oracles (stated after Lemma 3.7), and the proof of Lemma 4.9 then gives P^GT(DISJ_n) = Ω(n) at once.
- H. D. Gröger and G. Turán, "On linear decision trees computing Boolean functions" (ICALP 1991): an earlier form of the rectangle split behind Lemma 7.2, and linear lower bounds for decision trees of such comparisons, for the inner product function. First reported to us by T. Werby. The final reviewer read a 1990 report version ([author's copy](https://homepages.math.uic.edu/~gyt/papers/GrogerTuranICALP.pdf)) and found no disjointness or Boolean-dimension result in it; we have not read it ourselves (see [prior art](PRIOR-ART.md)).
- Briański, Hodor, La, Micek and Michno: the question, the upper bound and the B_6 orders.
- Related work, not read in full: the Stabbing Planes paper, [arXiv:1710.03219](https://arxiv.org/abs/1710.03219), Theorem 20; and the literature on real communication complexity (Krajíček 1998; Hrubeš-Pudlák), where comparisons of real numbers are the basic step. Not checked: whether the bound also follows directly from those results. Nešetřil-Pudlák 1989 and Gambosi-Nešetřil-Talamo were not read.
- The first reviewer found a rounding slip in CLV's printed proof of their Lemma 3.6 (at a = 5, b = 3). We do not rely on that proof and use our own Lemma 7.2.
