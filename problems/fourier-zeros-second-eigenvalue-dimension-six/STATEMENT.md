# The statement being addressed (checked 28 December 2026)

Source: R. Benguria, M. Levitin, L. Parnovski, "Fourier transform, null variety, and Laplacian's eigenvalues", J. Funct. Anal. 257 (2009) 2088-2123, doi 10.1016/j.jfa.2009.06.022.
Read: arXiv 0801.1617v3 TeX (`paper_rev7.tex`) and the authors' accepted manuscript from CentAUR (title page "version 7, June 16, 2009"; PDF sha256 61274fc5...d3ba: its text was extracted by a crude script, so formulas there were seen only roughly). **GAP:** the publisher's typeset version was not read.

Definitions in the source:
- "Let Omega be a bounded open domain in R^d."
- Definition 2.1: Omega is *balanced* if it is invariant under x -> -x.
- kappa(Omega) = dist(N(Omega), 0) = min |xi| over **real** zeros xi in R^d of int_Omega cos(xi.x) dx; kappa = infinity if there are none.
- lambda_k = eigenvalues of the Dirichlet Laplacian, k = 1, 2, ...

> **Conjecture 2.3** (label `conj:kap_lam`). If Omega is convex and balanced, then kappa(Omega) <= sqrt(lambda_2(Omega)), with the equality iff Omega is a ball.

The number 2.3 is confirmed in the accepted manuscript's introduction ("Conjectures 2.2 and 2.3"). No smoothness and no restriction on d is stated. The introduction repeats it "for all convex balanced domains". The body in PROOF.md has corners; Remark 1 there gives smooth ones, so the point does not matter.

Not in conflict with the paper: its positive results are for d = 1, d = 2 and balanced domains close to a disk.

The paper also verifies the inequality for balls and cuboids in higher dimensions; the body used in PROOF.md is neither (noted by the outside review).
