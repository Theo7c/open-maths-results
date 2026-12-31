# Related work

**Status.** Bounded searches of free public sources, last refreshed on 28 December 2026. No earlier proof or disproof of the conjecture for the positive range of α was found. The negative range already follows from Kielty's thin-domain estimate (arXiv:2105.02323, equations (15)-(16)) with monotonicity in the parameter. That is a search result, not evidence of novelty.

## Source of the conjecture

- P. Freitas, R. S. Laugesen, *From Steklov to Neumann and beyond, via Robin: the Szegő way*, [arXiv:1811.05573v2](https://arxiv.org/abs/1811.05573v2). The conjecture was added in v2 (3 March 2019). It is absent from the printed version, Canad. J. Math. 72 (2020), 1024-1043, [doi:10.4153/S0008414X19000154](https://doi.org/10.4153/S0008414X19000154).
- R. S. Laugesen, *The Robin Laplacian - spectral conjectures, rectangular theorems*, [arXiv:1905.07658](https://arxiv.org/abs/1905.07658), Conjecture D; J. Math. Phys. 60 (2019), 121507, [doi:10.1063/1.5116253](https://doi.org/10.1063/1.5116253) (printed text not read). It proves the rectangle case: the square is the best rectangle.

## Used, or close in method

| Item | Relation |
|---|---|
| Faber-Krahn inequality | the case α = ∞ |
| Payne-Weinberger inequality | used in the proof of Theorem 3 |
| Makai; Pólya (cited through [arXiv:2603.26582](https://arxiv.org/abs/2603.26582)) | Dirichlet analogue: λ₁A²/L² ≥ π²/16, approached by thin triangles. The use of thin triangles here is classical in this sense |
| Savo, [arXiv:1904.07525](https://arxiv.org/abs/1904.07525) | an inradius lower bound for λ₁ in the smooth case; not used here |
| Krejčiřík, Lotoreichik, Vu, [arXiv:2204.03235](https://arxiv.org/abs/2204.03235) | attractive Robin problem on triangles. Its corner trial function also gives λ₁ → −∞ along thin triangles, so the case α < 0 is close to known facts |
| Preprint [arXiv:2612.22316](https://arxiv.org/abs/2612.22316) | states a proof of Conjecture G of the survey (ratio λ₂/λ₁, fixed area, parameter not scaled by perimeter) for convex planar domains and large βR. Different quantity. Its abstract and lemma statements were read, not its proofs |
| Liu, [doi:10.5281/zenodo.23554886](https://doi.org/10.5281/zenodo.23554886) | thin domains and a one-dimensional limit, for a different conjecture (concavity of λ₂). **Nearest in method to this note** |
| Ferudun, [doi:10.5281/zenodo.23404478](https://doi.org/10.5281/zenodo.23404478) | triangles of fixed area, parameter not scaled by perimeter; has a slicing idea similar to Lemma B of this note |

## Checked and different

| Item | Why it is different |
|---|---|
| Ma, [doi:10.5281/zenodo.23191831](https://doi.org/10.5281/zenodo.23191831) (6 October 2026), read in full | claims that the equilateral triangle *maximises* λ₁ among triangles of given area for *negative* parameter, *not* scaled by perimeter. It does not compare with the disc and does not treat positive parameters. No overlap with this note |
| Bucur, Dai, Ferone, Freitas, Laugesen, Lotoreichik, Nitsch, Trombetti, Zhao, [arXiv:2612.34539](https://arxiv.org/abs/2612.34539) | the ball maximises λ₁ at fixed perimeter for negative parameter |
| [arXiv:2612.32111](https://arxiv.org/abs/2612.32111) | sharp *upper* bounds with the same α/L scaling |
| [arXiv:2612.28981](https://arxiv.org/abs/2612.28981) | second eigenvalue |
| [arXiv:2609.23544](https://arxiv.org/abs/2609.23544) | eigenvalue ratios |
| [arXiv:2611.38664](https://arxiv.org/abs/2611.38664) | regular polygons, parameter not scaled by perimeter |
| [arXiv:1611.06704](https://arxiv.org/abs/1611.06704), [arXiv:2610.28032](https://arxiv.org/abs/2610.28032) | quantitative Robin Faber-Krahn inequalities; no gain from the perimeter |
| [arXiv:2206.11609](https://arxiv.org/abs/2206.11609) | convex sets with prescribed perimeter |
| [arXiv:2508.03502](https://arxiv.org/abs/2508.03502) (abstract and keyword search) | polygons with a bounded number of sides, at fixed area or fixed perimeter |

## The Kielty thesis

D. Kielty, *Spectral theory: minimizing Robin gaps, and singular limits for sign-changing weights*, PhD dissertation, University of Illinois, 2022, [hdl:2142/115344](https://hdl.handle.net/2142/115344), director of research R. Laugesen. The full text (109 pages) was searched and the relevant pages read on 28 December 2026. Page numbers are the printed ones.

- **No overlap with α > 0.** Chapters 2 and 3 concern the spectral *gap* λ₂ − λ₁ (one-dimensional Schrödinger operators, and convex domains of given diameter). The text never uses the word "perimeter", does not state the disc conjecture, and its bibliography does not list the Freitas–Laugesen paper in which the conjecture appears (the only Freitas item is on Dirichlet eigenvalues of triangles and rhombi). Smits's monotonicity conjecture (Conjecture 2.18, p. 32) and the Robin gap conjecture (Conjecture 3.1, p. 33) are about the gap. Chapter 4 is about sign-changing weights.
- **Bears on α < 0.** For the double cones D_θ = {|x| < 1, |y| < tan(θ/2)(1 − |x|)}, Theorem 3.2 (p. 34) treats the gap at fixed negative parameter, and its proof gives λ₁(D_θ) = −α²/sin²(θ/2) + exponentially small (p. 35; estimate (3.15), with (3.16) for the cone). In the plane D_θ has area 2 tan(θ/2) and perimeter 4/cos(θ/2). Fix β₀ with α/4 < β₀ < 0. For small θ we have α/L(D_θ) < β₀, so monotonicity of λ₁ in the parameter gives F(D_θ; α) ≤ A(D_θ)·λ₁(D_θ; β₀) → −∞. The same estimate is in [arXiv:2105.02323](https://arxiv.org/abs/2105.02323) (equations (15) and (16)). The thesis does not draw this conclusion (the inference is ours), but it means the case α < 0 should **not** be claimed as new.

## What was searched

- Lists of works citing the two source papers (OpenAlex, Semantic Scholar), by title; zbMATH Open; arXiv listings for Robin with eigenvalue, perimeter or convex, and recent papers of Laugesen, by title; Crossref (no correction notices on either paper); Zenodo; GitHub issues; web searches; Oberwolfach Report 36/2023; three AIM problem lists.
- Most items were screened by title or keyword only.

**Not searched:** MathSciNet, Google Scholar, talks, private communication. The authors may know more than is in print.
