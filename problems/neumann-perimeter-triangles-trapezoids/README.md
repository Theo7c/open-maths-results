# Second positive Neumann eigenvalue of triangles and trapezoids with given perimeter

*Work in progress, 29 December 2026. AI-written and AI-reviewed. Not peer reviewed or Lean-verified; novelty and priority are not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

B. Bogosel, A. Henrot and M. Michetti, *Optimization of Neumann eigenvalues under convexity and geometric constraints*, [arXiv:2402.04117](https://arxiv.org/abs/2402.04117), section 4:

> The maximizer of μ₂ under perimeter constraint seems to be a rectangle with one side equal to twice the other one. The best numerical value attained is 353.48, while the analytical value for a 2 × 1 rectangle (rescaled to have unit perimeter) is 36π² ≈ 355.30.

They count eigenvalues from μ₀ = 0. Here they are counted from μ₁ = 0, as in V. Lotoreichik and J. Rohleder, [arXiv:2502.11542](https://arxiv.org/abs/2502.11542), inequality (1.2), so the same eigenvalue is μ₃:

> μ₃(Ω) |∂Ω|² ≤ 36π² for every bounded convex domain Ω in the plane.

## What is claimed

**A partial result.** The inequality holds for every triangle and every trapezoid (convex quadrilateral with at least one pair of parallel sides), with equality exactly for the rectangle with side ratio 2:1. Parts of the proof are computer calculations in exact integer and rational arithmetic.

## What is not claimed

- Nothing about general convex domains, general quadrilaterals or any other class. **The conjecture stays open.**
- Rectangles and parallelograms were known before: see below.
- That the result is new.

## Files

- [proof.md](proof.md): the statement and proof
- [checks/](checks/README.md): the programs, their run logs and what each one certifies

## Background and credit

Bogosel, Henrot and Michetti made the conjecture and supported it numerically. The case of rectangles follows from M. van den Berg, D. Bucur and K. Gittins, [arXiv:1512.00224](https://arxiv.org/abs/1512.00224), Theorem 3.1. The case of parallelograms, with the equality case, is Theorem 4.3 of Lotoreichik and Rohleder. The diameter bound used for very elongated shapes is due to P. Kröger (1999); proof.md proves the case it needs.
