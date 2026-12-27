# The statement

`TwoCap.Join.excluded` in `src/TwoCapJoin.lean`. `Verify.two_cap_exclusion` in `src/Verify.lean` is the same theorem with every definition written out in Mathlib terms.

Let K be a set in real Euclidean 3-space, let λ, D, v be real numbers and u0, u1 vectors. Write h(u) = sup {y·u : y ∈ K} for the support function. **The following cannot all hold:**

1. K is convex, compact, nonempty, and K = −K.
2. *Inertia position:* every trace-free quadratic form integrates to 0 over K.
3. *Equal caps:* the volume of {y ∈ K : y·u ≥ λh(u)} is v for **every** unit vector u.
4. u0 and u1 are unit vectors, 1 ≤ h(u) ≤ D for all unit u, h(u0) = 1 and h(u1) = D.
5. D ≤ 1.826 and (λ, D) is in one of these ranges, ends included:

| λ | D from | blocks |
|---|---|---|
| [.390, .412] | 1.15 | 6 |
| [.412, .440] | 1.2 | 7 |
| [.722, .742] | 1.2 | 5 |
| [.742, .752] | 1.15 | 4 |
| [.752, .760] | 1.125 | 4 |

At .412, .742 and .752 the smaller bound applies.

## Assumed, not proved

- **Hypothesis 3 is an assumption.** It is the only link to floating bodies. If K = −K, 0 < t < |K|/2 and the floating body K_t equals λK, then by M. Meyer and S. Reisner, *A geometric property of the boundary of symmetric convex bodies and convexity of flotation surfaces*, Geom. Dedicata 37 (1991), 327–337, Theorem 3, every support plane of K_t cuts off volume t, so hypothesis 3 holds with v = t. Lean contains neither the definition of a floating body nor this theorem. The original article was not reopened for this package; its use here rests on Stancu's citation of it ([arXiv 2612.31613](https://arxiv.org/abs/2612.31613)) and an earlier project audit.
- **Hypotheses 2 and 4 are normalisations.** That a general body can be brought to this form by a linear map and scaling is not in Lean.

## What it does not say

- Nothing for λ in (.440, .722), for λ outside [.390, .760], for D below the listed bounds (so nothing about bodies near the ball), or for D > 1.826.
- No cut volume or range of t/|K|. The number v is arbitrary.
- Nothing without central symmetry, and nothing in other dimensions.
- It does not conclude that K is an ellipsoid. That would also need, outside Lean: the Meyer–Reisner step, the normalisation, the bound D² ≤ 10/3, the zonal test for small D, and, for the full published range, the middle interval of λ.

So it must not be described as "the 3D range is Lean-verified" or as "kernel-checked".
