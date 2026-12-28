# The disc does not minimise the perimeter-scaled first Robin eigenvalue for small parameters

*Work in progress, 28 December 2026. AI-written and reviewed by AI. **No human has checked it.** Section 1.1 and Theorems 1 and 2 are [checked in Lean](lean-theorems-1-2/README.md) with C¹ trial functions; Theorem 3 and Corollary 4 are not. Novelty is not established and no priority is claimed. See the [provenance](PROVENANCE.md).*

Labels: **PROVED** (full argument below), **CITED**, **COMPUTED** (floating point, not certified).

## 1. Results

For a bounded convex planar domain Ω with area A and perimeter L, let λ₁(Ω;β) be the infimum over
nonzero u in H¹(Ω) of (∫_Ω|∇u|² + β∫_∂Ω u²)/∫_Ω u², and put

    F(Ω;α) = A · λ₁(Ω; α/L),    D(α) = F(disc;α),    m(α) = inf of F(Ω;α) over convex Ω.

F is scale invariant. The conjecture says m(α) = D(α) for every real α.

Let j' = j'₁,₁ = 1.8411838 (first positive zero of J₁') and **α\* = 2π j'² = 21.29973**.

- **Theorem 1 (PROVED).** Let α < 0. Then m(α) = −∞. Explicitly, the triangle with vertices (0,0), (1,±h),
  h = |α|/(12+4|α|), has F < D(α).
- **Theorem 2 (PROVED).** Let α > 0. Then m(α) ≤ α/2, by thin triangles; and α/2 < D(α) exactly when α < α\*.
  So the disc is not a minimiser for any 0 < α < α\*.
- **Theorem 3 (PROVED).** For 0 < α ≤ 1/25, F(Ω;α) > α/2 for every convex Ω.
  Hence **m(α) = α/2 exactly**, and no convex domain attains it.
- **Corollary 4 (PROVED).** There is α₁ with 1/25 ≤ α₁ ≤ α\* such that m(α) = α/2 on (0,α₁] and
  m(α) < α/2 for α > α₁.

So the conjecture is false for all α in (−∞,0) ∪ (0,α\*). It is trivial at α = 0 and true at α = ∞
(Faber-Krahn). **Not settled here:** α ≥ α\*, and the value of α₁. For small α > 0 the conjectured
constant is too large by a factor tending to 2, since D(α)/α → 1.

### 1.1 A short self-contained counterexample

This argument uses no Bessel functions and, at α = 1, no limit. It refutes the statement at α = 1, and in fact for every 0 < α < 4π/3 ≈ 4.19.

*Triangle.* Let T = {0 < x < 1, |y| < hx}, s = √(1+h²), and take u(x,y) = x. Then A = h, L = 2s+2h, and

    ∫_T|∇u|² = h,    ∫_T u² = h/2,    ∫_∂T u² = 2s/3 + 2h.

With β = α/L this gives

    F(T;α) ≤ 2h + α(2s/3+2h)/(s+h) ≤ 2h + α(2/3 + 4h/3),

since (2s/3+2h)/(s+h) = 2/3 + (4h/3)/(s+h) and s+h ≥ 1. For α = 1 and h = 1/100 the bound is **0.70**.

*Disc.* On the unit disc β = b := α/(2π). Let X be the position vector. For u in H¹, ∫_∂ u² = ∫ div(u²X) = 2∫u² + 2∫u X·∇u. So

    0 ≤ ∫|∇u + buX|² = ∫|∇u|² + b∫_∂ u² − 2b∫u² + b²∫|X|²u² ≤ ∫|∇u|² + b∫_∂ u² − (2b − b²)∫u².

Hence λ₁ ≥ 2b − b² and

    D(α) ≥ π(2b − b²) = α − α²/(4π).

For α = 1 this is 1 − 1/(4π) > **0.92**. So F(T;1) < D(1), and the disc is not a minimiser at α = 1. For general α > 0 let h → 0: the triangle bound tends to 2α/3, which is below α − α²/(4π) exactly when α < 4π/3. ∎

## 2. The statement being tested

The statement appears in two arXiv texts:

- P. Freitas and R. S. Laugesen, *From Steklov to Neumann and beyond, via Robin: the Szegő way*, [arXiv:1811.05573v2](https://arxiv.org/abs/1811.05573v2), Section 1:
  "The disk minimises λ₁(Ω; α/L(Ω)) among all convex bounded planar domains of given area, when α ∈ ℝ."
- R. S. Laugesen, *The Robin Laplacian - spectral conjectures, rectangular theorems*, [arXiv:1905.07658](https://arxiv.org/abs/1905.07658), Conjecture D:
  "For each α ∈ ℝ, the scale invariant ratio λ₁(Ω;α/L(Ω))A(Ω) is minimal when the convex bounded planar domain Ω is a disk."

It is **not** in arXiv v1 of the first paper, nor in its printed version (Canad. J. Math. 72 (2020), 1024-1043). There, "Conjecture 1" is a different statement, about λ₂.
The printed version of the survey (J. Math. Phys. 60 (2019), 121507) was not read.

Convexity is part of the statement: both arXiv texts report nonconvex counterexamples due to Bucur. Triangles are convex, bounded and Lipschitz, so they are in the stated class,
which is not restricted to smooth domains. In any case, smoothing the corners changes F by an arbitrarily small amount for fixed α (standard continuity, not needed here).
The survey also says that the conjecture holds "on smooth domains as α → −∞". That is for a *fixed* smooth domain, so it does not conflict with Theorem 1, where Ω depends on α.

## 3. Related work

See [RELATED-WORK.md](RELATED-WORK.md). Two points of credit belong here. Thin triangles are the classical extremals for the Dirichlet analogue λ₁A²/L² ≥ π²/16 (Makai, Pólya).
For α < 0, strongly negative eigenvalues at a sharp corner are well known; the corner trial function in Krejčiřík, Lotoreichik and Vu ([arXiv:2204.03235](https://arxiv.org/abs/2204.03235)) would also serve for Theorem 1.

## 4. Proof of Theorems 1 and 2

**Triangle.** T_h = {0 < x < 1, |y| < hx}, s = √(1+h²). Then A = h, L = 2s+2h, and with β = α/L we have
βs = αs/(2(s+h)).

### 4.1 The disc

On the unit disc A = π, L = 2π and β = b := α/(2π). For α > 0, D(α) = πμ², where μ ∈ (0, j₀,₁) solves
μJ₁(μ) = bJ₀(μ). Hence

    D(α)/α = μ²/(2b) = ½ · μJ₀(μ)/J₁(μ).                                            (1)

From the product formula for J₁, μJ₀(μ)/J₁(μ) = 1 + μJ₁'(μ)/J₁(μ) = 2 − Σ_k 2μ²/(j₁,k² − μ²), which is strictly
decreasing on (0, j₀,₁) from 2 to 0. So μ²/b decreases while μ² increases, which makes b a strictly increasing function
of μ, running from 0 to ∞. Thus D(α)/α decreases strictly from 1 to 0, and D(α) = α/2 exactly when μJ₀(μ) = J₁(μ).
As J₁' = J₀ − J₁/μ, this says J₁'(μ) = 0, so μ = j' (and j' = 1.84 < j₀,₁ = 2.40). Then b = μ² by (1), so α\* = 2πj'².
Therefore

    D(α) > α/2 for 0 < α < α*,   D(α) < α/2 for α > α*.                               (2)

For α = −a < 0, with X the position vector, ∫_∂ u² = ∫ div(Xu²) = 2∫u² + 2∫u X·∇u ≤ 2‖u‖² + 2‖u‖‖∇u‖. With b = a/(2π) and
t = ‖∇u‖/‖u‖ the quotient is at least t² − 2bt − 2b ≥ −b² − 2b. So

    D(−a) ≥ −a − a²/(4π).                                                            (3)

### 4.2 Theorem 1 (α = −a < 0)

For 0 < δ ≤ 1 let u = (1 − x/δ)₊. Exact integrals: ∫|∇u|² = h, ∫_∂ u² = 2sδ/3 (u vanishes on the side x = 1),
∫u² = hδ²/6. Hence F(T_h;α) ≤ 6h/δ² − 2as/((s+h)δ). Take δ = 6h(s+h)/(as), allowed when δ ≤ 1:

    F(T_h;−a) ≤ −(a²/(6h)) (s/(s+h))² ≤ −a²/(6h(1+h)²),                                (4)

the last step because s ≥ 1. The same fact shows that h(1+h) ≤ a/6 is enough for δ ≤ 1. As h → 0 the right side tends to −∞, so m(α) = −∞.

*One explicit triangle.* Let h = a/(12+4a), so h < a/12 and h < 1/4. Then h(1+h) < 5a/48 < a/6. Also
6h(1+h)² < 9.375 a/(12+4a). By (3), (4) beats the disc if 6h(1+h)² < 4πa/(4π+a), and this follows from
9.375(4π+a) < 4π(12+4a), true because 9.375 < 12 and 9.375 < 16π. ∎

### 4.3 Theorem 2 (α > 0)

For 0 < δ ≤ 1 let u = (1 − (1−x)/δ)₊. Exact integrals:

    ∫|∇u|² = h(2−δ)/δ,   ∫_∂ u² = 2sδ/3 + 2h,   ∫u² = (2hδ/3)(1 − δ/4).

Since βs < α/2 and β < α/2,

    F(T_h;α) ≤ [ 3h(2−δ)/(2δ²) + α/2 + 3αh/(2δ) ] / (1 − δ/4).                         (5)

With δ = h^(1/3), h ≤ 1, the right side is at most [3h^(1/3) + α/2 + (3α/2)h^(2/3)]/(1 − h^(1/3)/4), which tends to α/2.
(Lemma B below, applied to the vertical slices of T_h, gives the matching lower bound, so F(T_h;α) → α/2. This is not needed.)
So m(α) ≤ α/2. By (2), if 0 < α < α\* then F(T_h;α) < D(α) for all small enough h. ∎

## 5. Proof of Theorem 3

Fix convex Ω and 0 < α ≤ 1/25. Closures and traces are the usual ones; all integrals over Ω are area integrals.

### 5.1 Geometry

Let ℓ be the diameter, attained by a segment, placed as [0,ℓ]×{0}. Then Ω lies in 0 ≤ x ≤ ℓ, as any point outside this strip
is further than ℓ from one endpoint. Let H(x) be the length of the vertical slice, w = max H, and set

    p = H/w,   a = A/(wℓ),   ω = w/ℓ,   P = L/(2ℓ).

- **(G1)** H is concave, so p ≥ min(x/ℓ, 1 − x/ℓ), and ½ ≤ a ≤ 1.
- **(G2)** ω ≤ 1, since a slice is no longer than the diameter.
- **(G3)** 1 ≤ P ≤ min(π/2, 1+2ω). Here L ≥ 2ℓ is clear and L ≤ πℓ is Cauchy's formula. For the last part, let f and g be the largest
  heights of Ω above and below the axis. Ω lies in an ℓ×(f+g) box, so L ≤ 2ℓ+2(f+g) by monotonicity of perimeter for convex sets.
  The slice through the highest point also meets the axis, so w ≥ f; likewise w ≥ g. So L ≤ 2ℓ+4w.

### 5.2 Two lemmas

**Lemma A (Payne-Weinberger, CITED).** If ∫η = 0 on the convex set Ω then ∫η² ≤ (ℓ²/π²)∫|∇η|².

**Lemma B.** On a slice of length H,
½∫u_y² dy + β(u(top)² + u(bottom)²) ≥ (2βq/H)∫u² dy, where q = 1/(1+βw/2).

*Proof.* Cut the slice in two halves of length R = H/2. On one half, with y the distance from its boundary end, |u(y)| ≤ |u(0)| + (yE)^(1/2), where E = ∫u_y².
So for ε > 0, ∫u² ≤ (1+ε)R u(0)² + (1+1/ε)(R²/2)E. With ε = βR this is ((1+βR)R/β)·(βu(0)² + ½E). Add the halves and use R ≤ w/2. ∎

As β = α/(2ℓP) and P ≥ 1, βw/2 ≤ αω/4, so q ≥ 1/(1+αω/4) ≥ 1 − ω/100 ≥ 0.99.

### 5.3 The main inequality

Let u ∈ H¹(Ω) and E = ∫|∇u|². Boundary arc length is at least dx on the upper and on the lower boundary, so Lemma B,
applied with half of u_y², gives E + β∫_∂ u² ≥ E/2 + ∫(2βq/H)u². This is first proved for u ∈ C^∞ up to the boundary, where u is bounded
and u²/H is integrable. It passes to H¹(Ω) by density (Ω is Lipschitz): E and the trace term converge, and Fatou's lemma along an
a.e. convergent subsequence handles the term with 1/H. Since α/2 = βL/2 and L/2 = ℓP,

    A(E + β∫_∂u²) − (α/2)∫u²  ≥  ℓ { (wa/2)E + β ∫ (2aq/p − P) u² }.                     (6)

It suffices that the bracket is positive when E > 0. Let δ = P − 2aq. If δ ≤ 0 then 2aq/p − P ≥ 0 and we are done. Let δ > 0.

Put κ = min(1/p − 1, 8). As area integrals with H = wp, using (G1),

    ∫κ = w∫₀^ℓ min(1−p, 8p)dx ≥ w[ℓ(1−a) − ∫₀^ℓ(1−9p)₊dx] ≥ wℓ(1 − a − 1/9) = wℓ(8/9 − a).

Here ∫₀^ℓ(1−9p)₊ ≤ 2∫₀^{ℓ/9}(1−9x/ℓ)dx = ℓ/9.

*8/9 − a is positive.* From δ > 0 and (G3), 2a < P/q ≤ (π/2)/0.99 < 1.587, so a < 0.794.

Define θ = δ/(1.6 q(8/9 − a)) > 0. Then θ ≤ 1, because this says P ≤ 2q(0.2a + 32/45), and for a ≥ ½ the right side is at least
0.99·2·0.8111 = 1.606 > π/2. So 2aq/p − P ≥ −δ + 2aqθκ.

Write u = c + η with c constant and ∫η = 0. Then ∫u² = c²awℓ + ∫η², and (c+η)² ≥ (4/5)c² − 4η², so
∫κu² ≥ (4/5)c²wℓ(8/9−a) − 32∫η². Hence

    ∫(2aq/p − P)u² ≥ c²awℓ[ −δ + 1.6 qθ(8/9−a) ] − [δ + 64aqθ]∫η² = −δC∫η²,  C = 1 + 40a/(8/9−a).

The c² bracket vanishes by the choice of θ. By Lemma A and β = α/(2ℓP), the bracket in (6) is positive when E > 0 if

    α δ C < π² P a ω.                                                                 (7)

*Proof of (7).* Let ρ = P − 1, t = 2a − 1 ≥ 0. As 1 − q ≤ ω/100 and a ≤ 1, δ ≤ X − t with X = ρ + ω/50, where ρ ≤ 2ω and
ρ ≤ π/2 − 1; so X ≤ 2.02ω and X < 0.592. Also 8/9 − a = 7/18 − t/2. As X ≤ 7/9, (X−t)/(7/18−t/2) ≤ (18/7)X. Thus

    δC/a = δ/a + 40δ/(8/9−a) ≤ 2X + (720/7)X < 104.9·2.02ω < 212ω,

and α·212ω ≤ 8.5ω < π²ω ≤ π²Pω. This is (7).

**Conclusion.** A minimiser u ≠ 0 exists in H¹(Ω) (compactness). If E = 0, then u is constant and F(Ω;α) = AβL/A = α > α/2 directly.
If E > 0, then (6), (7) give F(Ω;α) > α/2. No boundary regularity beyond Lipschitz is used. With Theorem 2, m(α) = α/2 and it is not attained. ∎

### 5.4 Corollary 4

For fixed Ω, F is an infimum of functions affine in α, hence concave; so m is concave on [0,∞), with m(0) = 0. Hence m(α)/α is
nonincreasing. It equals ½ on (0,1/25] and is at most D(α)/α < ½ for α > α\*. By continuity of the concave function m on (0,∞),
the set where it equals ½ is an interval (0,α₁] with 1/25 ≤ α₁ ≤ α\*. ∎

## 6. Attempts to break it

- **Constant trial function.** It gives F ≤ α, consistent with Theorem 3. The proof loses a factor 2 on constants on purpose; this is why the c² bracket can be made exactly zero.
- **Rectangles.** ℓ is the diagonal, so for side ratio ε ≤ 1, a = 1/(1+ε²), which is below 1. Thin rectangles (ε ≤ 0.65 is enough) have δ < 0, the easy case, consistent with F → α as ε → 0. The square has a = ½ and δ ≈ 0.42 > 0, so it needs the full argument.
- **What (6) drops.** With the diameter on the axis, H(0) = H(ℓ) = 0, so there are no vertical ends (for T_h with h < 1/√3 the diameter is a slanted side, not the x-axis). What is dropped is the excess of arc length over dx on the two graphs, which is the safe direction. In (5), with the axis along the height, the vertical side is kept (term 2h).
- **Slanted or irregular thin shapes.** (G3) was the weak point: w could be smaller than the height of the bounding box. The factor 2 (f+g ≤ 2w) covers this.
- **Uniformity.** The error terms and the available energy both scale like ω = w/ℓ. A cruder version using all of the potential term fails for thin domains; the small factor θ repairs this.
- **Is the disc at least a local minimiser?** Formal second variation (r = 1+εcos nθ, area fixed; hand calculation, not a proof), with b = α/2π > 0,
  G = μJₙ'(μ)/Jₙ(μ), S = μ²+b²−b: the sign of the ε² term is that of S·[b(1+G) − μ²]/(G+b). It is zero for n = 1 (translation) and was positive for n = 2..11 on a grid.
  So perturbations in a *fixed smooth direction* do not beat the disc, and this route gives nothing for α ≥ α\*.
  It is a check in fixed directions only and does not show that the disc is a local minimiser among convex sets.

**COMPUTED** by [`checks/disproof_check.py`](checks/disproof_check.py) (standard library, 4 seconds, all assertions passed):

- α\* = 21.2997325, D(α\*) − α\*/2 = 0 to rounding; monotonicity in (1) on a 400-point grid.
- All trial integrals above, in exact fractions, for three values of δ.
- The rule h = a/(12+4a) on 4000 random a between 10⁻⁴ and 10⁵.
- (G1)-(G3), θ ≤ 1 and (7) on 40,000 random convex polygons, with aspect ratios down to about 10⁻⁵: largest θ 0.804, largest ratio of the two sides of (7) 0.217.
  On a grid of admissible (ω, a) the ratio reaches 0.854, so the constant 1/25 has little slack in this proof.
- Lemma B against the exact one-dimensional eigenvalue, 20,000 random cases.

| α | h | explicit bound (4) or (5) | Ritz upper bound | disc |
|---|---|---|---|---|
| −5 | 0.156 | −20.011 | −30.017 | −6.131 |
| −1 | 0.0625 | −2.363 | −3.544 | −1.041 |
| 1 | 0.01 | 1.206 (too weak at δ = h^(1/3)) | **0.662** | 0.961 |
| 5 | 0.001 | 2.931 | 2.722 | 4.129 |
| 10 | 0.001 | 5.569 | 5.375 | 6.942 |
| 19 | 0.00001 | 9.629 | not run | 10.090 |
| 21 | 10⁻⁸ | 10.512 | not run | 10.581 |

For α = 1, (5) with h = 1/100 and δ = 1/2 already gives less than 0.71. The Ritz column uses polynomials in x at 60 digits. No independent two-dimensional
finite-element check was run; the proofs do not depend on the table.

## 7. Not proved, not checked

- α ≥ α\* is not settled in this note. Theorem 2's triangles only give α/2 there, which is no better than the disc.
- The size of α₁. The value 1/25 comes from crude constants; nothing suggests that it is natural.
- Higher dimensions: not attempted.
- A reader should attack first: (G3), the bound for ∫κ, and the step from (6) to (7).

References are listed in [RELATED-WORK.md](RELATED-WORK.md).
