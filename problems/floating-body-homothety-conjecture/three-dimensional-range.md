# Centrally symmetric bodies in dimension 3 homothetic to a floating body: a middle range (partial result)

*Work in progress, 26 December 2026. **Partial, computer-assisted result.** AI-written and **paper-reviewed by AI, not Lean-verified.** No human check, and novelty is not established. See section 7 and the [provenance](PROVENANCE.md#three-dimensional-range-note).*

**Summary.** Let K = -K be a convex body in R³ whose floating body K_t, for one single volume t, is λK. This note shows that K is an ellipsoid if 0.516 ≤ λ ≤ 0.700, or if t is between 9.03% and 14.1% of the volume of K. Unlike our [cube-symmetry notes](cube-symmetry-wider-range.md), it assumes no symmetry beyond K = -K, but the range is shorter. The proof reduces the claim to finitely many inequalities, which a program checks in integers and fractions. The remaining values stay open.

**A [later note](three-dimensional-wider-range.md) widens both ranges.**

*Notice added 26 December 2026, after release: further [earlier public work](PROVENANCE.md#earlier-public-work-found-after-release) on this problem was found. The part we read does not state the result below.*

## 0. Result

K = -K is a convex body in Rⁿ, |K| its volume, 0 < t < |K|/2, and K_t is the floating body: the intersection of all closed half-spaces whose complements cut a cap of volume t from K. Suppose K_t is homothetic to K for this one t. Then K_t = λK with 0 < λ < 1.

- **Theorem A (computer-assisted).** If n = 3 and **0.516 ≤ λ ≤ 0.700**, then K is an ellipsoid. No smoothness and no closeness to an ellipsoid is assumed.
- **Theorem B (computer-assisted).** If n = 3 and **0.0903 ≤ t/|K| ≤ 0.141**, then K is an ellipsoid.
- **Theorem C.** For every n ≥ 2, K lies between two concentric homothetic ellipsoids with ratio at most 1/(√τ(1-2τ)), where τ = t/|K|. For n = 3 the ratio is also at most √(10/3) < 1.826 (this second bound is true of every K = -K).

**Relation to known results** (public sources only; several were read only in part). For every convex body, homothety for one t below a bound that depends on the body forces an ellipsoid ([Werner–Ye](https://arxiv.org/abs/0911.0642)). For centrally symmetric bodies of revolution any single t is enough ([Stancu](https://arxiv.org/abs/2612.31613v1)). A result near the ball was announced in a [seminar abstract](https://uwaterloo.ca/pure-mathematics/events/analysis-seminar-kyle-roy-convex-bodies-homothetic-their) (K. Roy, November 2026); we found no written version. A bounded search found no source that states Theorems A or B. This describes hypotheses only and is not a claim of novelty.

## 1. Setting

V(u,a) = |{y ∈ K : y·u ≥ a}|, h = h_K, B the unit ball. By Step 4 of our [regularity note](symmetric-classes-regularity.md), a result of Meyer and Reisner with a proof there from textbook facts,

    V(u, λh(u)) = t   for every unit vector u.                                    (1)

The hypothesis and conclusion are linearly invariant. So take K in **inertia position**: ∫_K (y·u)² dy = q for all unit u. Then ∫_K Q(y) dy = 0 for every quadratic form Q of trace 0. Scale so that min h = 1, attained at u0. Let D = max h, attained at u1, and let α be the angle between them; replace u1 by -u1 if necessary so that cos α ≥ 0. If D = 1, K is a ball.

**Lemma 1. PROVED.** *(i) B ⊂ K ⊂ DB. (ii) K ⊂ {|y·u0| ≤ 1}. (iii) Du1 ∈ K, so D cos α ≤ 1. (iv) For n = 3, D² ≤ 10/3.*

*Proof.* (i), (ii) are clear. (iii) A farthest point of K has norm D and lies in direction u1; apply (ii). (iv) Let A(b) be the area of the section of K at height b in direction u. By Brunn–Minkowski √A is even and concave on [-h,h]. So A is nonincreasing on [0,h] and q/|K|, the mean of b², is at most h²/3. For the lower bound compare with c(1-b/h)² of the same integral on [0,h]. The difference √A - √c(1-b/h) is concave and ≥ 0 at b = h, so it is either ≥ 0 throughout, hence 0, or changes sign once, from - to +. So the mean of b² is at least that of (1-b/h)², which is h²/10. Hence h(u)² is between 3q/|K| and 10q/|K| for every u. ∎

## 2. Reduction to a finite-dimensional inequality

**Theorem 2.** *Let n = 3, 0 < λ < 1, D > 1, D cos α ≤ 1. Suppose there is a trace-free quadratic form Q, which may depend on (λ,D,α), with*

    ∫_{S²}∫_1^D r² 1{r|θ·u0| ≤ 1} [ ½1{r|θ·u1| ≥ λD} - ½1{r|θ·u0| ≥ λ} + r²Q(θ) ]₊ dr dσ(θ)
          <  π ∫_λ^{λD} (1-b²)₊ db.                                              (T)

*Then no K as in section 1 has these values of λ, D, α.*

*Proof.*
1. By (1) at u0 and u1 and by symmetry of K, 0 = V(u1,λD) - V(u0,λ) = ∫_K g, with g(y) = ½1{|y·u1| ≥ λD} - ½1{|y·u0| ≥ λ} + Q(y). The last term adds 0 by inertia position.
2. Split K into B and K\B. On B: ∫_B Q = 0, so ∫_B g = V_B(λD) - V_B(λ) = -π∫_λ^{λD}(1-b²)₊db.
3. K\B lies in {1 < |y| ≤ D, |y·u0| ≤ 1}. So ∫_{K\B} g is at most the integral of g₊ over that set, the left side of (T).
4. Hence 0 ≤ (left side of (T)) - (right side of (T)) < 0, a contradiction.
5. *Uniformity as D → 1.* Put r = 1+τ(D-1). Both sides of (T) carry the factor D-1. After dividing by it, (T) reads

       ∫_0^1 ∫_{S²} r² 1{r|θ·u0| ≤ 1}[…]₊ dσ dτ < πλ ∫_0^1 (1-λ²r²)₊ dτ,        (T′)

   whose thresholds are λD/r and λ/r. (T′) makes sense at D = 1 too, so a closed cell D ∈ [1,1.02] can be tested. ∎

The proof never uses homothety beyond the two directions u0, u1. So whenever (T) holds for all admissible (D,α), **every** K = -K in inertia position that is not a ball satisfies V(u1,λh(u1)) < V(u0,λh(u0)).

## 3. Integer test

Take u0 = e3 and u1 = (sin α, 0, cos α). Symmetry of the integrand reduces S² to z ∈ [0,1], φ ∈ [0,π], times 4, and dσ = dz dφ. This quarter is cut into NZ × 2NZ equal cells, NZ = 256 or 512. The common factor π cancels.

For a parameter cell [l0,l1]×[D0,D1]×[α0,α1] and τ-shells [τ_i,τ_{i+1}], the program bounds:
- the threshold λD/r from below by l0·D0/(1+τ_{i+1}(D0-1)), because D/(1+τ(D-1)) increases in D and decreases in τ; and λ/r from above by l1/(1+τ_i(D0-1));
- |θ·u1| from above by its larger value at the two end angles plus (α1-α0)²/8, since it is the absolute value of a sinusoid in α of amplitude ≤ 1; |θ·u0| from below by the lower z-edge;
- Q(θ) from above by interval evaluation on the cell, and r² by the end of the shell that makes the bracket larger;
- the right side from below: λ(1-λ²r²) is concave in λ, so its positive part is smallest at an end of [l0,l1]; r is replaced by its largest value.

Cells with D0 cos α1 > 1 are empty by Lemma 1(iii). Q may be any trace-free form, so how it was found (a small floating-point linear program) is irrelevant.

## 4. The computation

The program [`cert.py`](three-dimensional-range-certificate/cert.py) applies the test of section 3; its only decision function is `verify`. The ranges are D ∈ [1, 1.83], which contains [1,√(10/3)], and α ∈ [0°,90°], with adaptive bisection. The accepted closed λ-blocks are 27 intervals with union **[.516, .700]** (checked by `cover_check.py`). With Theorem 2 and Lemma 1 this proves Theorem A.

- Coordinates are integers in units of 2⁻²⁰. Square roots use exact integer roots. Every product is rounded outward. The final comparison uses exact fractions.
- Sphere-cell weights are exact because φ is divided uniformly.
- The program asserts that the three free coefficients of Q are at most 4 (up to rounding), that D ≤ 2 and that NZ ≤ 512. Under these conditions the 64-bit sum stays below 2⁶³.
- **Assumed:** Python integers and fractions, numba 64-bit integers and mpmath interval cosines behave correctly, and assertions are active.
- The least relative margins are small (down to 0.00001). This is an effect of the bisection, which stops at the first success. The comparison itself is exact.
- Outside this range nothing was established: [.700,.704] did not close with the mesh and time limit used, and [.700,.725] and [.510,.516] were not completed.

## 5. From λ to t/|K| (Theorem B)

Write τ = t/|K|. V(u,a) decreases in a. So by (1) at u0 and u1:

- if λ ≤ λ1, then τ ≥ V(u0,λ1h(u0))/|K|;
- if λ ≥ λ2, then τ ≤ V(u1,λ2h(u1))/|K|.

Both right sides can be bounded over **all** K = -K in inertia position. Homothety is not used for this.

- *Lower bound.* Scale so that min h = h(u0) = 1. Then B ⊂ K, K ⊂ {|y·u0| ≤ 1} and K ⊂ √(10/3)B by Lemma 1. So in a direction y with z = |y·u0| the radial value p of K lies in [1, min(√(10/3),1/z)].
- *Upper bound.* Scale so that max h = h(u1) = 1. Then p lies in [√(3/10),1] for every direction, and z = |y·u1|.

By symmetry V(u,λ) = ½|K ∩ {|y·u| ≥ λ}|. Fix numbers T ≥ 0 and a, and add the integral over K of the trace-free form a|y|²P₂(z), which is 0. Here P₂(z) = (3z²-1)/2. In polar coordinates, V(u,λ) - T|K| is the integral over the sphere of

    f(z,p) = ((p³ - (λ/z)³)₊)/6 - Tp³/3 + aP₂(z)p⁵/5      (first term 0 at z = 0).

The surface measure is uniform in z. So if ∫_0^1 min_p f(z,p) dz > 0 with u = u0, then V(u0,λ) > T|K|. If ∫_0^1 min_p (-f(z,p)) dz > 0 with u = u1, then V(u1,λ) < T|K|. The minimum is over the range of p above.

The program [`taucert.py`](three-dimensional-range-certificate/volume/taucert.py) proposes T and a by linear programming and then bounds this integral from below in exact fractions, with 500 cells in z and 80 in p. It gives

    λ ≤ .516  implies  τ > .141,
    λ ≥ .700  implies  τ < .0903.

So .0903 ≤ τ ≤ .141 forces .516 < λ < .700, and Theorem A applies. ∎

## 6. A dimension-free distance bound (Theorem C)
Let K be in inertia position with section variance s² = q/|K|, the same for all u. The normalised section function in direction u is an even log-concave density f, nonincreasing in |x|, with variance s². Let x = λh(u), so ∫_x^∞ f = τ.
- Chebyshev: 2τ ≤ s²/x², so x ≤ s/√(2τ).
- f(0) ≤ 1/(√2 s). (Compare f with the density f(0)e^{-2f(0)|x|}. Since log f is concave, there is one sign change on x > 0, from + to -. So s² ≤ 1/(2f(0)²).) Hence ½-τ ≤ x f(0) gives x ≥ √2 s(½-τ).

The ratio of the two bounds is 1/(√τ(1-2τ)), and it bounds max h/min h. ∎ For τ = 1/6 it is 3.67 in every dimension. It degenerates as τ → 0 and as τ → ½.

## 7. Limits

- For n = 3, λ below .516 and above .700 is not covered. Theorem B follows from Theorem A and adds no new bodies; it states a sufficient condition on t/|K| alone. All n ≥ 4 are open here.
- The ends of the volume range are not sharp. For a ball, λ = .516 and λ = .700 give t/|K| = .1473 and .0608.
- Two directions alone cannot be expected to reach every λ. Unreviewed floating-point tests suggest that this method has room for λ from about .45 to .79 only, and almost none for n = 4.
- Not checked in Lean. No human expert has read it. No claim of novelty or priority.

## References

- M. Meyer, S. Reisner, A geometric property of the boundary of symmetric convex bodies and convexity of flotation surfaces, Geom. Dedicata 37 (1991), 327–337. Cited for credit.
- C. Schütt, E. Werner, Homothetic floating bodies, Geom. Dedicata 49 (1994), 335–348. Not opened.
- E. Werner, D. Ye, On the homothety conjecture, Indiana Univ. Math. J. 60 (2011), 1–20; [arXiv:0911.0642](https://arxiv.org/abs/0911.0642). Read in part.
- A. Stancu, The homothety conjecture for centrally symmetric bodies of revolution, [arXiv:2612.31613v1](https://arxiv.org/abs/2612.31613v1), 18 December 2026.
