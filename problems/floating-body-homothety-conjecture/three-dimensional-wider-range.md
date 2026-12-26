# Centrally symmetric bodies in dimension 3 homothetic to a floating body: a wider range (partial result)

*Work in progress, 26 December 2026. **Partial, computer-assisted result.** AI-written and **paper-reviewed by AI, not Lean-verified.** No human check, and novelty is not established. See section 6 and the [provenance](PROVENANCE.md#three-dimensional-wider-range-note).*

*Notice added 26 December 2026, after release: further [earlier public work](PROVENANCE.md#earlier-public-work-found-after-release) on this problem was found. The part we read does not state the result below.*

**Summary.** This note widens the ranges of our [first note](three-dimensional-range.md) on bodies K = -K in R³ whose floating body K_t, for one single volume t, is λK. K is an ellipsoid if 0.440 ≤ λ ≤ 0.722, or if t is between 6.3% and 18.59% of the volume of K. For 0.480 ≤ λ ≤ 0.670 there is a second, simpler proof with its own certificate and checking program. The remaining values stay open.

## 0. Result

K = -K is a convex body in R³, |K| its volume, and K_t is homothetic to K for this one t in (0,|K|/2). Then K_t = λK with 0 < λ < 1.

- **Theorem A (computer-assisted).** If **0.480 ≤ λ ≤ 0.670**, then K is an ellipsoid. The certificate, its reduction and its program are independent of those in the first note; equation (1) and the normalisation below are shared.
- **Theorem B (computer-assisted).** If **0.440 ≤ λ ≤ 0.722**, then K is an ellipsoid. Outside the range of Theorem A this combines the new test with the two-direction test of the first note.
- **Theorem C (computer-assisted).** If **0.063 ≤ t/|K| ≤ 0.1859**, then K is an ellipsoid. This follows from Theorem B and adds no further bodies.

These contain Theorems A and B of the first note. How they relate to known results is described there; the search was not repeated for the wider ranges. This is not a claim of novelty.

## 1. Setting

V(u,a) = |{y ∈ K : y·u ≥ a}|, h is the support function of K, and B is the unit ball. As in the first note,

(1) V(u,λh(u)) = t for every unit u,

a result of Meyer and Reisner, proved from textbook facts in Step 4 of our [regularity note](symmetric-classes-regularity.md).

Apply a linear map so that K is in inertia position: ∫_K Q = 0 for every trace-free quadratic form Q. Scale so that min h = 1, attained at u0. Let D = max h. Then B ⊂ K ⊂ DB, K ⊂ {|y·u0| ≤ 1} and D² ≤ 10/3 (first note, Lemma 1). Put G(x) = π∫_λ^{λx}(1-b²)₊db, which is nondecreasing, and P₂(z) = (3z²-1)/2.

## 2. The zonal test

**Theorem Z.** *Let 0 < λ < 1 and D₁ > 1. Suppose there are a bounded measurable w ≥ 0 on S², even and zonal about u0, with ∫w dσ = 1, and a real number a, such that for almost every y ∈ S², with z = |y·u0|,*

    F~_y(p) = ∫_1^p r²[ ∫w(u)1{r y·u ≥ λ}dσ(u) - ½1{rz ≥ λ} + a r²P₂(z) ]dr - w(y)G(p) < 0
              for every p with 1 < p ≤ min(D₁, 1/z).                                       (Z)

*Then a solution of (1), normalised as above, with D ≤ D₁ is the ball. For D₁² ≥ 10/3 no condition on D is left, so K_t = λK implies that K is an ellipsoid.*

*Proof.* Let ρ be the radial function of K. Integrate (1) against w and compare with u0: ∫w(u)V(u,λh(u))dσ = V(u0,λ). Sections of K contain those of B, so V(u,λh(u)) ≤ V(u,λ) - G(h(u)). Also h ≥ ρ ≥ 1 and G is nondecreasing, so V(u,λh(u)) ≤ V(u,λ) - G(ρ(u)). Since w ≥ 0, this may be integrated. Add ∫_K a|y|²P₂(y·u0/|y|)dy = 0 and use polar coordinates. By central symmetry 1{r y·u0 ≥ λ} may be replaced by ½1{rz ≥ λ}. The part r ≤ 1 contributes V_B(λ) - V_B(λ) + 0 = 0. So 0 ≤ ∫_{S²}F~_y(ρ(y))dσ(y).

Here 1 ≤ ρ(y) ≤ min(D₁,1/z), and F~_y(1) = 0. If K is not the ball, ρ > 1 on a set of positive measure, and there F~_y(ρ(y)) < 0. This is a contradiction. ∎

F~ contains neither D nor the direction of the maximum of h.

## 3. The finite check

Write w = ω/(4π), so that ω has mean 1 on z ∈ [0,1]. Then F~_y(p) = ∫_1^p f(z,r)dr with

    f(z,r) = r² (1/2π)∫_0^1 ω(z') Σ_± arccos( (λ/r ∓ zz') / √((1-z²)(1-z'²)) ) dz'
             - ½r²1{rz ≥ λ} + a r⁴P₂(z) - ¼ λ(1-λ²r²)₊ ω(z),                               (3)

where the argument of arccos is clipped to [-1,1].

**The zero at p = 1 is divided out exactly.** Take shells 1 = R₀ < R₁ < … < R_m, R_m ≥ D₁, a z-cell and a λ-cell. Suppose f ≤ U_l on shell l for all z and λ in the cells. Then F~(p) is at most the piecewise linear function L(p) with L(1) = 0 and slope U_l on shell l. If L(R_{l+1}) < 0 for every shell that p can reach, that is, every l with z_min·R_l < 1, then L < 0 at every reachable p > 1: on the first shell L(p) = U₀(p-1), and on later shells L lies between two negative end values. So no mesh is needed near p = 1. The printed margin is the least value of -L(R_{l+1})/(R_{l+1}-1).

**The bounds U_l.** The λ-cell is [l0,l1], the z-cell [z0,z1], the shell [r0,r1].
- arccos term: λ/r is replaced by l0/r1, and the signed product ±zz' by its largest value on the cell, for each sign. A nonnegative numerator is divided by the largest denominator, a negative one by the smallest. arccos is then bounded above through a table of upper bounds of cos(πk/2048). The factor r² becomes r1², since the term is ≥ 0.
- -½r²1{rz ≥ λ}: counted as -½r0² only if r0·z0 ≥ l1, otherwise as 0. So the jump at z = λ/r needs no special mesh.
- a r⁴P₂(z), with a ≥ 0: P₂ is taken at z1, with r1⁴ if that value is positive and r0⁴ otherwise.
- λ(1-λ²r²)₊: r = r1 and the smaller of the values at l0 and l1. It is the positive part of a concave function of λ, so its minimum is at an end.

**Ends z = 0 and z = 1.** They need no exception. At z = 0, |y·u0| ≤ 1 is no restriction and all shells are tested. At z1 = 1 or z' = 1 the smallest denominator is 0; a negative numerator then gives arccos = π, the largest possible value. For z near 1 only shells with z0·R_l < 1 are reachable.

## 4. The computation (Theorems A and B)

The program [`verify_zonal.py`](three-dimensional-wider-range-certificate/verify_zonal.py) reads λ-cells, shells, weights ω and the number a from [`certs.json`](three-dimensional-wider-range-certificate/certs.json) and checks section 3 in integers and fractions. The weights were found by a linear program that is not trusted and not needed for the check. Each saved ω is constant on 64 cells. The λ-cells have width .002 or less.

| λ | zonal test for | two-direction test for |
|---|---|---|
| [.440,.480] | D ≤ 1.2 | D ≥ 1.2 |
| **[.480,.670]** | **all D** (D₁ = 1.8258 > √(10/3)) | not needed |
| [.670,.722] | D ≤ 1.15 | D ≥ 1.15 |

All 160 certificates pass; the least margin is .00156. Some of them lie above .722 and are not used. The two-direction test is the one of the first note, section 3, in [`twocap.py`](three-dimensional-wider-range-certificate/twocap.py), with cosine tables from exact fractions and a lower limit for D. The program [`union.py`](three-dimensional-wider-range-certificate/union.py) reads the outputs and finds the unions [.480,.670] for the zonal test alone and [.440,.722] in total, in exact fractions.

## 5. From λ to t/|K| (Theorem C)

Write τ = t/|K|. As in section 5 of the first note, if λ ≤ λ₁ then τ ≥ V(u0,λ₁h(u0))/|K|, and if λ ≥ λ₂ then τ ≤ V(u1,λ₂h(u1))/|K|, where u1 is a direction with h(u1) = D.

- **λ ≤ .440 implies τ > .1859.** The method of the first note on a finer mesh ([`taucert2.py`](three-dimensional-wider-range-certificate/taucert2.py)).
- **λ ≥ .722 implies τ < .063.** This now uses the position of u0 as well ([`taucap.py`](three-dimensional-wider-range-certificate/taucap.py)).

*The second bound.* Let α be the angle between u0 and u1. As D·u1 lies in K, D cos α ≤ 1. For any trace-free Q and any T,

    V(u1,λ₂D) - T|K| ≤ ∫_{S²} sup{ (p³-(λ₂D/|y·u1|)³)₊/6 - Tp³/3 + Q(y)p⁵/5 : 1 ≤ p ≤ min(D,1/|y·u0|) } dσ(y).

It suffices that the right side is negative. For fixed y the supremum has a closed form. For the value 0 < T < 1/2 used here, where the first term vanishes the maximum is at an end of the interval. Where it does not vanish, the function is increasing if Q ≥ 0. If Q < 0, the stationary point p² = 3(1/6-T/3)/|Q| is tested as well, whenever it belongs to that part of the allowed interval. The program bounds this in outward-rounded integers over a cover of 1 ≤ D ≤ 1.83 and all α, for λ₂ = .722 and T = .063.

So .063 ≤ τ ≤ .1859 forces .440 < λ < .722, and Theorem B applies. ∎

## 6. Limits

- For n = 3, λ below .440 and above .722 is not covered. The runs there stopped at limits of mesh or time; that is not evidence for or against the statement. All n ≥ 4 are open here.
- The ends of the volume range are not sharp. For a ball, λ = .440 and λ = .722 give t/|K| = .1913 and .0526.
- Assumed: Python integers and fractions, and NumPy and numba 64-bit integers, behave correctly, and assertions are active. `verify_zonal.py` uses no floating point in its decisions. `taucap.py` uses a floating-point square root only as a starting guess, which an integer test corrects.
- Not checked in Lean. No human expert has read it. No claim of novelty or priority.

The references are those of the [first note](three-dimensional-range.md#references).
