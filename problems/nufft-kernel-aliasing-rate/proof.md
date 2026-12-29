# Proof: the conjectured aliasing rate is not the supremum

29 December 2026. Work in progress; written and reviewed by AI, no human check. See [provenance](PROVENANCE.md). All arithmetic was done by hand.

**The conjecture** (Barnett, [arXiv:2001.09405v2](https://arxiv.org/abs/2001.09405v2), Conjecture 15, in our words). Barnett fixes N and σ > 1 (with n = σN) and conjectures that, among kernels supported on [−πw/n, πw/n], the largest exponential decay constant that the error ε can approach as w → ∞ is π√(1 − 1/σ). Precisely, this number is conjectured to be the supremum of the constants c with ε = O(e^{−cw}). The error, numbered (18) in the paper, is

    ε = max_{|k|≤N/2, x∈R} | Σ_{m≠0} ψ̂(k+mn) e^{i(k+mn)x} |  /  min_{|k|≤N/2} |ψ̂(k)|.

The paper's Poisson formula (13) asks for ψ in L¹ of bounded variation. Nothing else is asked of the kernels.

**The trivial case, not the result.** Let N be fixed and k and n integers. Once w ≥ n the support may contain [−π, π]. Take ψ(x) = Σ_{|j|≤N/2} e^{ijx} on [−π, π] and 0 elsewhere. For integer k, ψ̂(k) = 2π if |k| ≤ N/2 and 0 otherwise. Every aliased k+mn has size at least n − N/2 > N/2, so ε = 0. Below, one bound covers every N > 0, every w ≥ 1 and every real k in the band, which rules this out.

Conventions: ψ̂(ξ) = ∫ψ(x)e^{iξx}dx, n = σN, and t = ξ/n is scaled frequency. H is the open upper half-plane and H̄ its closure in C.

## Result

**Theorem 1 (σ = 2).** There is an explicit number g with **0.7299 ≤ g ≤ 0.783** such that for every real N > 0 and every real w ≥ 1 there is a real, even, continuous kernel ψ of bounded variation, supported in [−πw/n, πw/n], n = 2N, whose error (18), taken over all real |k| ≤ N/2 and all real x, satisfies

    ε ≤ 440 · e^{−π g w}.

Since g > 1/√2 = 0.70710…, Conjecture 15 fails at σ = 2, uniformly in N. The gain is at least 3.2%.

**Theorem 2 (every σ > 1).** For each σ > 1 there are g(σ) > √(1 − 1/σ) and C(σ) such that the same holds with n = σN and ε ≤ C(σ) e^{−π g(σ) w}.

Theorem 2 needs no numerical estimate, so at σ = 2 it gives the strict inequality without the arithmetic of Part B. It still rests on Part A.

**Idea.** Build an entire function that is exactly cos(real number) on every aliased band, so its size there is at most 1, and cosh(large number) on the wanted band. It may be large in the gap 5/4 < |t| < 7/4, which (18) never looks at. No zeros are placed one at a time. The only rounding is choosing one integer.

---

## Part A. The construction, for any σ > 1

Put b = 1/(2σ) ∈ (0, 1/2), and

    e = (1−b)²,  α = (1+b)²,  β = (2−b)²,  so 0 < b² < e < α < β.

**A1 (aliased bands).** If |t| ≤ b and m is a non-zero integer, then |t+m| ∈ [1−b, 1+b] when |m| = 1, and |t+m| ≥ 2−b when |m| ≥ 2. So (t+m)² ∈ B := [e, α] ∪ [β, ∞).

**A2 (definitions).** For τ ∈ H̄ let R(τ) = √(τ−e)·√(τ−α)·√(τ−β), each root having argument in [0, π/2]. Let

    c₀ = ∫_α^β τ|R(τ)|⁻¹dτ / ∫_α^β |R(τ)|⁻¹dτ ∈ (α, β),
    Θ(s) = ½ ∫_e^s (τ − c₀)/R(τ) dτ,   s ∈ H̄.

The singularities at e, α, β are integrable (inverse square roots). So Θ is well defined, continuous on H̄ and analytic in H.

**A3 (values on the real line).** Follow the argument of R from right to left: 0, π/2, π, 3π/2.

- *s in [e, α].* R = −|R| and τ < c₀, so the integrand is (c₀−τ)/|R| > 0. Θ is real and increases from 0 to
  K := ½∫_e^α (c₀−τ)/|R| dτ > 0.
- *s in [α, β].* R = i|R|, so Θ(s) = K + i·y(s), with y(s) = ½∫_α^s (c₀−τ)/|R| dτ. By the choice of c₀, y(β) = 0. As y first rises and then falls, y > 0 inside the gap.
- *s ≥ β.* R > 0, so Θ is real, starting from Θ(β) = K.
- *s ≤ e.* R = −i|R|, so Θ(s) = i·G(s), with G(s) = ½∫_s^e (c₀−τ)/|R| dτ ≥ 0. G is strictly decreasing in s on (−∞, e].

**A4 (growth).** For large τ in H̄, (τ−c₀)/R(τ) = τ^{−1/2}(1 + O(1/τ)). The error term O(|τ|^{−3/2}) is integrable, so Θ(s) − √s is bounded on H̄, where √s lies in the closed first quadrant.

**A5 (the entire function).** Let a ≥ 0 satisfy **aK = j, an integer**. Then Q(s) = cos(πaΘ(s)), s ∈ H̄, extends to an entire function that is real on R, and s = t² gives

    |Q(t²)| ≤ C_a e^{πa|Im t|} for all complex t.

*Proof.* Q is analytic in H and continuous on H̄. It is real on R by A3:
- on B, Θ is real;
- on s ≤ e, Q = cosh(πaG(s));
- on [α, β], Q = cos(πj + iπa·y(s)) = (−1)^j cosh(πa·y(s)). This is the only place where the integer is needed.

By Schwarz reflection, Q(s̄) := conj Q(s) gives an entire function. For s ∈ H̄, |Q(s)| ≤ e^{πa|Im Θ(s)|} ≤ C_a e^{πa|Im √s|} by A4. By reflection the same holds in the lower half-plane. With s = t², |Im √s| = |Im t|. ∎

C_a may depend on a. It is used only to find the support, never in the error bound.

**A6 (sizes).** |Q(s)| ≤ 1 for s ∈ B, because Q is the cosine of a real number there. For |t| ≤ b, Q(t²) = cosh(πaG(t²)) ≥ cosh(πag), where

    g := G(b²) = ½∫_{b²}^e (c₀−τ)/|R(τ)| dτ > 0.

**A7 (the kernel).** Given w ≥ 1, let j = ⌊K(w−1)⌋ and a = j/K. Then w − 1 − 1/K < a ≤ w − 1. Define

    S(t) = ( sin(πt/2) / (πt/2) )²,   F(t) = Q(t²) S(t),   ψ̂(ξ) = F(ξ/n).

*Admissibility.*
- F is entire, even, real on R, and |F(t)| ≤ C e^{π(a+1)|Im t|} with a+1 ≤ w.
- On the real line Q(t²) is bounded: at most 1 for t² ∈ B, and continuous on the remaining bounded set. So F(t) = O(1/(1+t²)), and F is in L¹ and L².
- By the Paley–Wiener theorem, ψ is supported in [−πw/n, πw/n]. It is continuous because F ∈ L¹, and real and even because F is.
- tF(t) = O(1/(1+|t|)) is in L², so ψ′ ∈ L². As the support is compact, ψ′ ∈ L¹, and ψ has bounded variation.
- Σ_m |ψ̂(k+mn)| converges. So Poisson's formula (13), and with it (18), applies to ψ.

F does not depend on N or n. ∎

**A8 (numerator).** Let |k| ≤ N/2 and t = k/n, so |t| ≤ b. For every real x, by A1 and A6,

    |Σ_{m≠0} ψ̂(k+mn)e^{i(k+mn)x}| ≤ Σ_{m≠0} S(t+m) ≤ (4/π²) Σ_{m≠0} 1/(t+m)² = (4/π²)( π²/sin²(πt) − 1/t² ).

The value at t = 0 is meant as a limit. Pairing ±m, each 1/(m−t)² + 1/(m+t)² increases with |t|. So the maximum over the band is at |t| = b. Call it U(b).

**A9 (denominator).** S decreases on [0, 1/2], so for |t| ≤ b, F(t) ≥ S(b)·cosh(πag) ≥ ½S(b)e^{πag} > 0.

**A10 (bound).** From A7, A8 and A9,

    ε ≤ (2U(b)/S(b)) e^{−πag} ≤ (2U(b)/S(b)) · e^{πg(1+1/K)} · e^{−πgw}.

Every constant depends on σ only. ∎

---

## Part B. σ = 2: g by hand

Here b = 1/4, e = 9/16, α = 25/16, β = 49/16. Substitute x = 16τ and write 16c₀ = 37 − δ.

**B1 (bounds on δ): 0 < δ < 1.46.** In the gap put x = 37 + 12c, c = cos φ. Then dx/√((x−25)(49−x)) becomes dφ, and x − 9 = 28(1 + 3c/7). So −δ/12 is the mean of c over 0 < φ < π with weight f(c) = (1+3c/7)^{−1/2}. Pair c with −c, put v = 3c/7 for c ∈ (0,1), and let E(c) = f(−c) + f(c):

    (f(−c) − f(c)) / E(c) = (1 − √(1−v²))/v = v/(1+√(1−v²)) ∈ (0, v/1.9035],

because √(1−v²) ≥ √40/7 > 0.9035. So

    0 < δ ≤ 12·(3/7)/1.9035 · (E-weighted mean of c²).

E is even with positive Taylor coefficients, so 2 ≤ E(c) ≤ E(1) = √(7/4) + √(7/10) < 2.1597. The unweighted mean of cos²φ is ½. The weighted mean is therefore at most ½·2.1597/2 < 0.540, and δ < 5.1429·0.540/1.9035 < 1.46. ∎

**B2 (the comparison function).** For x < 25 put

    h(x) = (37−δ−x)/√((25−x)(49−x)),   y = 37 − x > 12.

As (25−x)(49−x) = y² − 144,

    h² − 1 = (144 + δ² − 2δy)/(y² − 144).                               (*)

For 12 < y ≤ 36, B1 gives 2δy < 105.2, so the top is positive and **h > 1**. On this range the right side of (\*) has a falling positive top and a rising positive bottom, so h decreases in y. For fixed y, the right side of (\*) decreases in δ.

**B3 (K > 1).** K = (1/8)∫_9^25 h(x)(x−9)^{−1/2}dx > (1/8)∫_9^25 (x−9)^{−1/2}dx = 1. Here y ∈ (12, 28).

**B4 (g).** g = (1/8)∫_1^9 h(x)(9−x)^{−1/2}dx. With x = 9 − 8u²,

    g = (1/√2) ∫_0^1 h du,   y = 28 + 8u² ∈ [28, 36].

With h replaced by 1 this is exactly 1/√2, the conjectured rate divided by π. As h > 1, **g > 1/√2**.

*Size.* h decreases in u, so on each quarter of [0,1] it is at least its value at the right end. Using δ < 1.46 in (\*), with top 146.1316 − 2.92y:

| u | y | h² − 1 at least | h at least |
|---|---|---|---|
| 1/4 | 28.5 | 62.9116/668.25 > 0.0941 | 1.0459 |
| 1/2 | 30 | 58.5316/756 > 0.0774 | 1.0379 |
| 3/4 | 32.5 | 51.2316/912.25 > 0.0561 | 1.0276 |
| 1 | 36 | 41.0116/1152 > 0.0355 | 1.0175 |

The mean is above 1.0322, so g > 0.70710·1.0322 > **0.7298**. Keeping one more digit in the table (1.04601, 1.03798, 1.02769, 1.01764; mean 1.03233) gives g > **0.7299**.

*Upper bound.* 2δy > δ², so h² < 1 + 144/640 = 1.225, h < 1.107 and g < 0.783.

**B5 (constant).**
- U(1/4) = (4/π²)(2π² − 16) = 8 − 64/π² < 1.516.
- sin z/z ≥ 1 − z²/6 at z = π/8 gives S(1/4) > 0.949.
- So 2U/S < 3.2. As K > 1 and g < 0.7828 (B4: 0.70711·1.107 < 0.7828), e^{πg(1+1/K)} < e^{2π·0.7828} < e^{4.9186} < 137.
- 3.2·137 < 440. ∎ (Theorem 1)

---

## Part C. Every σ > 1: strict gain without numbers

Let D = C \ [e, ∞). Compare two functions on D.

- v₁ = Im Θ on H̄, extended by v₁(s̄) = v₁(s). As Θ is purely imaginary on (−∞, e], the reflection s ↦ −conj Θ(s̄) continues Θ analytically across that ray. So v₁ is harmonic in D.
- v₀ = Im √(s−e), harmonic in D, zero on [e, ∞), extended in the same way.

Both are continuous up to the cut. v₁ − v₀ is bounded, by A4 and because √(s−e) − √s is bounded. On the cut v₀ = 0, while v₁ = 0 on B and v₁ = y > 0 inside (α, β). So v₁ − v₀ is a bounded harmonic function with non-negative boundary values, positive on an interval. By the Phragmén–Lindelöf maximum principle (one exceptional boundary point, at infinity), v₁ − v₀ > 0 in D. At s = b²:

    g = v₁(b²) > v₀(b²) = √((1−b)² − b²) = √(1−2b) = √(1 − 1/σ).

With A10 this proves Theorem 2, with C(σ) = (2U(b)/S(b))e^{πg(1+1/K)}. ∎

---

## Notes on scope

1. **Integer or real k.** The bound holds for all real k in the band, hence for integers. This family also breaks the literal form with N fixed, without needing w ≥ n or integer k. The trivial example above needs both, though it gives ε = 0.
2. **Phase and complex values.** x enters only through |e^{i(k+mn)x}| = 1, because the sum is bounded term by term. Evenness puts F in terms of t² and makes ψ real. Neither is needed for the error bound.
3. **Far tail.** S gives a decay of 1/t² at a cost of exactly 1 in width, which changes the constant and not the rate.
4. **Not claimed.** That πg is the best rate; that ψ is positive or decreasing; any gain at practical widths. The constant 440 is crude, and the proved bound drops below e^{−πw/√2} only for large w. The transform may be large in the gap; rounding error and conditioning are outside (18) and not addressed.
5. **Outside facts used.** Schwarz reflection, Paley–Wiener, Poisson summation as in the paper's (13), Σ1/(t+m)² = π²/sin²πt, and (Part C only) Phragmén–Lindelöf.
6. **Priority.** Not established. See [prior art](PRIOR-ART.md).
