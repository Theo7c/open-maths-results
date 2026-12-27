# Centrally symmetric bodies in dimension 3 homothetic to a floating body: an extended range (partial result)

*Work in progress, 27 December 2026. **Partial, computer-assisted result.** AI-written and **reviewed by AI only, not Lean-verified.** No human check, and novelty is not established. See sections 6 and 7 and the [provenance](PROVENANCE.md#three-dimensional-extended-range-note).*

**Summary.** For bodies K = -K in R³ whose floating body K_t, for one single volume t, is λK, this note extends the [wider-range note](three-dimensional-wider-range.md) from 0.440 ≤ λ ≤ 0.722 to **0.390 ≤ λ ≤ 0.760**, and in cut-off volume from 6.3%–18.59% to **6.3%–21.49%**. The gain in volume is at the upper end only; it comes from the new ratios below 0.440. The extension of ratios above 0.722 does not move the 6.3% end.

## 0. Result

K = -K is a convex body in R³, |K| its volume, and K_t = λK for one t in (0,|K|/2).

| | Statement | How |
|---|---|---|
| A | The test (T*) below is valid and never weaker than the two-direction test (T) of the [first note](three-dimensional-range.md) | paper |
| B | **0.390 ≤ λ ≤ 0.440 or 0.722 ≤ λ ≤ 0.760: K is an ellipsoid** | computer-assisted |
| C | **0.390 ≤ λ ≤ 0.760: K is an ellipsoid** | B and Theorem B of the wider-range note |
| D | **0.063 ≤ t/\|K\| ≤ 0.2149: K is an ellipsoid** | C and section 5 |

**Not covered:** λ < 0.390, λ > 0.760, t/|K| outside [0.063, 0.2149], bodies without central symmetry, and every dimension above 3.

## 1. Setting

As in the wider-range note, section 1. V(u,a) = |{y ∈ K : y·u ≥ a}|, h is the support function, B the unit ball, and by Meyer and Reisner

(1) V(u,λh(u)) = t for every unit u.

K is in inertia position (∫_K Q = 0 for every trace-free quadratic form Q), scaled so that min h = 1 = h(u0). Let D = max h = h(u1) and α ∈ [0,90°] the angle between u0 and u1. Then B ⊂ K ⊂ DB, K ⊂ {|y·u0| ≤ 1}, ±Du1 ∈ K, D cos α ≤ 1 and D² ≤ 10/3 (first note, Lemma 1).

## 2. The sharpened two-cap test

Let C = conv(B ∪ {±Du1}) and ρ_C its radial function. With c = |θ·u1|,

    ρ_C(θ) = D/(c + √(1-c²)√(D²-1)) if c ≥ 1/D,   ρ_C(θ) = 1 otherwise.                 (2)

Put g(y) = ½1{|y·u1| ≥ λD} - ½1{|y·u0| ≥ λ} + Q(y) and ρ^*(θ) = min(D, 1/|θ·u0|).

**Theorem 1.** *Let 0 < λ < 1, D > 1, D cos α ≤ 1. If some trace-free Q satisfies*

    ∫_{S²} max_{ρ_C(θ) ≤ p ≤ ρ^*(θ)} ∫_1^p r² g(rθ) dr dσ(θ)  <  π∫_λ^{λD}(1-b²)₊db,        (T*)

*then no K as in section 1 has these λ, D, α.*

*Proof.* By (1) at u0 and u1, symmetry of K and inertia position, 0 = V(u1,λD) - V(u0,λ) = ∫_K g. The ball contributes V_B(λD) - V_B(λ) = -π∫_λ^{λD}(1-b²)₊db, since ∫_B Q = 0. As K is star-shaped with radial function ρ, the rest is ∫_{S²}∫_1^{ρ(θ)} r²g(rθ)dr dσ. By convexity C ⊂ K, so ρ_C ≤ ρ, and ρ ≤ ρ^* by section 1. So the rest is at most the left side of (T*), and 0 ≤ (left side) - (right side) < 0, a contradiction.

*Formula (2).* The part of ∂C outside B consists of two cones with apexes ±Du1, tangent to B along |y·u1| = 1/D. At height b ∈ [1/D,D] the cone has radius (D-b)/√(D²-1). Put b = rc and radius r√(1-c²) and solve for r. ∎

**Comparison with (T).** The left side of (T) is ∫∫_1^{ρ^*} r²g₊. For every p ≤ ρ^* we have ∫_1^p r²g ≤ ∫_1^{ρ^*} r²g₊, so the left side of (T*) is never larger. Convexity lets the integrand count with its sign on C \ B, and star shape means that a positive piece of a ray behind a negative piece cannot be taken without it. We do **not** show that the sharpening is needed: in all eight sampled (λ,D) pairs the old test also has positive room in floating point.

## 3. The finite check

**D ≤ D_z: zonal test.** Theorem Z and the shell reduction of the wider-range note, sections 2 and 3, unchanged, with a newly written checker `zonal.js`.

**D ≥ D_z: (T*).** Put r = 1+τ(D-1) and divide by D-1. The right side becomes πλ∫_0^1(1-λ²r²)₊dτ. Fix a closed cell [l0,l1]×[D0,D1]×[α0,α1], sphere cells and shells τ ∈ [l/m,(l+1)/m]. `twocap2.js` bounds as follows.
- *Slope.* On each shell r²g ≤ U_l. The first threshold λD/r is bounded below by l0·D0/(1+τ_{l+1}(D0-1)), and the second, λ/r, above by l1/(1+τ_l(D0-1)). Q is bounded above by interval evaluation, and r² is taken at the end that makes the product larger. |θ·u1| is bounded above by its values at the two end angles plus (α1-α0)²/8.
- *Certain part.* |θ·u1| is bounded below by its least value at the two end angles when θ·u1 has one sign at both (it is a sinusoid in α, so concave where positive, and the angle cell is shorter than π). If signs differ or are unclear, the bound is 0. A shell counts as contained in C only if its largest radius 1+τ_{l+1}(D1-1) is at most ρ_C for D = D0 at this lower bound. This suffices, because C grows with D and ρ_C is nondecreasing in c.
- *Maximum over p.* Let L_l = Σ_{i<l}U_i. The integral up to a point of shell l is at most max(L_l,L_{l+1}). So the maximum is at most max L_l over the knots from the last certain one to the end of the last reachable shell. A shell is unreachable if (least |θ·u0|)·(least r) > 1 on the cell.
- *Right side.* λ(1-λ²R²)₊ with R the largest radius of the shell, at the worse of l0, l1.

Cells with D0 cos α1 > 1 are empty. Q comes from an untrusted floating-point search.

**Arithmetic.** Coordinates are integers in units 2⁻²⁰, stored in doubles. All sums and products stay below 2⁵³, and division by 2²⁰ is exact before floor or ceiling. Thresholds and the final comparison are BigInt fractions, and square roots are BigInt integer roots. Cosines come from a BigInt Taylor sum at 100 bits, padded by 2⁻⁸⁰. `zonal.js` uses one inexact float quotient per entry and then scales it by 2²⁰ before `floor`. For the meshes used, each positive denominator exceeds 2³¹ and the numerator is at most 2⁴¹ in size, so the scaled value is below 2³⁰ and its rounding error below 2⁻²²; it is lowered by 1 unit before use.

## 4. The computation

| λ | zonal test for | (T*) for |
|---|---|---|
| [.390,.412] | D ≤ 1.15 | D ≥ 1.15 |
| [.412,.440], [.722,.742] | D ≤ 1.2 | D ≥ 1.2 |
| [.742,.752] | D ≤ 1.15 | D ≥ 1.15 |
| [.752,.760] | D ≤ 1.125 | D ≥ 1.125 |

- (T*) is covered up to D = 1.826, and 1.826² > 10/3. All 26 blocks are accepted. The least relative margin is 1.7·10⁻⁵; a cell is accepted at the first success and the comparison is exact.
- All 45 saved zonal certificates pass, with least margin .00045.
- `union.js` confirms in exact fractions that both tests together cover [.390,.440] and [.722,.760].

## 5. From λ to t/|K|

As in the first note, section 5: if λ ≤ λ1 then t/|K| ≥ V(u0,λ1)/|K|. Adding ∫_K a|y|²P₂(y·u0/|y|)dy = 0, with P₂(z) = (3z²-1)/2, gives for T < 1/2

    (V(u0,λ1) - T|K|)/4π ≥ ∫_0^1 min_{1≤p≤min(1.8258,1/z)} [ (p³-(λ1/z)³)₊/6 - Tp³/3 + aP₂(z)p⁵/5 ] dz.

`tau_low.py` (exact integers, 1000×160 cells) finds the right side positive for λ1 = .390, T = .2149, a = -.42667, with slack .000031. So λ ≤ .390 implies t/|K| > .2149 (for a ball the value at λ = .390 is .2223).

The wider-range note proves that λ ≥ .722 implies t/|K| < .063. So .063 ≤ t/|K| ≤ .2149 forces .390 < λ < .722, and C applies. ∎

## 6. Limits and dependencies

- Statements C and D depend on Theorem B of the [wider-range note](three-dimensional-wider-range.md), D also on its bound at λ = .722, and B on its Theorem Z. Those are computer-assisted and reviewed by AI only. Equation (1) is cited from Meyer and Reisner.
- The ends are not sharp. Stopping here reflects the meshes used, not evidence about the statement.
- Assumed: JavaScript BigInt and IEEE double arithmetic and floor, and Python integers and fractions, behave correctly.
- Not checked in Lean as a whole. One step, the joined two-cap exclusion, has a separate [partial Lean check](lean-twocap/README.md) that assumes equal cap volume and trusts Lean's compiler (`native_decide`). No human expert has read it.

## 7. Checks, novelty and earlier work

- A GPT model audited the research version of this note and these programs and returned "holds with fixes" (the rounding explanation in section 3, now corrected). It reproduced the 45 zonal certificates, separately recomputed the weakest cell of each in Python, and reran one of the 26 two-cap blocks. It did not rerun the other 25 blocks or the public results relied on.
- The full set of checks was rerun from the files published here; all passed.
- The older public program `verify_zonal.py` was not run on the new certificates.
- **Novelty is not established.** Stancu, [arXiv:2612.31613](https://arxiv.org/abs/2612.31613) (18 December 2026), states that centrally symmetric bodies of revolution homothetic to a floating body are ellipsoids, for every single volume; where that applies it covers more than the ranges here. We have not verified it. See also the [earlier public work](PROVENANCE.md#earlier-public-work-found-after-release) recorded for this problem. The search was limited.

## Credit and reuse

Coordinated by Theo7c; argument, programs and review are AI-assisted (Claude and GPT models). Text: CC BY 4.0. Code and certificates: Apache 2.0.
