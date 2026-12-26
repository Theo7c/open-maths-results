# Cube-symmetric bodies in dimension 3 homothetic to a floating body: a wider range (partial result)

*Work in progress, 26 December 2026. **Partial, computer-assisted result.** AI-written and **paper-reviewed by AI, not Lean-verified.** No human check, and novelty is not established. See section 7 and the [provenance](PROVENANCE.md#cube-symmetry-wider-range-note).*

**Summary.** The [earlier note on cube symmetry](cube-symmetry.md) ("the first note") shows that a cube-symmetric body in R³ with K_t = λK is a ball if 1/2 ≤ λ ≤ 3/4, or if 0.105 ≤ t/|K| ≤ 0.14. This note extends the two ranges to 0.296 ≤ λ ≤ 3/4 and 0.105 ≤ t/|K| ≤ 0.24. It uses a different criterion, in which the directions are averaged with a positive weight, and a computation in integers and fractions with outward rounding. The remaining values stay open.

## 0. Result

G is the group of all 48 signed coordinate permutations of R³. K is a G-invariant convex body with K_t = λK for one t in (0,|K|/2). Here K_t is the floating body, as in the first note. No smoothness, curvature or closeness to a ball is assumed.

| | Statement | Basis |
|---|---|---|
| A′ | If **0.296 ≤ λ ≤ 1/2**, then K is a ball | Theorem W (proved, section 1) and a computation (sections 2 to 4) |
| A″ | If **0.296 ≤ λ ≤ 3/4**, then K is a ball | A′ and Theorem A of the first note |
| B′ | If **0.105 ≤ t/\|K\| ≤ 0.24**, then K is a ball | A″, section 5, and the bound .105 of the first note |

A′, A″ and B′ are computer-assisted. As in the first note, they also hold for invertible affine images, with "ellipsoid" for "ball".

The first note compares two extreme directions. That comparison fails, numerically, below about λ = .31. So the part from .296 to about .31 is out of reach for that comparison however fine the mesh.

**Still open:** λ < .296 and λ > 3/4, that is, t near half volume and small t.

For the relation to known results see section 0 of the first note. That the hypotheses here differ from those results is not a claim of novelty.

## 1. Theorem W

**Notation** (from the first note). ρ is the radial function of K, h its support function, σ the area on S², and V(u,a) = |K ∩ {x·u ≥ a}|. Homothety gives, by section 1 of the first note,

    V(u, λh(u)) = t    for every unit vector u.                                  (1)

v(s) = π(1-s)²(2+s)/3 for 0 ≤ s ≤ 1 is the cap volume of the unit ball. For s > 0 put k_{u,s}(y) = (1/48)·#{g ∈ G : gy·u ≥ s}, and for a function w on S² put T_s w(y) = ∫ w(u) k_{u,s}(y) dσ(u).

**Theorem W.** *Let 0 < λ < 1. Suppose that for every u1 in S² there is a bounded measurable G-invariant w ≥ 0 with W = ∫w dσ > 0 such that, for almost every y and every ρ in (1,√3] with ρ·max_g gy·u1 ≤ 1,*

    F(ρ) = ∫_1^ρ [ r²( T_{λ/r}w(y) - W k_{u1,λ/r}(y) ) - πλ(1-λ²r²)₊ w(y) ] dr < 0.          (W)

*Then K_t = λK for one t in (0,|K|/2) implies that K is a ball.*

*Proof.* Scale so that min ρ = min h = 1, attained by h at u1. Then 1 ≤ ρ ≤ √3 (as in section 2 of the first note: K contains the orbit of each of its points, and max_g gy·u1 ≥ 1/√3).

1. By (1), V(u,λh(u)) = t for all u, so W·V(u1,λ) = ∫w(u)V(u,λh(u))dσ(u).
2. V(u,a) = ∫_a^∞ A(u,b) db, with A(u,b) the section area at height b. So V(u,λh(u)) = V(u,λ) - ∫_λ^{λh(u)} A(u,b) db.
3. K contains the unit ball, so A(u,b) ≥ π(1-b²)₊. Also h(u) ≥ ρ(u) ≥ 1. Both make the subtracted integral at least ∫_1^{ρ(u)} πλ(1-λ²r²)₊ dr (put b = λr). Hence V(u,λh(u)) **≤** V(u,λ) - ∫_1^{ρ(u)} πλ(1-λ²r²)₊ dr. Since w ≥ 0, this may be multiplied by w and integrated.
4. In polar coordinates V(u,λ) = ∫_{S²} ∫_0^{ρ(y)} r²·1{y·u ≥ λ/r} dr dσ(y). By invariance of ρ and w, 1{y·u ≥ s} may be replaced by k_{u,s}(y). The part r ≤ 1 of ∫wV(u,λ)dσ - W·V(u1,λ) is W·v(λ) - W·v(λ) = 0.
5. Together: 0 ≤ ∫_{S²} F_y(ρ(y)) dσ(y), where F_y is F at y.
6. If ρ(y) > 1, the point ρ(y)·gy is in K, so ρ(y)·gy·u1 ≤ h(u1) = 1. So (W) applies and F_y(ρ(y)) < 0 (for almost every such y). If ρ(y) = 1, it is 0. Hence ρ = 1 almost everywhere, and by continuity K is the unit ball. ∎

## 2. Reduction to finitely many integer tests

By invariance take u1 and y in the chamber x ≥ y ≥ z ≥ 0. Cut λ into cells [a,b], u1 into cells, y into cells Y_i, and let w be constant w_i on (the orbit of) Y_i, with one w for each pair (λ-cell, u1-cell). Take shells r_0 = 1 < … < r_12 = 1.733 (> √3); the programs use r = 1, 1.015, 1.035, 1.06, 1.09, 1.125, 1.165, 1.21, 1.27, 1.34, 1.43, 1.55, 1.733.

On shell j = [r_j, r_{j+1}], for all λ in [a,b], y in Y_i, u1 in its cell:

- T_{λ/r}w(y) ≤ T̄_ij, using the threshold a/r_{j+1} lowered by the cell radii;
- k_{u1,λ/r}(y) ≥ k̲_ij, using b/r_j raised by the cell radii;
- ∫_shell πλ(1-λ²r²) dr is concave in λ (here λr < 1), so it is at least its smaller end-point value c_j.

**The acceptance test.** For every i and every j such that some y in Y_i could have ρ > r_j (with u1 in its cell),

    Σ_{l≤j} (T̄_il - W k̲_il)(r_{l+1}³ - r_l³)/3  <  w_i Σ_{l≤j} c_l.                      (T)

**(T) implies (W), also between the r_j.** Fix λ, y, u1 and put d_l = T̄_il - W k̲_il. Let F̄(ρ) be F with the shell-l integrand replaced by r²d_l - πλ(1-λ²r²)w_i. Then F ≤ F̄, F̄(1) = 0, and (T) gives F̄(r_{j+1}) < 0. (The same holds at every earlier r_{l+1}: if y can have ρ > r_j, it can have ρ > r_l for l ≤ j.) On shell j, if d_j > 0 the derivative of F̄ increases, so F̄ is convex and lies below the larger end value, strictly inside the shell. If d_j ≤ 0, then F̄ is strictly decreasing, since w_i > 0. So F̄ < 0 on (1,r_{j+1}]. ∎

The weights w may be any positive numbers. So how they were found is irrelevant.

## 3. The computation

[wcheck.py](cube-symmetry-wider-range-certificate/wcheck.py) holds the cells, the tables and the exact test `verify`. [wcheck2.py](cube-symmetry-wider-range-certificate/wcheck2.py) imports these unchanged; only the search for w differs.

- Directions: 196 to 400 u1-cells; a rejected cell is split into four, up to five levels. y: 1600 or 3136 cells; the integral T uses four times as many.
- λ-cells: width .01 on [.40,.50], and .003 to .005 below.
- **All accepted closed λ-cells together cover [.296,.500]** ([cover.py](cube-symmetry-wider-range-certificate/cover.py); there are 33 of them). Between them, .345 to .50 was accepted at the first or second level. The hardest cell is [.296,.299], which needed all five levels.

With Theorem W this gives A′, and with Theorem A of the first note it gives A″.

Not accepted: the cells tried in [.260,.296] stay open. A first run of [.300,.323] with `wcheck.py` also failed, because the search stopped with too small a margin for the exact test. `wcheck2.py` raised that margin and those cells pass. `verify` was not changed. The outputs of the failed runs are not included, apart from the two open cells listed in `q03.out`.

"Least slack" in the outputs is as small as 0.00000 at the five printed decimals (cell [.331,.335]). This is not a danger sign for (T), which is a strict comparison of integers, but it means there is no spare room in those weights. In the runs of `wcheck2.py`, which asked the search for a larger margin, the printed least slack of the accepted cells is between .00008 and .0018.

Commands, run times and file hashes are in the [certificate folder](cube-symmetry-wider-range-certificate/README.md).

## 4. What is rigorous, and under which assumptions

- Cell corners are integer vectors, centres are arbitrary integer vectors near the cells, and radii are integer upper bounds (integer square roots). Dot products are exact 64-bit integers.
- Areas: solid angle = 2·atan(x) ≤ 2x, rounded up. The lower bound for W uses the exact total 4π minus the total excess of the area bounds times max w. Using a lower bound for W in (T) is safe, because k̲ ≥ 0.
- (T) is compared in 64-bit integers, with range checks. π enters through a 14-digit bracket.
- One matrix product uses binary64. Every entry and partial sum is an integer below 2⁵³, so it is exact. An exact integer test of each product with a random vector is also made.
- **Assumed:** correct integer and binary64 arithmetic and correct behaviour of Python 3.12.5, numpy 2.3.5 and numba 0.63.1. The assertions must be active (no `python -O`).
- Floating point is used only to propose centres and weights.
- Weights are not saved; the program finds them again on each run. A saved copy would make a separate checker easier.

This is not a formal (Lean) proof.

## 5. The range of t/|K|

As in section 4 of the first note: for λ ≤ L one has t ≥ V(u,Lh(u)) at u0 (a point where ρ is largest) and at u1, and one of two lower bounds per q-cell must be positive, where q = max ρ / min ρ. [tau.py](cube-symmetry-wider-range-certificate/tau.py) does this in exact arithmetic, with the outward errors of section 3.1 of the first note. It uses 40 q-cells and 12 x-bins.

| Test | worst bound | |
|---|---:|---|
| λ ≤ .296 implies t/\|K\| > .235 | +.0318 | proved |
| λ ≤ .296 implies t/\|K\| > **.24** | **+.002379** | proved |
| λ ≤ .296 implies t/\|K\| > .242 | -.0094 | not proved |
| control: λ ≤ 1/2 implies t/\|K\| > .14 | +.001997 | consistent with +.00198 in the first note |

So t/|K| ≤ .24 forces λ > .296, and t/|K| ≥ .105 forces λ < 3/4 (first note, section 4). With A″ this gives B′, end points included.

## 6. A numerical cross-check (not part of the proof)

(W) was also evaluated directly in floating point, with accepted weights, at random (λ,u1,y), by separate code for T, k and the r-integral. It takes its cells and weights from the certificate code, so it is only partly independent. The table shows the largest value of F(ρ)/((ρ-1)w), which must be negative. These sampling programs are not included, and nothing relies on them.

| λ | points | largest value |
|---|---:|---:|
| .350 to .355 | 1455 | -.150 |
| .296 to .299 | 287 | -.122 |

As a control, the constant weight w = 1 was rejected by `verify` in all 196 direction cells in both cases.

## 7. Status, weakest points and what is open

- **Partial result.** Dimension 3, cube symmetry, and the stated ranges only. Computer-assisted, paper-reviewed by AI, **not Lean-verified**, no human check, novelty not established.
- **Authorship.** Theorem W, the programs and the research note are by Claude Opus 5.6 (Anthropic).
- **Review.** Gemini 4 Neon (Google) reviewed the research note; verdict: holds. It checked Theorem W and the step from (T) to (W) by hand, and read the programs and stored outputs. Its own separately written program re-ran **6 of the 33 ratio cells** ([.296,.299], [.311,.315], [.331,.335], [.360,.365], [.420,.430], [.490,.500]) and **both volume bounds** (the .24 test and the .14 control). It used the author's weight search to propose weights, with its own acceptance test. **The other 27 cells rest on the audited programs and their stored outputs.** The reviewer's programs are not included. After the review two small wording repairs were made to the research note, and this public text was then edited from it; the edited text was not reviewed again.
- **Weakest points.** (1) The 27 cells without a second implementation. (2) The volume margin .002379 is small. (3) The result depends on correct integer, binary64 and runtime behaviour.
- **Gap below .296.** Only a small part of the direction cells stays open. Near .28 this may be mesh error. Exploratory linear programs, not included, suggested that weights might exist down to about .23. Not settled.
- **Gap above 3/4.** Exploratory runs of this method did not close at .75 and .78. By the numerical experiments of the first note, the two-direction comparison should reach about .82 there with a finer mesh.
- No mechanism is offered as λ → 0 or λ → 1. Volumes outside [0.105, 0.24] stay open, and so does the conjecture for general convex bodies in dimension 3.
