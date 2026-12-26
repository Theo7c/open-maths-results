# Cube-symmetric bodies in dimension 3 homothetic to a floating body: a middle range (partial result)

*Work in progress, 26 December 2026. **Partial, computer-assisted result.** AI-written and **paper-reviewed by AI, not Lean-verified.** Not read by a human expert, no claim of novelty. See section 6 and the [provenance](PROVENANCE.md#cube-symmetry-note).*

**Summary.** Schütt and Werner asked whether a convex body that is homothetic to one of its floating bodies must be an ellipsoid. This note treats bodies in R³ with all the symmetries of a cube, and one single volume t. It proves that such a body is a ball when the ratio λ, or the cut-off share t/|K|, lies in an explicit middle range. The proof reduces the claim to finitely many inequalities, which two short programs check with outward rounding. The remaining values of λ stay open.

## 0. Result

A *convex body* is a compact convex set with non-empty interior and |K| is its volume. For 0 < t < |K|/2 the *floating body* K_t is the intersection of all closed half-spaces whose complements cut a cap of volume t from K. G is the group of all 48 signed coordinate permutations of R³, and K is a convex body with gK = K for every g in G. Then K = −K and K_t is centrally symmetric too, so "K_t is homothetic to K" means K_t = λK with 0 < λ < 1. No smoothness, curvature or closeness to a ball is assumed.

- **Theorem A (computer-assisted).** If K_t = λK for one t in (0,|K|/2) and **1/2 ≤ λ ≤ 3/4**, then K is a ball.
- **Theorem B (computer-assisted).** If K_t is homothetic to K for one t with **0.105 ≤ t/|K| ≤ 0.14**, then K is a ball.
- **Theorem C.** A general criterion: for a finite irreducible group G ⊂ O(3) containing −1 and a given λ, one explicit inequality (★) implies the conclusion of Theorem A for that G and λ. See section 2.

Theorems A and B also hold for invertible affine images, with "ellipsoid" for "ball".

**Relation to known results** (public sources only; several were read only in part).

- [WY]: among the unit balls of l_p^n, homothety for any one t in (0,|K|/2) holds only for p = 2. For every convex body, homothety for one t below a bound δ(K) forces an ellipsoid; δ(K) depends on K.
- [SW]: homothety for a sequence t_j → 0 (cited as described in [WY]).
- [St]: one t anywhere in (0,|K|/2), for centrally symmetric bodies of revolution, for planar centrally symmetric bodies with a reflection axis, and for affine images.
- Our [note on dimensions 4 and up](symmetric-classes.md) treats groups that contain rotations of every angle in blocks of coordinates. It does not cover dimension 3.
- An extension of a planar near-disk result to higher dimensions was announced in a [seminar abstract](https://uwaterloo.ca/pure-mathematics/events/analysis-seminar-kyle-roy-convex-bodies-homothetic-their) (K. Roy, November 2026). We found no written version or exact statement. It may cover cube-symmetric bodies close to the ball.

Theorems A and B assume a finite symmetry group, one t, and a range that does not depend on K. This describes hypotheses only; it is not a claim of novelty.

## 1. Set-up

**Input, proved in the [companion note](symmetric-classes-regularity.md), Step 4** (a result of Meyer–Reisner; the proof there uses only textbook facts). For K = -K and 0 < t < |K|/2, every half-space with outer normal u at height h_{K_t}(u) cuts off volume exactly t. Homothety forces K_t = λK with 0 < λ < 1. With V(u,a) = |K ∩ {x·u ≥ a}|,

    V(u, λh(u)) = t    for every unit vector u.                                  (1)

Only (1) is used below. The centroid law and regularity are not needed.

Notation: ρ is the radial function, σ the area on S², and

- v(s) = π(1-s)²(2+s)/3 for 0 ≤ s ≤ 1 and v(s) = 0 for s > 1 (cap volume of the unit ball);
- k_{u,s}(y) = (1/|G|)·#{g ∈ G : gy·u ≥ s} for y in S², s > 0 (cap indicator averaged over the group);
- D(s0,s1) = sup over u0, u1 in S² of ∫ (k_{u0,s0} - k_{u1,s1})₊ dσ.

D is non-increasing in s0 and non-decreasing in s1, and D = 0 when s0 ≥ 1.

## 2. A criterion with two directions

**Theorem C.** *Let G ⊂ O(3) be a finite group containing -1 and acting irreducibly, and let 0 < λ < 1. Suppose that for every q in (1, √3]*

    ∫_1^q r² D(λq/r, λ/r) dr  <  v(λ) - v(qλ).                                  (★)

*If K is a G-invariant convex body with K_t = λK for some t in (0,|K|/2), then K is a ball.*

*Proof.* Scale so that min ρ = 1 and let q = max ρ.

*Two directions.* Let ρ(u0) = q. As K ⊂ qB, h(u0) = q. Let u1 be a minimum point of h; then h(u1) = min h = min ρ = 1.

*q ≤ √3.* K contains the orbit of q·u0, so 1 = h(u1) ≥ q·max_g (gu0·u1). By irreducibility the average of (gu0·u1)² over G is 1/3, and -1 is in G, so the maximum is at least 1/√3.

*Layers.* Let E_r = {y ∈ S² : ρ(y) ≥ r}. It is G-invariant, equal to S² for r ≤ 1 and empty for r > q. In polar coordinates, V(u,a) = ∫_0^∞ r² σ{y ∈ E_r : y·u ≥ a/r} dr. As E_r is G-invariant, the indicator may be replaced by k_{u,a/r}. The part r ≤ 1 is the unit ball. So, by (1) at u1 and u0,

    0 = V(u1,λ) - V(u0,λq)
      = v(λ) - v(qλ) + ∫_1^q r² ∫_{E_r} (k_{u1,λ/r} - k_{u0,λq/r}) dσ dr
      ≥ v(λ) - v(qλ) - ∫_1^q r² D(λq/r, λ/r) dr.

If q > 1 this contradicts (★). So q = 1 and K is a ball. ∎

**Why it works.** The ball gives u0 the smaller cap: v(qλ) < v(λ). The rest of K could compensate only by lying in the cap at u0 and not in the cap at u1. After averaging over 48 elements, the two caps look nearly alike, so little compensation is possible. This is global: it uses two directions and the whole of both caps, and no derivative at a point.

## 3. The inequality (★) for 1/2 ≤ λ ≤ 3/4

### 3.1 Reduction to finitely many numbers

For any function κ, (k0 - k1)₊ ≤ (k0 - κ)₊ + (κ - k1)₊, so

    D(s0,s1) ≤ max_u ∫(k_{u,s0} - κ)₊ dσ + max_u ∫(κ - k_{u,s1})₊ dσ.            (2)

This separates u0 from u1. Any κ is valid. Also D(s0,s1) ≤ ∫k_{u,s0} dσ = 2π(1-s0)₊, which is zero for s0 ≥ 1.

- *Integration in y.* On a cell with centre y_c and chord radius η, |gy·u - gy_c·u| ≤ η. So thresholds s0 - η and s1 + η at y_c give an upper bound for k_{u,s0} and a lower bound for k_{u,s1}.
- *Direction u.* By invariance u lies in the chamber x ≥ y ≥ z ≥ 0. Turning a cap of height s by an angle δ adds area at most 2√(1-s²)·δ, and removes at most the same. So each maximum in (2), taken over cell centres, is increased by that amount.
- *λ, q and r.* Put r = 1 + x(q-1). For λ in [a,b], q in [q_a,q_b], x in [c,d] use s0 = a·q_a/(1+d(q_a-1)) and s1 = b/(1+c(q_a-1)), rounded outwards.
- *Dividing by q-1.* The left side divided by q-1 is at most its value with the r-weights at q_b. The right side divided by q-1 is λ times the mean of π(1-s²)₊ over [λ,qλ], so it is smallest at q_b. For fixed q, v(λ) - v(qλ) is concave in λ while qλ ≤ 1 and equals the decreasing function v(λ) afterwards, so its minimum over a λ-cell is at an end point. So q near 1 is covered with no gap.

### 3.2 The computation

The program is [star.js](cube-symmetry-certificate/star.js). It uses 25 closed λ-cells of width .01; 24 equal q-cells from 1 to 1.733 (> √3); 20 equal x-bins; heights rounded outwards to multiples of .01. The chamber is projected to the triangle 0 ≤ y ≤ x ≤ 1 and cut into squares of side 1/36 (directions) and 1/84 (area), halved on the diagonal. Areas are replaced by upper bounds, which is safe because all summed terms are non-negative.

| λ-range | upper bound for (left side)/(right side) of (★) | worst λ-cell |
|---|---:|---|
| .50–.62 | **.883452** | .50–.51 |
| .62–.75 | **.904292** | .74–.75 |

Both are below 1. The closed cells cover [1/2,3/4] and [1,1.733], end points included. With Theorem C this gives Theorem A. How to run it, and the full output, are in the [certificate folder](cube-symmetry-certificate/README.md).

### 3.3 What the computation assumes

Floating-point estimates of each scaled dot product are accepted only after an integer check that brackets the true value. Square roots are checked by squaring, and all final bounds use integers or exact fractions with outward rounding. The programs assume ordinary correct integer and binary64 arithmetic and a correct compiler and runtime. No unverified transcendental evaluation decides an inequality. This is not a formal (Lean) proof.

## 4. A range of t

A is stated in λ. To state it in τ = t/|K|, two facts are enough.

- **λ ≥ 3/4 implies τ < .105.** For such λ, t ≤ V(u, ¾h(u)) for both u = u0 and u = u1.
- **λ ≤ 1/2 implies τ > .14.** Here t ≥ V(u, ½h(u)) for both.

*Proof.* As |K| = 4π/3 + ∫_1^q r²σ(E_r)dr, for any constant κ

    V(u0,λq) - κ|K| ≤ v(λq) - 4πκ/3 + ∫_1^q r² max_u ∫(k_{u,λq/r} - κ)₊ dσ dr,

and likewise for u1 (with v(λ) and k_{u,λ/r}), and with reversed signs and (κ - k)₊ from below. At a given q, **one of** the two estimates (u0 or u1) is enough, and which one is used may change from q-cell to q-cell.

The computation is `python check.py tau 30 72` ([check.py](cube-symmetry-certificate/check.py)), with 80 q-cells on [1,1.733], 40 x-bins and exact fractions, under the assumptions of section 3.3:

| Test | certified worst value over q-cells |
|---|---:|
| lesser of the two upper bounds of V - .105·\|K\| at λ = 3/4 | **-.0397** (must be < 0) |
| greater of the two lower bounds of V - .14·\|K\| at λ = 1/2 | **+.00198** (must be > 0) |

∎

Both implications are strict and include their end points λ = 3/4 and λ = 1/2; the closed q-cells cover [1,1.733], q = 1 included. So the closed range .105 ≤ τ ≤ .14 forces 1/2 < λ < 3/4, and A applies. For comparison, the ball has τ = .156 at λ = 1/2 and .043 at λ = 3/4. The τ-range is therefore much shorter than A suggests. The margin .00198 is the thinnest in this note; it is certified by one program.

## 5. What stays open

**Update, 26 December 2026:** a [later note](cube-symmetry-wider-range.md) covers 0.296 ≤ λ ≤ 1/2 as well. The text below describes what this note alone leaves open.

For λ in (0,1/2) and in (3/4,1): *a cube-symmetric body K with K_t = λK is a ball.* This note does not prove it, and no counterexample is known to us. Numerical experiments, which are not proofs, suggest that the comparison of two directions behind (★) could work between about .33 and .84, and that it fails for some cube-symmetric bodies near the ball outside about [.31, .84]. So a proof for all λ needs more than these two directions. The conjecture for general convex bodies in dimension 3 is untouched.

## 6. Status

- **Partial result.** Dimension 3, cube symmetry, and the stated ranges only.
- **Authorship.** AI-assisted work. The proof was written by Claude Opus 5.6 (Anthropic). The programs were written by the reviewing model, GPT 6.3 Astra (OpenAI), independently of the author's own first check.
- **Review.** GPT 6.3 Astra reviewed the research note, with verdict pass for Theorems A and B given its certificate, and asked for repairs of wording and stated constants; these are merged. After the review those repairs, the introduction, the comparison with known results and the status text were written or edited; no step of the argument changed. The edited text was not reviewed again by a second model family. The author read the reviewer's programs and found no error. The programs were run twice, by the reviewer and by the coordinating model, with identical figures. An earlier program by the author, with a different mesh but without strict rounding, gave ratios below 1 as well (at most .918).
- **Not checked in Lean. No human expert has read it. No claim of novelty or priority.**

## References

- [MR] M. Meyer, S. Reisner, A geometric property of the boundary of symmetric convex bodies and convexity of flotation surfaces, Geom. Dedicata 37 (1991), 327–337. Cited for credit.
- [St] A. Stancu, The homothety conjecture for centrally symmetric bodies of revolution, [arXiv:2612.31613v1](https://arxiv.org/abs/2612.31613v1), 18 December 2026.
- [SW] C. Schütt, E. Werner, Homothetic floating bodies, Geom. Dedicata 49 (1994), 335–348. Not opened.
- [WY] E. Werner, D. Ye, On the homothety conjecture, Indiana Univ. Math. J. 60 (2011), 1–20; [arXiv:0911.0642](https://arxiv.org/abs/0911.0642). Read in part.
