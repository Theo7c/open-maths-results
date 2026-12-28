# Convex bodies homothetic to a floating body: three symmetric classes in dimensions 4 and up (partial result)

*Work in progress, 26 December 2026. **Partial result.** The homothety conjecture stays open for general convex bodies, and for general centrally symmetric bodies, in dimension 3 and up. AI-written and AI-reviewed. Not checked in Lean, not read by a human expert, no claim of novelty. See section 9.*

*Notice added 26 December 2026, after release: a statement containing Theorem 1 was already public, with a proposed proof, in [a repository of A. Vázquez Velasco](<https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/projects/convex-floating-body-rigidity/BLOCKS.md>) (by 14 December 2026; no longer online on 28 December 2026). See section 2.3 and the [provenance](PROVENANCE.md#earlier-public-work-found-after-release).*

**Summary.** Schütt and Werner asked whether a convex body that is homothetic to one of its floating bodies must be an ellipsoid. This note proves that it must, for one single volume t, in three classes of bodies defined by a symmetry group:

- **Theorem 1:** bodies invariant under a product O(k1) × ... × O(km) of orthogonal groups, for the block sizes listed below;
- **Theorem A:** bodies in the space of real k × 2 matrices invariant under left multiplication by O(k), k ≥ 2;
- **Theorem B:** bodies in the space of complex k × 2 matrices invariant under left multiplication by U(k), k ≥ 2.

No smoothness or closeness to a ball is assumed. The regularity the proofs need (∂K is C² with positive curvature) is proved in a [companion note](symmetric-classes-regularity.md), following section 2 of a recent preprint of A. Stancu [St].

## 1. Statements

A *convex body* is a compact convex set in R^n with non-empty interior, and |K| is its volume. For 0 < t < |K|/2 the *floating body* K_t is the intersection of all closed half-spaces whose complements cut a cap of volume t from K. "K_t is homothetic to K" means K_t = z + λK with λ > 0.

All classes below consist of bodies with K = −K, because −1 belongs to the group. Then K_t = −K_t, so z = 0, and λ < 1. So the hypothesis is always **K_t = λK with 0 < λ < 1**.

**Theorem 1.** Let R^n = R^{k1} ⊕ ... ⊕ R^{km} with m ≥ 2, and let K ⊂ R^n be a convex body invariant under O(k1) × ... × O(km). Assume either

- (i) m = 2 and k1, k2 ≥ 2; or
- (ii) m ≥ 3, every block has size at least 4 except possibly one, which has size at least 2.

If K_t is homothetic to K for one t in (0, |K|/2), then K is an ellipsoid. The same holds for invertible affine images of such bodies. The block sizes force n ≥ 4, and every n ≥ 4 occurs. **Dimension 3 is not covered by any theorem in this note.** (A [separate note](cube-symmetry.md) treats cube symmetry in dimension 3 for a middle range.)

**Theorem A.** Let k ≥ 2 and let K be a convex body in the space of real k × 2 matrices (dimension n = 2k), invariant under x → gx for all g in O(k). If K_t is homothetic to K for one t in (0, |K|/2), then K is an ellipsoid. The same holds for invertible affine images.

**Theorem B.** The same statement for complex k × 2 matrices (real dimension n = 4k), with invariance under x → gx for all g in U(k).

**Example (section 7).** For k ≥ 2 and x with columns p, q in R^k, let G = x^T x and

    φ(G) = (tr G)² + ¼(G11 − G22)² + ½(2 G12)²,     K0 = { x : φ(x^T x) ≤ 1 }.

K0 is a smooth, positively curved, O(k)-invariant convex body with **no linear hyperplane reflection** among its symmetries. So the class of Theorem A, and with 2k in place of k that of Theorem B, is not contained in the class of Theorem 1 or in the class of [St, Theorem 1], even after a linear change of variables. (We do not claim that K0 is homothetic to a floating body; by Theorem A it is not.)

## 2. Relation to known results

### 2.1 Stancu's Theorem 1

[St, Theorem 1] states: if K is a centrally symmetric convex body of revolution in R^n, n ≥ 3, or a centrally symmetric planar convex body with a reflection axis, and K_t is a positive homothetic copy of K for some 0 < t < |K|/2, then K is an ellipsoid; the same holds for invertible affine images.

The higher-dimensional class there is, in the notation above, O(n−1) × O(1): the two-block case with a block of size 1, which Theorem 1 does not treat. The planar part concerns n = 2, where none of the theorems above applies. In dimension n ≥ 3 **the classes overlap only in ellipsoids**:

**Proposition.** Let n ≥ 3 and let K be a centrally symmetric convex body that is a linear image of a body of revolution and also a linear image of a body invariant under one of the groups of Theorems 1, A or B. Then K is an ellipsoid.

*Proof.* Choose coordinates in which K is a body of revolution, so K is invariant under O(n−1) × O(1). The group Γ of all linear symmetries of K is compact and preserves some inner product, which we may take invariant under O(n−1) × O(1); after rescaling the axis, Γ ⊂ O(n). The identity component Γ° contains SO(n−1). Now so(n) is so(n−1) plus a copy of R^{n−1} on which SO(n−1) acts irreducibly (n ≥ 3), so a connected closed subgroup of SO(n) containing SO(n−1) is SO(n−1) or SO(n). If Γ° = SO(n), K is a ball. Otherwise Γ° = SO(n−1) fixes a non-zero vector e on the axis. But Γ° also contains B H B^{-1}, where B is linear and H is the identity component of the other group, namely SO(k1) × ... × SO(km) with all ki ≥ 2, or SO(k) or U(k) acting on the two columns. Then H fixes B^{-1}e ≠ 0, and none of these groups fixes a non-zero vector. ∎

The centre of an affine image can be moved to the origin, so the same holds for affine images. The method here reuses Stancu's: two positive functions solve one integral equation with a non-negative kernel, and a maximum principle is applied to their ratio. The flux identity (2) for trace-free matrices is [St, Lemma 4] stated for a general trace-free matrix. What is different here is the choice of matrix fields and the kernels.

### 2.2 How the three theorems overlap

A body invariant under O(k) × O(k) on R^k ⊕ R^k is invariant under the diagonal O(k), so case (i) of Theorem 1 with k1 = k2 is contained in Theorem A. Since U(k) ⊂ O(2k), the bodies of Theorem A with 2k rows belong to the class of Theorem B.

### 2.3 Other published results

- For t small depending on K, the conclusion is already known for every convex body: [SW] for a sequence t_j → 0, [St06, St09] for smooth bodies, [WY] in general. The content of the theorems here is for the other values of t.
- [WY] also settles the unit balls of l_p^n, for all t. For p ≠ 2 these have only finitely many linear symmetries, so they are not in the classes above.
- [FRSY, Theorem 5.1] treats all smooth origin-symmetric bodies in dimension n ≥ 3 under homothety for **every** t in an interval ending at |K|/2.
- In the plane, [ANRSY] proves the conjecture for symmetric bodies near the disc and gives non-symmetric counterexamples.

- **[VV]** treats, for n ≥ 3 and one arbitrary t, bodies invariant under O(d1) × ... × O(dq) with at most two of the block sizes less than 3. This contains Theorem 1: in case (i) there are only two blocks, and in case (ii) at most one block has size less than 3. It also contains bodies of revolution. We found it after this note was released, and have read the statement but not checked the proof.

In the sources we checked we found no statement covering Theorem A or B for one arbitrary t. That search was limited, it had missed [VV], and it is not evidence of novelty.

## 3. Cited inputs

**[MR] Meyer and Reisner, Theorem 3(a), (b), (d)** (pp. 334–335). Let K be a centrally symmetric convex body in R^n and let t lie strictly between 0 and |K|/2. Then K_t is strictly convex, and each hyperplane cutting volume t from K supports K_t at the centroid of its section of K. *Used for:* the centroid identity (1) below, in all three theorems. For bodies with K_t = λK, what is needed is also proved in the [companion note](symmetric-classes-regularity.md).

**[St] Stancu, arXiv 2612.31613v1, section 2** (2.1–2.3). *Hypotheses, as stated there:* K = −K, 0 < t < |K|/2, any dimension n, and **no** assumption that K is a body of revolution; in 2.3, K_t = λK for one such t. *Conclusion:* ∂K is C^∞ with everywhere positive Gauss curvature. *Used for:* the line of proof of this regularity. It is a preprint dated 18 December 2026, not yet refereed. The theorems here do not depend on it: the part needed, that ∂K is C² with positive curvature, is Theorem R of the [companion note](symmetric-classes-regularity.md), proved there from textbook facts in every dimension n ≥ 2.

**What depends on what.** Theorems 1, A and B follow from Theorem R of the [companion note](symmetric-classes-regularity.md) and the arguments below. The Example and the Proposition of 2.1 do not use it.

Otherwise the note uses standard facts: the divergence theorem, Haar measure on compact groups, the singular value decomposition, and the trace inequality |tr B| ≤ (sum of the singular values of B).

## 4. Common set-up

Let K = −K with K_t = λK, 0 < λ < 1. By Theorem R of the [companion note](symmetric-classes-regularity.md), which follows [St, section 2], ∂K is C² with positive curvature. Let h be the support function, N(x) the outer unit normal at x in ∂K, and A(x) the (n−1)-volume of the section of K by the cutting hyperplane with normal N(x). By [MR] (or Theorem R(a)) and homothety that hyperplane has height λh(N(x)), and

    (1)   the centroid of its section is λx.

Put x\* = N(x)/h(N(x)), so that x · x\* = 1, and dμ = h(N) dS on ∂K. For a real matrix M with trace 0 let f_M(x) = x\* · Mx, and let C(x) = { y in ∂K : y · x\* ≥ λ }. Then

    (2)   ∫_{C(x)} f_M dμ = c(x) f_M(x),     where c(x) = λ h(N(x)) A(x) > 0.

*Proof.* The field y → My has divergence tr M = 0. Apply the divergence theorem to the cap K ∩ {y · x\* ≥ λ}. On the curved part, N(y) · My dS(y) = f_M(y) dμ(y). The outer normal of the flat part is −N(x), so its flux is −A(x) N(x) · M(λx) by (1). This equals −λ h(N(x)) A(x) f_M(x). ∎

Let F(x) = ½ ‖x‖_K², where ‖·‖_K is the gauge of K. Then ∇F(x) = x\* on ∂K, and D²F is positive definite away from 0 and homogeneous of degree 0. Let 0 < κ ≤ Λ be its extreme eigenvalues.

## 5. Proof of Theorem 1

The affine statement follows from the linear one, since floating bodies are affine equivariant. Write x = (x_1, ..., x_m) by blocks and θ_i = x_i/|x_i| when x_i ≠ 0. In both cases (i) and (ii) every block has size at least 2. The functions h, A and the measure μ are invariant under the group.

**The ratios r_i.** If x_i ≠ 0, invariance gives x\*_i parallel to θ_i. It is a positive multiple: restricted to the line that moves x_i along θ_i, F is even and strictly convex. So x\*_i = |x\*_i| θ_i. Put r_i = |x_i| / |x\*_i|. This extends to a positive continuous function on all of ∂K. Indeed, at x_i = 0 (write x = (x', x_i) with x' ≠ 0), the block D²_{ii}F(x', 0) commutes with O(k_i), so it is μ_i(x') times the identity, with μ_i > 0. Since ∇_i F(x', 0) = 0, Taylor's formula in the block x_i gives x\*_i = μ_i(x') x_i + o(|x_i|), locally uniformly. So r_i → 1/μ_i.

**The equation.** Fix i ≠ j (chosen below). Put f_ij(x) = |x_j| |x\*_i|. For x with x_i, x_j ≠ 0 apply (2) with the matrix My = (y · b) a, where a = θ_i(x) in block i and b = θ_j(x) in block j; it has trace 0. Then replace y by gy and average over g in the group. Put a_k = |x\*_k(x)| |y_k|. One finds gy · x\* = Σ a_k s_k and f_M(gy) = f_ij(y) s_i s_j, where s_1, ..., s_m are independent and s_k is one coordinate of a uniform point of the sphere S^{k_k − 1}, with density ρ_k proportional to (1 − s²)^{(k_k − 3)/2}. Also f_M(x) = f_ij(x). Hence

    (3)   ∫_{∂K} L(x,y) f_ij(y) dμ(y) = c(x) f_ij(x),
          L(x,y) = E[ s_i s_j 1{a_i s_i + a_j s_j + c' ≥ λ} ],     c' = Σ_{k ≠ i,j} a_k s_k.

Exchanging i and j gives the **same** L. So w = f_ij / f_ji = r_j / r_i satisfies, on Ω = { x in ∂K : x_i ≠ 0, x_j ≠ 0 },

    (4)   w(x) = ∫ w dP_x,     dP_x(y) = L(x,y) f_ji(y) dμ(y) / ( c(x) f_ji(x) ),

and P_x has total mass 1. It is a probability measure once L ≥ 0.

**Choice of pairs.** In (i) take (i, j) = (1, 2); then c' = 0. In (ii) let b be the block of size less than 4, or any block if there is none, and take i = b, j ≠ b. Then every block occurring in c' has size at least 4.

**The law of c'.** Let a_c = Σ_{k ≠ i,j} a_k. If a_c > 0, then c' has an even density g, strictly decreasing on [0, a_c) and zero beyond. *Proof.* For a block of size at least 4 and a > 0, the density p of a s_k is even, supported on [−a, a], absolutely continuous with integrable derivative (including size 4), and strictly decreasing on (0, a). If g_0 is even, non-increasing in |z| and strictly decreasing on [0, α_0) with support [−α_0, α_0], then

    (5)   −(p ∗ g_0)'(z) = ∫_0^a (−p'(v)) [ g_0(z − v) − g_0(z + v) ] dv.

The integrand is non-negative, and for 0 < z < a + α_0 it is positive on the non-empty set (0, a) ∩ (z − α_0, z + α_0). Induct on the number of non-zero summands, starting from a single density. ∎

**L ≥ 0.** Condition on |s_i|, |s_j| and put U = a_i|s_i| + a_j|s_j|, D = | a_i|s_i| − a_j|s_j| |. Summing over the four signs, L = E[ |s_i s_j| Δ ] / 4, where

    Δ = P(λ − U ≤ c' < λ − D) − P(λ + D ≤ c' < λ + U).

If a_c = 0, then Δ = 1 when D < λ ≤ U and 0 otherwise. If a_c > 0, then Δ = ∫_D^U ( g(λ − v) − g(λ + v) ) dv ≥ 0, because |λ − v| < λ + v for v > 0.

**L(x,y) > 0 for y near x in Ω.** At y = x we have Σ a_k = x · x\* = 1 and a_i, a_j > 0. If a_c > 0, pick v in (0, a_i + a_j) ∩ (λ − a_c, λ + a_c); this is non-empty because a_i + a_j = 1 − a_c and 0 < λ < 1. If a_c = 0, pick v = λ. With positive probability D < v < U (take |s_i|, |s_j| slightly larger than v/(a_i + a_j)), and then Δ > 0. So L(x,x) > 0. Since a_i s_i + a_j s_j has no atoms when a_i, a_j > 0, L is continuous at such points.

**Maximum in Ω.** The set Ω is connected, because k_i, k_j ≥ 2, and dense in ∂K. Suppose w attains its maximum over ∂K at x in Ω. By (4), w equals this maximum on the support of P_x, which contains a neighbourhood of x. So the set of maximum points in Ω is open and closed, and w is constant on Ω, hence on ∂K.

**Maximum at x0 outside Ω.** *Claim:* there are a compact set V ⊂ Ω with μ(V) > 0 and c0 > 0 such that

    L(x,y) ≥ c0 |x\*_i| |x\*_j|     for y in V and x in Ω near x0.

Granting this: c(x) is bounded, f_ji(x) = r_i |x\*_i| |x\*_j|, and f_ji has a positive minimum on V. So P_x(V) ≥ δ for some fixed δ > 0. Then max w − w(x) = ∫ (max w − w) dP_x ≥ δ (max w − max_V w). Letting x → x0 gives max w = max_V w, so the maximum is also attained in V ⊂ Ω, and the previous case applies.

*Proof of the claim.* Let a_k^0 be the values of a_k at x = y = x0; they add to 1. Take V a closed patch in Ω with non-empty interior, close enough to x0. Being compact in Ω, it has |y_i| and |y_j| bounded below.

*Case 1: exactly one of x0_i, x0_j vanishes.* Call that index p and the other q, so a_p^0 = 0, a_q^0 > 0 and a_q^0 + a_c^0 = 1. Put Z = a_q s_q + c'. Pairing s_p with −s_p,

    (6)   L = E[ 1{s_p > 0} s_p M([λ − a_p s_p, λ + a_p s_p)) ],     M(I) = E[ s_q 1{Z in I} ].

The signed measure M has density m = φ ∗ (law of c'), where φ(v) = v ρ_q(v/a_q) / a_q² for |v| < a_q; this φ is odd and positive on (0, a_q). So m(z) = ∫_0^{a_q} φ(v) (g(z − v) − g(z + v)) dv if a_c > 0, and m(z) = φ(z) if a_c = 0. We need m ≥ κ1 > 0 near λ, uniformly for nearby parameters.

- If a_c^0 = 0 (this includes m = 2): a_q → 1 > λ and |c'| ≤ a_c → 0. So m(z) = E φ(z − c') is bounded below near λ, as φ is continuous and positive there.
- If a_c^0 > 0: at least one scale in c' is positive in the limit. Its density depends uniformly continuously on the scale, and convolution with the remaining terms (coupling their variables) keeps this. So g → g^0 uniformly, with g^0 strictly decreasing on [0, a_c^0). Take a closed interval I inside (0, a_q^0) ∩ (λ − a_c^0, λ + a_c^0), which is non-empty because a_q^0 + a_c^0 = 1 > λ. Restricting the integral for m to I gives a positive lower bound for z near λ.

Since a_p → 0 as x → x0, (6) gives L ≥ E[ 1{s_p > 0} s_p · 2 κ1 a_p s_p ] = κ1 a_p E[s_p²]. On V, |y_p| is bounded below, so a_p ≥ const · |x\*_p|; and |x\*_q| is bounded. This is the claim.

*Case 2: x0_i = x0_j = 0* (so m ≥ 3 and a_c^0 = 1). Choose a block t ≠ i, j with a_t^0 > 0, let p be the density of a_t s_t and g_r that of the rest of c'. By (5), −g'(z) = ∫_0^{a_t} (−p'(v)) (g_r(z − v) − g_r(z + v)) dv, or −p'(z) if the rest is zero. The two bullet arguments of case 1, with −p' in place of φ and g_r in place of g, give −g' ≥ κ2 > 0 almost everywhere near λ, uniformly. Since g is absolutely continuous, g(λ − v) − g(λ + v) ≥ 2 κ2 v for small v. As a_i + a_j → 0,

    Δ ≥ ∫_D^U 2 κ2 v dv = κ2 (U² − D²) = 4 κ2 a_i a_j |s_i s_j|,

so L ≥ κ2 a_i a_j E[s_i² s_j²]. On V, |y_i| and |y_j| are bounded below. ∎ (claim)

**End.** So w = r_j/r_i is constant: r_2/r_1 in case (i), and r_j/r_b for every j in case (ii). Since x\*_i = x_i/r_i, the vector x\* is a positive multiple of Qx, where Q is a fixed positive definite block-diagonal matrix. So for every tangent vector v of ∂K at x, Qx · v = 0. Hence x · Qx is constant on the connected surface ∂K, and K is an ellipsoid. ∎

**Where the method stops.** For bodies that are only invariant under all coordinate reflections (all blocks of size 1), the law of c' is not unimodal and L changes sign: with (a_i, a_j, a_third) = (0.15, 0.10, 0.40) and λ = 0.3 the eight signs give L = −1/8. Theorem 1 says nothing about three or more blocks when two of them have size 2 or 3.

## 6. Proof of Theorems A and B

### 6.1 Notation

𝔽 = R with G = O(k), or 𝔽 = C with G = U(k); k ≥ 2; V_𝔽 = 𝔽^{k×2} with inner product ⟨x,y⟩ = Re tr(x^† y), where ^† is the conjugate transpose. The symbol x\* always means the polar point of section 4. Since G contains −1, section 4 applies, and (2) holds for every real-linear M with real trace 0, with f_M(x) = ⟨x\*, Mx⟩.

For x in ∂K put G_x = x^† x (a 2 × 2 matrix, ≥ 0), d(x) = (det G_x)^{1/2} and Ω = { x in ∂K : rank x = 2 }. Ω is open and dense in ∂K, and Ω/G is the set of positive definite 2 × 2 matrices up to a positive factor, which is **connected**.

### 6.2 A uniform bound

**Lemma.** For x in Ω there is a unique 2 × 2 matrix S(x) with x\* = x S(x). It is Hermitian (symmetric if 𝔽 = R), continuous, G-invariant, and κ I ≤ S(x) ≤ Λ I.

*Proof.* Invariance gives ⟨Ax, x\*⟩ = 0 for every skew-Hermitian A, so x\* x^† is Hermitian: x\* x^† = x x\*^†. Multiplying on the right by x G_x^{-1} gives x\* = x S with S = x\*^† x G_x^{-1}. Then x S x^† is Hermitian and x is injective, so S is Hermitian. For a unit vector e in 𝔽^k let u = 1 − 2ee^† in G. Then F(ux) = F(x), ⟨x − ux, x\*⟩ = 2 e^† x S x^† e and |ux − x|² = 4 |x^† e|². The functions F − κ|·|²/2 and Λ|·|²/2 − F are convex on the whole space, so 2κ |x^† e|² ≤ 2 e^† x S x^† e ≤ 2Λ |x^† e|². As e varies, x^† e runs over all directions in 𝔽². ∎

The bound holds **uniformly up to the boundary of Ω**; section 6.5 depends on this.

### 6.3 One equation for every Q

Let J = [[0,1],[−1,0]], let Q be a Hermitian 2 × 2 matrix (symmetric if 𝔽 = R), and let A be a k × k matrix over 𝔽 with A^T = −A (transpose, without conjugation). Put

    M_{A,Q}(y) = A ȳ J^{-1} Q.

It is real-linear with real trace 0: for 𝔽 = R its trace is tr A · tr(J^{-1}Q) = 0; for 𝔽 = C it anticommutes with multiplication by i. For every y, y^† A ȳ = a_A(y) J for a scalar a_A(y). Hence on Ω, with φ_Q(y) = tr(S(y)Q), which is real,

    (7)   f(y) := f_{M_{A,Q}}(y) = Re tr( S(y) y^† A ȳ J^{-1} Q ) = Re[a_A(y)] · φ_Q(y),

and f(y) = 0 when rank y = 1.

Write x = E_x G_x^{1/2} with E_x^† E_x = I. Fix x in Ω and take A = E_x J E_x^T. For g in G put g' = E_x^† g E_y, a 2 × 2 matrix. Using B J B^T = (det B) J for 2 × 2 matrices B one gets

    a_A(gy) = conj(det g') d(y),     a_A(x) = d(x),     ⟨gy, x\*⟩ = Re tr(g' Z),
    Z = G_y^{1/2} S(x) G_x^{1/2},     det Z > 0.

Replace y by gy in (2) and average over Haar measure on G, under which μ, S and d are invariant:

    (8)   c(x) d(x) φ_Q(x) = ∫_{∂K} L(x,y) d(y) φ_Q(y) dμ(y),
          L(x,y) = Re E_g[ conj(det g') 1{Re tr(g' Z) ≥ λ} ].

**L does not depend on Q.** The law ν of g' does not depend on x or y, and it is invariant under g' → Ug' for U in O(2) (𝔽 = R) or U(2) (𝔽 = C).

### 6.4 L ≥ 0

Fix g' with det g' ≠ 0 (other g' contribute nothing) and average over U first. Let g'Z = V Σ W be a singular value decomposition, Σ = diag(σ1, σ2), σ1 ≥ σ2 > 0, and substitute U' = W U V. Since det Z > 0, the phases of det g' and det(VW) agree and cancel:

    E_U[ conj(det Ug') 1{Re tr(Ug'Z) ≥ λ} ] = |det g'| β(Σ),     β(Σ) = E_U[ conj(det U) 1{Re tr(UΣ) ≥ λ} ].

So L = E_{g'}[ |det g'| β(Σ(g'Z)) ].

**𝔽 = R.** tr(UΣ) is (σ1+σ2) cos θ for rotations and (σ1−σ2) cos θ for reflections. With α(s) = arccos(λ/s)/π for s > λ and 0 for s ≤ λ,

    β = ½ [ α(σ1+σ2) − α(σ1−σ2) ] ≥ 0,     and β > 0 exactly when σ1+σ2 > λ.

**𝔽 = C.** Put s = σ1+σ2, δ = σ1−σ2, and U = e^{iθ} v with v in SU(2). Then tr(vΣ) = s Re v11 + iδ Im v11 =: ρ e^{iχ}, and v11 is uniformly distributed on the unit disc. The θ-average is e^{2iχ} sin(2 arccos(λ/ρ)) / (2π) for ρ > λ, and 0 otherwise. If δ > 0, the point ρe^{iχ} is uniform in the ellipse with semi-axes s and δ. For ρ < δ the χ-integral of e^{2iχ} is 0. For δ < ρ < s the admissible χ are |χ| ≤ γ(ρ) and their opposites, where 0 < γ < π/2 and sin²γ = δ²(s² − ρ²) / (ρ²(s² − δ²)); the integral is 2 sin 2γ. Therefore

    (9)   β = (1/(π² s δ)) ∫_{max(λ,δ)}^{s} ρ sin(2 arccos(λ/ρ)) sin 2γ(ρ) dρ ≥ 0,     and β > 0 exactly when s > λ.

If δ = 0 then χ is 0 or π, and again β ≥ 0, with β > 0 exactly when s > λ.

So L ≥ 0. **Moreover L(x,y) > 0 for y near x in Ω.** L depends on y only through its orbit, so we may take E_y = E_x. For y = x and g = 1 we have g' = I and Z = G_x^{1/2} S G_x^{1/2} > 0, with σ1 + σ2 = tr(G_x S(x)) = ⟨x, x\*⟩ = 1 > λ. This persists for (g, y) near (1, x).

### 6.5 The bound near rank one

**Claim.** Let x0 in ∂K have rank 1. There are a compact set V ⊂ Ω with μ(V) > 0 and c0 > 0 such that L(x,y) ≥ c0 d(x) for y in V and x in Ω close to x0.

*Proof.* Again take E_y = E_x. S is bounded, so if G_x and G_y are close to G_{x0} and g' is close to I, then Re tr(g'Z) is close to tr(G_x S(x)) = 1, uniformly. Set η = (1−λ)/4. There is r > 0 such that |G_x − G_{x0}| < r, |G_y − G_{x0}| < r and |g' − I| < r imply Re tr(g'Z) ≥ λ + 2η and |det g'| ≥ ½. Also ν{|g' − I| < r} > 0. Let V consist of the y in Ω with G_y in a small closed ball of positive definite matrices, within r of G_{x0}, that has non-empty interior relative to {G_y : y in ∂K}. Then d ≥ d_V > 0 on V. For such g' and y:

- σ1 + σ2 ≥ |tr(g'Z)| ≥ λ + 2η, and σ1 ≤ C;
- σ1 σ2 = |det g'| d(y) det S(x) d(x), which lies between ½ d_V κ² d(x) and C d(x), by the Lemma.

So c1 d(x) ≤ σ2 ≤ C1 d(x), and for x close to x0 also σ1 − σ2 ≥ λ + η. Then β ≥ c2 σ2:

- 𝔽 = R: α'(s) = λ / (π s √(s² − λ²)) is bounded below on [λ+η, 2C].
- 𝔽 = C: in (9) the interval (δ, s) has length 2σ2. On it ρ ≥ λ + η and s is bounded, so sin(2 arccos(λ/ρ)) is bounded below. On the part where (ρ² − δ²)/(s² − δ²) lies in [¼, ¾], which is a fixed fraction of the interval, sin²γ stays in a compact part of (0,1) because δ/ρ → 1. So sin 2γ is bounded below.

Now integrate L = E_{g'}[ |det g'| β ] over |g' − I| < r, using |det g'| ≥ ½. The remaining g' contribute at least 0 because β ≥ 0. ∎

### 6.6 Maximum principle

By the Lemma, 2κ ≤ φ_I = tr S ≤ 2Λ. For any Q let w = φ_Q / φ_I, a bounded, continuous, G-invariant function on Ω. Dividing (8) for Q by (8) for I,

    w(x) = ∫_Ω w dP_x,     dP_x = L(x,y) d(y) φ_I(y) dμ(y) / ( c(x) d(x) φ_I(x) ),     P_x(Ω) = 1.

Let m = sup_Ω w.

- **If m is attained at x in Ω,** then w = m on a neighbourhood of x, by 6.4. So {w = m} is open and closed in Ω, and its image in the connected space Ω/G is everything. Hence w is constant.
- **Otherwise** some x_j in Ω tend to a point x0 of rank 1 with w(x_j) → m (0 is not on ∂K, so there is no other boundary). By 6.5 and the upper bounds on c and φ_I, P_{x_j}(V) ≥ ε > 0; the factor d(x_j) cancels. Then m − w(x_j) ≥ ε (m − max_V w), so max_V w = m. So m is attained in Ω after all.

Hence φ_Q / φ_I is constant for every Hermitian Q. That means S(x) = τ(x) S0 with τ = tr S > 0 and a fixed S0, which is positive definite by the Lemma.

### 6.7 End

On Ω, x\* = τ(x) x S0. Let q(x) = tr(x S0 x^†), a positive definite quadratic form. For v tangent to ∂K at x, Dq(x)[v] = 2⟨x S0, v⟩ = 2⟨x\*, v⟩ / τ = 0. Since Ω is dense, Dq vanishes on all tangent vectors of the connected surface ∂K. So q is constant on ∂K and K is an ellipsoid. ∎

**Where k ≥ 2 is used.** For k = 1 there is no non-zero skew-symmetric A, so no field.

**The case n = 4.** Read the rows of x in R^{2×2} as the real and imaginary parts of z in C². Then SO(2) acts by z → e^{iθ}z, and diag(1, −1) acts by z → z̄. So Theorem A with k = 2 says: a body in C² invariant under the circle z → e^{iθ}z **and** under conjugation z → z̄ satisfies the conjecture. The argument does not treat circle symmetry alone, which remains open here.

## 7. The example has no hyperplane reflection

Here k ≥ 2, f(x) = φ(x^T x) = |x|⁴ + ¼ q_1(x)² + ½ q_2(x)², where q_i(x) = tr(x Q_i x^T), Q_1 = diag(1, −1) and Q_2 = [[0,1],[1,0]].

**Convexity.** For unit v, the Hessian of |x|⁴ in direction v is at least 4|x|², and that of q_i² is at least −4|x|². Since 4 − 1 − 2 = 1, the Hessian of f is at least |x|². So K0 = {f ≤ 1} is a smooth convex body with positive curvature.

**No reflection.** Suppose s is a linear reflection in a hyperplane with sK0 = K0. The compact group of linear symmetries of K0 preserves an inner product. It is O(k)-invariant, hence of the form ⟨x,y⟩ = tr(x Q y^T) with Q positive definite. So s is the orthogonal reflection in some v ≠ 0 for this product. Put ψ(w) = φ(w w^T) for w in R², a quartic form.

- *v of rank 2.* f is even in the direction v, so Df(x)[v] = 0 whenever ⟨x, v⟩ = 0. Take x = e w^T with |e| = 1. Then ⟨x, v⟩ = e^T v Q w and Df(x)[v] = e^T v ∇ψ(w). So e^T v ∇ψ(w) = 0 for all e orthogonal to vQw, that is, v∇ψ(w) is parallel to vQw. As v is injective, ∇ψ(w) is parallel to Qw, so ψ(w) = c (w^T Q w)². But for w = (cos θ, sin θ), ψ = 11/8 − (1/8) cos 4θ, while w^T Q w = α + β cos(2θ − δ) with α > |β|. The square has no cos(2θ − δ) term only if β = 0, and then it has no cos 4θ term. Contradiction.
- *v = a b^T of rank 1.* Take |a| = 1 and b^T Q b = 1, and b' ≠ 0 with b^T Q b' = 0, b'^T Q b' = 1. The reflections in gv, g in O(k), generate O(k) acting on {y b^T : y in R^k} and fixing its orthogonal complement {y b'^T}. So f(y_1 b^T + y_2 b'^T) depends only on |y_1| and |y_2|, and φ(|y_1|² b b^T + |y_2|² b' b'^T + (y_1 · y_2) H), with H = b b'^T + b' b^T ≠ 0, does not depend on y_1 · y_2. Comparing second-order terms gives φ(H) = 0 for the quadratic form φ, which is positive definite. Contradiction. ∎

## 8. Numerical checks (not part of the proofs)

Floating-point tests only; they prove nothing. For Theorem 1, the kernel was evaluated in random cases for several block sizes with no negative value in the final quadrature runs, and negative values for three blocks of size 1. For Theorems A and B, the algebraic identities behind (7) and (8) were checked at random points on bodies that are not homothetic to their floating bodies; the formulas for β were compared with Haar sampling; and (8) was compared with sampling on the ball. A few sampled comparisons differed by about two standard errors, read as sampling noise. There is no numerical test of homothety itself.

## 9. Status

- **Partial result.** The conjecture stays open for general convex bodies, including general centrally symmetric ones, in every dimension n ≥ 3.
- **Authorship.** AI-assisted work. The proofs were written by Claude Opus 5.6 (Anthropic). This text was assembled from those research notes by Claude Sonnet 5.6 (Anthropic).
- **Review.** Theorem 1 was reviewed by GPT 6.3 Astra (OpenAI), with the verdict "holds with repairs"; the repairs are merged here. Theorems A and B and the Example were reviewed by Gemini 4 Neon (Google) and passed, conditional on the cited regularity. Those were reviews of the research notes. Gemini 4 Neon then reviewed this assembled text: the merged proof of Theorem 1, the Proposition in 2.1 and the remarks in 2.2 and 2.3 passed, and section 6 was compared with the reviewed note. The regularity was first cited from [St]; it is now proved in the [companion note](symmetric-classes-regularity.md), which Gemini 4 Neon reviewed separately and passed with no repair, checking also that it supplies everything sections 3 to 6 use. After the reviews only the first line, the statements about where the regularity comes from (summary, sections 3 and 4) and this item were changed.
- **Not checked in Lean.**
- **No human expert has read it.** It is not peer reviewed.
- **No claim of novelty or priority.**

**Credit.** The question is due to Schütt and Werner [SW]. The strategy of comparing two solutions of one integral equation through a maximum principle for their ratio, and the trace-free flux identity, are Stancu's [St].

## References

- [ANRSY] M. A. Alfonseca, F. Nazarov, D. Ryabogin, A. Stancu, V. Yaskin, Two results on the homothety conjecture for convex bodies of flotation on the plane, Rev. Un. Mat. Argentina 69 (2026), 93–108.
- [FRSY] A. Fish, D. Ryabogin, W. R. Sun, V. Yaskin, On determination of convex bodies by their section functions, arXiv:2610.10229.
- [MR] M. Meyer, S. Reisner, A geometric property of the boundary of symmetric convex bodies and convexity of flotation surfaces, Geom. Dedicata 37 (1991), 327–337.
- [St] A. Stancu, The homothety conjecture for centrally symmetric bodies of revolution, arXiv:2612.31613v1, 18 December 2026.
- [St06] A. Stancu, The floating body problem, Bull. London Math. Soc. 38 (2006), 839–846.
- [St09] A. Stancu, Two volume product inequalities and their applications, Canad. Math. Bull. 52 (2009), 464–472.
- [SW] C. Schütt, E. Werner, Homothetic floating bodies, Geom. Dedicata 49 (1994), 335–348.
- [VV] A. Vázquez Velasco, All-scale rigidity for homothetic floating bodies with orthogonal block symmetry, proposed proof, [public repository](<https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/projects/convex-floating-body-rigidity/BLOCKS.md>), December 2026. No longer online on 28 December 2026.
- [WY] E. Werner, D. Ye, On the homothety conjecture, Indiana Univ. Math. J. 60 (2011), 1–20; arXiv:0911.0642.

[SW], [St06] and [St09] are cited as described in [WY] and [St]; their originals were not opened.
