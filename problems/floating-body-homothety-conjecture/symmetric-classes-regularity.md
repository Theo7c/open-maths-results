# Regularity of a centrally symmetric body homothetic to its floating body

*Work in progress, 26 December 2026. Companion to [symmetric-classes.md](symmetric-classes.md), which uses Theorem R below. AI-written and **paper-reviewed by AI, not Lean-verified.** Not read by a human expert, no claim of novelty. See the [provenance](PROVENANCE.md#symmetric-classes-note).*

Here |K| is volume and K_t is the floating body, as defined in the companion note. Labels: **[proved]** = full proof here; **[cited]** = textbook fact.

**Theorem R [proved].** Let n ≥ 2, let K = −K be a convex body in R^n, let 0 < t0 < |K|/2 and suppose K_{t0} is homothetic to K. Then K_{t0} = λK with 0 < λ < 1, and

- (a) K is strictly convex; for each unit u the hyperplane cutting volume t0 with normal u is {x·u = λh(u)}, and the centroid of its section is λX(u), where X(u) is the unique point of K with X(u)·u = h(u);
- (b) ∂K is C², with all principal curvatures in (0, C] for some finite C; in particular its Gauss curvature is positive;
- (c) F = ½‖·‖_K² is C² off 0 with D²F positive definite there.

**Credit.** The line of proof is that of [St, section 2]: the cap moment H_t, the comparison of caps of two volumes through sectional inertia, the splitting K_t = L + cB, and the bootstrap. Part (a) is due to Meyer and Reisner [MR, Theorem 3(a),(b),(d)]; Stancu also points to an independent proof by K. Ball. The inequality in Step 3 is Hadwiger's; [St] cites it. The proof of it given here, and the details of Step 7, are written out by us. We do not claim they are new.

**Textbook facts used [cited].** Dominated convergence; the implicit function theorem; the Brunn–Minkowski inequality for compact sets; a convex, positively homogeneous finite function is the support function of a unique non-empty compact convex set; where a support function is differentiable, its gradient is the unique contact point; a differentiable convex function is C¹; the metric projection onto a closed convex set is 1-Lipschitz.

**Notation.** B is the unit ball and h the support function of K. As K = −K, 0 ∈ int K. For p ≠ 0 and |s| < h(p) let V(p,s) be the volume of K ∩ {x·p ≥ s}. In s it is continuous and strictly decreasing, V(p,0) = |K|/2, and V(p,s) → 0 as s → h(p). So for 0 < t < |K|/2 there is a unique a(t,p) in (0, h(p)) with V(p, a(t,p)) = t. It satisfies a(t,rp) = r a(t,p) for r > 0, and K_t is the intersection of the half-spaces {x·u ≤ a(t,u)}, |u| = 1. Put a(t,0) = 0. Let

    Q(t,p) = K ∩ {x·p ≥ a(t,p)},   S(t,p) = K ∩ {x·p = a(t,p)},

let A(t,p) > 0 be the (n−1)-volume of S(t,p) and m(t,p) its centroid.

Clearly K_t = −K_t. So if K_{t0} = z + λK with λ > 0, then z = 0, and since K_{t0} ⊂ {x·u ≤ a(t0,u)} with a(t0,u) < h(u), we get λ < 1.

### Step 1. First variations [proved; as in St, Prop. 1 and Cor. 1]

*For f ∈ C(K), V_f(p,s) = ∫_{K ∩ {x·p ≥ s}} f dx is C¹ on {p ≠ 0, |s| < h(p)}, and*

    (R1)   DV_f(p,s)[q,σ] = (1/|p|) ∫_{K ∩ {x·p = s}} f(x) (x·q − σ) dS(x).

*The integrals of f over K ∩ {x·p = s} are continuous in (p,s).*

*Proof.* Let e = p/|p|, write x = y + ze with y ⊥ e, and let f~ be f extended by 0. For small ε the half-space x·(p+εq) ≥ s+εσ is z ≥ ζ_ε(y) = (s + ε(σ − y·q)) / (|p| + ε e·q). With x0(y) = y + (s/|p|)e,

    (ζ_ε(y) − ζ_0)/ε = (σ − x0(y)·q) / (|p| + ε e·q).

So (V_f(p+εq, s+εσ) − V_f(p,s))/ε = −∫ (1/ε) ∫_{ζ_0}^{ζ_ε(y)} f~(y+ze) dz dy, the outer integral being over the projection of K to e^⊥. The hyperplane meets int K, so it meets ∂K in the relative boundary of the section, a null set. For all other y, f~ is continuous at x0(y) and the inner term tends to f~(x0(y))(σ − x0(y)·q)/|p|. It is bounded uniformly in y and ε. Dominated convergence gives (R1) for directional derivatives.

For (p',s') near (p,s) the section integral of f is ∫ f~(y + ((s' − y·p')/(e·p'))e) |p'|/(e·p') dy. Its integrand is bounded, supported in a fixed ball, and converges for almost every y as (p',s') → (p,s). So section integrals are continuous. Applied also to x_i f, this shows that the partial derivatives in (R1) are continuous, so V_f is C¹. ∎

With f = 1: ∂_sV = −A/|p| < 0 and ∇_pV = (A/|p|) m at s = a(t,p). By the implicit function theorem **a is C¹ in (t,p), p ≠ 0**, and

    (R2)   ∇_p a = m,    ∂_t a = −|p|/A.

### Step 2. The cap moment [proved; as in St, Lemma 2]

Let H_t(p) = ∫_{Q(t,p)} x·p dx for p ≠ 0, and H_t(0) = 0. It is positively homogeneous of degree 1 and continuous.

*H_t is C² off 0, ∂_tH_t(p) = a(t,p), and*

    (R3)   D²H_t(p)[v,w] = (1/|p|) ∫_S ((x−m)·v)((x−m)·w) dS,     S = S(t,p), m = m(t,p).

*Proof.* By (R1) and (R2), ∂_tH_t = −(∂_ta/|p|) ∫_S x·p dS = (1/A)·aA = a. Next, x·p = a on S, so

    DH_t(p)[v] = ∫_Q x·v dx + (a/|p|) ∫_S (x·v − m·v) dS = ∫_Q x·v dx.

Differentiate again, by (R1) with f(x) = x·v: D²H_t(p)[v,w] = (1/|p|) ∫_S (x·v)((x−m)·w) dS. Here x·v may be replaced by (x−m)·v because ∫_S (x−m) dS = 0. Continuity in p follows from Step 1. ∎

Since x − m ⊥ p on S, D²H_t(p)p = 0. For a convex body D in R^d and a unit vector v put

    I_v(D) = ∫_D ((x − centroid)·v)² dx = min_b ∫_D (x·v − b)² dx.

For unit u write D_s = (K ∩ {x·u = s}) − su, a convex body in u^⊥ for |s| < h(u). Then (R3) says, for unit v ⊥ u and p = |p|u,

    (R4)   D²H_t(p)[v,v] = I_v(D_{a(t,u)}) / |p|.

By the min formula, D ⊂ D' implies I_v(D) ≤ I_v(D'), strictly if D ⊂ int D' (use the minimiser b of D').

### Step 3. Hadwiger's inequality [proved, from Brunn–Minkowski]

*For convex bodies D_0, D_1 in R^d, 0 < η < 1 and q = 1/(d+2):*

    (R5)   I_v((1−η)D_0 + ηD_1)^q ≥ (1−η) I_v(D_0)^q + η I_v(D_1)^q.

*Proof.* For a convex body D and real b let

    E^±(D,b) = { (x,y) ∈ R^d × R² : x ∈ D, |y| ≤ ±(x·v − b) },   J^±(D,b) = ∫_{D, ±(x·v−b) ≥ 0} (x·v − b)² dx.

E^± is compact, with (d+2)-volume πJ^±. If b = (1−η)b_0 + ηb_1 and D = (1−η)D_0 + ηD_1, then (1−η)E^±(D_0,b_0) + ηE^±(D_1,b_1) ⊂ E^±(D,b), by the triangle inequality for |y|. When the sets are non-empty, Brunn–Minkowski in R^{d+2} gives

    (*)   J^±(D,b)^q ≥ (1−η) J^±(D_0,b_0)^q + η J^±(D_1,b_1)^q.

Choice of b_0, b_1: on the open interval of values of x·v on D_i, the ratio J^+(D_i,·)/J^−(D_i,·) is continuous and strictly decreasing from ∞ to 0. So for each r > 0 there is a unique b_i(r) with ratio r. It is continuous in r and runs through the whole open interval. Hence (1−η)b_0(r) + ηb_1(r) runs through the open interval of values of x·v on D, and for some r it equals b := centroid(D)·v. Fix this r.

Let J_i = J^+(D_i,b_i) + J^−(D_i,b_i) ≥ I_v(D_i). Then J^+(D_i,b_i) = rJ_i/(1+r) and J^−(D_i,b_i) = J_i/(1+r). Raise (*) to the power 1/q and add the two signs. The factors r/(1+r) and 1/(1+r) add to 1:

    I_v(D) = J^+(D,b) + J^−(D,b) ≥ ( (1−η)J_0^q + ηJ_1^q )^{1/q} ≥ ( (1−η)I_v(D_0)^q + ηI_v(D_1)^q )^{1/q}. ∎

**Consequence.** For orthonormal u, v put g(s) = g_{u,v}(s) = I_v(D_s)^{1/(n+1)}, |s| < h(u). By convexity of K, (1−η)D_s + ηD_r ⊂ D_{(1−η)s+ηr}. So (R5) with d = n−1 and monotonicity show that **g is concave**. Since D_{−s} = −D_s, g is even, hence non-increasing on [0,h(u)). If K is strictly convex and s ≠ r, every point of the left side comes from an interior point of a segment joining two different points of K, so it comes from a point of int K. The left side is compact, hence contained in the relative interior of the right side, and **g is strictly concave**.

### Step 4. Part (a) [proved; as in St, 2.3; result of Meyer–Reisner]

Let 0 < t1 < t2 < |K|/2 and G = H_{t2} − H_{t1}. Then 0 < a(t2,u) < a(t1,u), so (R4) and the monotonicity of g give D²G(p)[v,v] ≥ 0 for v ⊥ p. With D²G(p)p = 0 this gives D²G(p) ≥ 0 for all p ≠ 0. So G is convex on every segment avoiding 0. If a segment contains 0, translate it by εv, v a unit vector orthogonal to it, and let ε → 0. So G is convex on R^n.

Now (H_{t+ε} − H_t)/ε → a(t,·) pointwise as ε ↓ 0. So **a(t,·) is convex**. It is positively homogeneous, hence a support function, and by the half-space description of K_t it is the support function of K_t. By (R2) it is differentiable off 0 with gradient m(t,p). So the only point of K_t on {x·u = a(t,u)} is m(t,u). Every support hyperplane of K_t thus touches it in one point, and K_t is strictly convex.

For t = t0, K_{t0} = λK gives a(t0,·) = λh and m(t0,u) = λX(u), and K is strictly convex. This is (a). ∎

### Step 5. Uniform lower bound for the radii of curvature [proved; as in St, 2.3]

*There is c > 0 such that a(t0,·) − c|·| is convex.*

*Proof.* K is strictly convex, so every g_{u,v} is strictly concave. Choose s0 with 0 < s0 < min_u a(t0,u). By Step 1, I_v(D_s) = ∫ (x·v)² dS − A(m·v)² is continuous in (u,v,s). So g_{u,v}(0) − g_{u,v}(s0), which is positive by evenness and strict concavity, has a minimum γ > 0 over the compact set of orthonormal pairs. By concavity, for s0 ≤ s' < s < h(u),

    g_{u,v}(s') − g_{u,v}(s) ≥ (γ/s0)(s − s').

Choose ε0 > 0 with t0 + ε0 < |K|/2 and a(t0+ε0,u) > s0 for all u. On the compact family of sections S(r,u), t0 ≤ r ≤ t0+ε0, we have A ≤ A_max and g_{u,v} ≥ β > 0. For 0 < ε ≤ ε0 let s = a(t0,u) and s' = a(t0+ε,u). By (R2), s − s' ≥ ε/A_max. As X^{n+1} − Y^{n+1} ≥ (n+1)β^n (X−Y) for X ≥ Y ≥ β,

    I_v(D_{s'}) − I_v(D_s) ≥ cε,     c = (n+1) β^n γ / (s0 A_max).

The Hessian of |·| at p is 1/|p| on unit vectors v ⊥ p, and it kills p. So by (R4), (H_{t0+ε} − H_{t0})/ε − c|·| has non-negative Hessian off 0, and it is convex as in Step 4. Let ε ↓ 0. ∎

### Step 6. ∂K is C¹ [proved; as in St, 2.3]

By Step 5, a(t0,·) − c|·| = h_L for a compact convex L, so K_{t0} = L + cB. Let x ∈ ∂K_{t0} have outer unit normal u, and write x = l + cb with l ∈ L, b ∈ B. Then x·u = h_L(u) + c forces l·u = h_L(u) and b = u. So l = x − cu is the point of L nearest to x, and u = (x − π_L(x))/c. Hence the outer unit normal at x is unique and Lipschitz in x. A convex body with a unique normal at every boundary point has a C¹ boundary. So ∂K_{t0}, and with it ∂K = λ^{-1}∂K_{t0}, is C¹. ∎

### Step 7. ∂K is C² with positive curvature [proved; one round of the bootstrap in St, 2.3]

*V is C².* By (R1) with f = 1, the first derivatives of V are −A/|p| and (1/|p|)∫ x dS. So it is enough that A and ∫ x dS are C¹ functions of (p,s). Since ∂K is C¹, the gauge ‖·‖_K is C¹ off 0. Fix (p0,s0) with |s0| < h(p0), and z0 ∈ int K with z0·p0 = s0. For (p,s) near (p0,s0) let

    z = z(p,s) = z0 + ((s − z0·p)/|p|²) p ∈ int K,    z·p = s,

and let R_p : p0^⊥ → p^⊥ be linear isometries depending smoothly on p (Gram–Schmidt). For ω in the unit sphere Σ of p0^⊥, the function r → ‖z + rR_pω‖_K is convex, is less than 1 at r = 0, and equals 1 at exactly one r = ρ(ω,p,s) > 0. Its derivative there is at least (1 − ‖z‖_K)/ρ > 0. By the implicit function theorem ρ is C¹ in (ω,p,s). In polar coordinates,

    A = ∫_Σ ρ^{n−1}/(n−1) dω,     ∫ x dS = ∫_Σ ( zρ^{n−1}/(n−1) + R_pω ρ^n/n ) dω,

which are C¹ in (p,s). (For n = 2, Σ is two points.) So V ∈ C².

*h is C².* V(p, a(t0,p)) = t0 and ∂_sV < 0, so a(t0,·) is C² off 0, and so is h = a(t0,·)/λ. By Step 5, D²h(u)[v,v] ≥ (c/λ)|v|² for |u| = 1 and v ⊥ u.

*∂K is C².* The map X = ∇h : S^{n−1} → ∂K is C¹, and it is onto. It is injective because normals are unique (Step 6). Its differential at u is D²h(u) restricted to u^⊥, a symmetric map of u^⊥ to itself with all eigenvalues ≥ c/λ. So X is a C¹ immersion and a homeomorphism onto ∂K, and the inverse N = X^{-1}, the Gauss map, is C¹ on the C¹ hypersurface ∂K. Locally ∂K is the graph of a C¹ function ψ whose first derivatives are quotients −N_i/N_n of components of the normal at the graph point. These are C¹, so ψ is C². The principal curvatures are the inverses of the eigenvalues of D²h(u) on u^⊥. They are positive because D²h(u) is finite, and at most λ/c. This is (b). ∎

### Step 8. The gauge [proved, standard]

∂K is a compact C² hypersurface, and rays from 0 cross it transversally because x·N(x) = h(N(x)) > 0. So ‖·‖_K is C² off 0, by the implicit function theorem. By 0-homogeneity of D²F it is enough to check positivity at x ∈ ∂K, where ∇‖·‖_K = N/h(N) and D²‖·‖_K(x)x = 0. For v tangent at x take a C² curve γ in ∂K with γ(0) = x and γ'(0) = v. Differentiating ‖γ‖_K = 1 twice gives D²‖·‖_K[v,v] = −γ''(0)·N/h(N) = II(v,v)/h(N), where II is the second fundamental form, positive definite by (b). Hence for w = αx + v

    D²F(x)[w,w] = α² + II(v,v)/h(N) > 0   if w ≠ 0.

This is (c), and Theorem R is proved. ∎

**Remark (not needed).** [proved] The same round with C^k in place of C¹ gives C^{k+1}, for every k ≥ 1. So ∂K is C^∞, as stated in [St].

## References

- [MR] M. Meyer, S. Reisner, A geometric property of the boundary of symmetric convex bodies and convexity of flotation surfaces, Geom. Dedicata 37 (1991), 327–337. Cited for credit.
- [St] A. Stancu, The homothety conjecture for centrally symmetric bodies of revolution, arXiv:2612.31613v1, 18 December 2026. Cited for credit: the line of proof is that of its section 2.
- Hadwiger's inequality (Step 3) is credited as in [St, Lemma 3]; Hadwiger's paper was not opened.
