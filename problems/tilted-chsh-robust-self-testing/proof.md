# Proof: K − s_α W − μ_α·1 ≥ 0 for all α∈[0,2), a,b∈[0,π/2] (computer-assisted)

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed. The operator inequality is also proved in Lean, with a different computation: see [lean/](lean/README.md). Novelty and priority are not established.

Source and notation: arXiv:1902.00870v4, Sec. IV and App. "Robust self-testing of two-qubit states". T = K − sW − (1−sq)·1, q=√(8+2α²).
By the paper's symmetry T(π/2−a,b) = U T(a,b) U†, U=(X+Z)/√2⊗X, take a∈[0,π/4]. The conjecture follows from T≥0 by the paper's Sec. III
(projective dilation, Jordan blocks, 1x1 blocks paired, channels covariant and block-preserving) [CITED].

**1. Exact algebra** [PROVED; symbolic check in audit.txt]. Put v=sin²b, v*=sin²b*=(4−α²)/8, m=sin²2a.
- W² = 4+α² + 4α cos b·1⊗X + 4α cos2a sin b·1⊗Z + 4 sin2a sin2b·Y⊗Y. The last three anticommute, so W² has eigenvalues 4+α²±4R,
  R² = α²cos²b+α²cos²2a sin²b+sin²2a sin²2b. (Y⊗1)W(Y⊗1)=−W, so spec W = {±λ1,±λ2}, λ1²+λ2²=q². Cayley–Hamilton: adj(q−W)=W²(W+q).
- det(q−W) = (4+α²)²−16R² = 64[m(v−v*)²+(1−m)v*²] ≥ 0. Hence W ≤ q.
- With G=1−K (0≤G≤1), T = s(q−W)−G. Define F = det T/s³ =
  64·s·v*²·[m(v/v*−1)²+1−m] − tr(W²(q+W)G) + σS₂ − σ² tr((q−W)adj G) + σ³det G, σ=1/s, S₂≥0 the mixed second-order coefficient.
- α=2cosγ, γ∈(0,π/2]: sin b*=sinγ/√2, s·v*²=(q+2+α)(3q−2sinγ−2√2cosγ)cos⁴(γ/2)/(16q), σ=16q(1−cosγ)²/((q+2+α)(3q−…)). All bounded and
  smooth down to γ=0 (α=2). This removes the divergence that stopped the grid argument.

**2. Zeros of F and why gradients vanish there** [PROVED].
- P1: a=π/4,b=b*. There K=Φ_α and tr(WΦ_α)=αc+2cos b*+2S sin b*=q=λmax, so the pure state Φ_α is a null vector ψ of T.
- P2: a=0,b=π/2. ψ=|+,0>: <ψ|T|ψ> = s[α(1−cos a)+2(1−cos a cos y)], y=π/2−b, since 1/4+(c+S)/(4√2) = 1−s(q−2−α) identically.
  Only W contributes to the a,y dependence: near P2 (a≤π/4, b≥b*) Alice's channel dephases with X⊗1 and Bob's with 1⊗Z, and |+,0> is an
  eigenstate of both. The channels are self-dual and leave |+,0><+,0| fixed, so <ψ|K(a,b)|ψ> = <ψ|Φ_α|ψ> = 1/4+(c+S)/(4√2) is constant.
  Hence <ψ|dK|ψ>=0, although dK itself is not 0 there.
- At a zero, dF = tr(adj T·dT)/s³ with adj T ∝ |ψ><ψ| (or 0). At P2 <ψ|T|ψ> is quadratic. At P1 ∇<ψ|W|ψ>=∇λ1=0 (interior maximum) and
  the derivatives of K in the angles a, b at fixed α are 0 because g'(π/4)=0. F≡0 along the curve too, so the full 3-variable gradient vanishes, in every chart.
- Extra, double zeros exist only at α=0: P2 and P3 (a=b=0).

**3. Charts covering a∈[0,π/4], b∈[0,π/2], γ∈(0,π/2]** (ffun.py)
| chart | region | coordinates |
|---|---|---|
| I | b≤b* | a, y=b/b*, γ |
| IIA | b≥b*, γ≥0.5 | a, y=(π/2−b)/(π/2−b*), γ |
| IIB | γ≤0.5, b≥0.7 | n=sin2a·v/v*, e=π/2−b, γ |
| IICa | b*≤b≤0.7, z=sin b*/sin b≥0.5 | a, z, b |
| IICn | b≤0.7, z≤0.5 | n, z, b |
For n≥3, use G≤1, tr(W²(q+W))=2q³, S₂≥0, det G≥0, adj G≤1, and [..]=1+n²(1−2v*/v): F ≥ 64sv*²(1+9(1−2v*/v))−2q³−4qσ² > 0 (run_tail.py).

**4. What the computer proves** [PROVED by outward-rounded interval arithmetic; ivjet.py]
- (F) F>0 on each chart minus patches: mean-value/natural enclosures, branch and bound.
- (H) On patches around P1 and P2 the interval Hessian of F in the two transversal coordinates is positive definite. With F=0, ∇F=0 at the
  centre, Taylor gives F>0 off the curve. Patches are convex and contain the centre. (P1 patches, one on each side of the break in Bob's piecewise angle map, b≤b* and b≥b*; P2 patch n,e≤0.3, γ≤1.2.)
- (S) Near P2 and P3 for γ≥1.2, including the double zeros at α=0: with (a,d)=r(cosφ,sinφ), r≤0.3, the Schur complement of the 2x2 low block,
  divided by r², is positive definite and the high block is positive definite, so T>0 for r>0 (schur.py). Low-block constants D≥0 enter as
  D/r²≥D/r0²: P2: 0 and 2cosγ(2s−1/(4√(1+cos²γ))); P3: [c+(1−S)/√2]/4 and (1−S)/(4√2)+cosγ(4s−(2+√2)/(4√(1+cos²γ))).
  In the code the term (1−S)/(4√2)≥0 of P3's second constant (the −− diagonal, D2) is dropped, which only weakens the bound; P3's first
  constant (the ++ diagonal, D1) is used in full.

**5. Conclusion.** For α∈(0,2) the parameter set minus the two curves P1,P2 is connected (curves removed from a 3-dimensional box), det T≠0 on it,
and T>0 at a point of it (by S). An eigenvalue cannot change sign without det T=0, so T>0 there; by continuity T≥0 on the curves and at α=0. ∎

Assumptions: IEEE-754 double + − × ÷ √ correctly rounded; numpy/python execute them so. No library sin/cos is trusted (own Taylor enclosures;
arcsin guesses are verified by the rigorous sine).
Reproduce: `python run_shard.py F|H chart k` for all shards in plan_boxes.py (G, GH), `run_schur.py`, `run_tail.py`, then `check_logs.py`, `audit.py`.
