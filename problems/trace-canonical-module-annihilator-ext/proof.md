# When does tr ω = ann Ext hold? (Dao-Kobayashi-Takahashi Question 2.16)

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed. Lean proves both negative answers in general, Theorems A, B and C, Corollary B1, the stated answers for examples E1 to E6 in explicit ring models, the low-dimensional results and the sharpness of the first two bounds. That these models are the rings named here, and that the definition of a canonical module used in Lean agrees with the usual one, is checked in writing, not in Lean. ([details](lean/README.md)). The computations section is not covered. Novelty and priority are not established.

Conventions (as in the source, Section 2): rings commutative noetherian, modules finitely generated. R is CM local, d = dim R,
ω canonical, NG(R) = {p : R_p not Gorenstein} = V(tr ω), h = codim NG(R) = least height of a prime in NG(R)
(R non-Gorenstein from now on. If R is Gorenstein, (1) is yes with M = R. In (2) the non-Gorenstein locus is then empty and h has no finite value; separately, the trace is the unit ideal and Tr ω is projective, so every positive-degree Ext with it vanishes and the annihilator is R.) Tr = Auslander transpose,
Ω = syzygy, \underline{End} = End modulo maps through free modules, X† = Hom(X,ω). "DKT" = arXiv:2005.02263v2.

Used from DKT (CITED, read in the .tex): Thm 2.3: tr ω = ann \underline{End}(ω) = ann Ext^{d+1}(mod R,R) (the intersection over ALL modules);
Lemma 2.10: ann N = ann Ext^d(N,ω) for N of finite length; Prop 2.11: tr ω = ann Ext^{d+1}(Tr ω,R) if R is Gorenstein on the
punctured spectrum; Lemma 2.14: Ext^i(Tr ω,R)=0 for 1<=i<=h. Also \underline{Hom}(X,Y) = Tor_1(Tr X,Y) (Yoshino, Lemma 3.9).

For j>=1 put 𝔞_j(R) = ann_R \underline{End}_R(Ω^{j-1}ω). It commutes with localisation (f.g. modules), 𝔞_1 = tr ω, and
tr ω ⊆ 𝔞_j (if a·1_ω factors through a free module then so does a·1 on Ω^{j-1}ω).

## Theorem A (PROVED). R CM local of dimension c, j>=1, Y = Ω^{j-1}ω.
(i) 𝔞_j(R)·Ext^{c+j}(N,R) = 0 for every f.g. N.
(ii) If a ∉ 𝔞_j(R), some N of finite length has a·Ext^{c+j}(N,R) ≠ 0.

Proof. (i) Dualise 0→Y→F_{j-2}→…→F_0→ω→0 (all MCM) into ω: 0→R→ω^{b_0}→…→ω^{b_{j-2}}→Y†→0 is exact. Ext^{>c}(N,ω)=0, so
Ext^{c+j}(N,R) ≅ Ext^{c+1}(N,Y†). If a·1_Y factors through a free module, a·1_{Y†} factors through some ω^n, so a kills Ext^{c+1}(N,Y†).
(ii) Let L = Tr Y. Then a does not kill \underline{End}(Y) = Tor_1(L,Y); pick u with au ≠ 0. The kernel of Tor_1(L,Y)→Tor_1(L/m^kL,Y)
is the image of Tor_1(m^kL,Y), which by Artin-Rees lies in m^{k-k0}Tor_1(L,Y). By Krull, au survives for k large. Put N = L/m^kL,
so a·Tor_j(N,ω) = a·Tor_1(N,Y) ≠ 0. As R = RHom(ω,ω), RHom(N,R) = RHom(N⊗^L ω,ω). All Tor_q(N,ω) have finite length, so
Ext^p(Tor_q(N,ω),ω)=0 for p ≠ c and Ext^{c+j}(N,R) ≅ Ext^c(Tor_j(N,ω),ω). By Lemma 2.10 it has the same annihilator as Tor_j(N,ω). ∎

## Theorem B (PROVED): a criterion for Question 2.16(1).
Some M has tr ω = ann Ext^{d+1}_R(M,R)  ⇔  for every p ∈ Ass(R/tr ω),  tr ω_p = ann \underline{End}_{R_p}(Ω^{d-ht p} ω_p).
(In that case the equality holds at every prime p.)

Proof. Let I = tr ω and j(p) = d+1-ht p >= 1. (⇒) Localise at p: I_p = ann Ext^{ht p + j(p)}(M_p,R_p) ⊇ 𝔞_{j(p)}(R_p) ⊇ I_p by A(i).
(⇐) For p ∈ Ass(R/I) let V = H^0_{pR_p}(R_p/I_p), nonzero of finite length. The ideals J_N = ann Ext^{d+1}_{R_p}(N,R_p), N f.g., contain I_p,
are closed under finite intersection (direct sums) and have total intersection 𝔞_{j(p)}(R_p) = I_p by A. Since V has finite length, one
N has (J_N/I_p) ∩ V = 0. Choose f.g. M^p over R with (M^p)_p ≅ N and let M = ⊕_{p∈Ass(R/I)} M^p, J = ann Ext^{d+1}(M,R) ⊇ I.
If J ≠ I, take q ∈ Ass(J/I) ⊆ Ass(R/I): (J/I)_q meets H^0_{qR_q}(R_q/I_q) nontrivially, but J_q ⊆ J_N for the N chosen at q. Contradiction. ∎

Remark. This is why the question is subtle: DKT Thm 2.3 gives equality for the intersection over ALL M; infinite intersections do not localise.

Corollary B1 (PROVED). (1) holds if R_p is nearly Gorenstein (tr ω_p ⊇ pR_p) for all p ∈ Ass(R/tr ω), p ≠ m; in particular if tr ω is a radical ideal.
Proof. At p = m the condition is 𝔞_1 = tr ω. At other p, pR_p = tr ω_p ⊆ 𝔞_{j}(R_p), and 𝔞_j(R_p) ≠ R_p: otherwise Ω^{j-1}ω_p is free, ω_p
has finite projective dimension, being MCM it is free, and R_p is Gorenstein. ∎

## Theorem C (PROVED): a criterion for Question 2.16(2).
Ext^{h+1}(Tr ω,R) has all associated primes of height h, and its annihilator is the intersection of the height-h primary components of tr ω.
Hence (2) holds ⇔ every associated prime of R/tr ω has height h (tr ω is height-unmixed).

Proof. E = Ext^{h+1}(Tr ω,R) is supported in NG(R), so its associated primes have height >= h. Dualising a resolution of Tr ω built on a
presentation P_1→P_0→ω→0 gives a complex P_1→P_0→G_2→G_3→… of free modules, coker(P_1→P_0)=ω, whose cohomology at P_0, G_2, G_3,… is
Ext^1, Ext^2, Ext^3,… of (Tr ω,R). If h=0, E = ker(ω→ω**) ⊆ ω has only associated primes of height 0. Let h>=1. By Lemma 2.14,
0→ω→G_2→…→G_h→B→0 is exact (h-1 free modules; B=ω if h=1) and E = Z/B, Z = ker(G_{h+1}→G_{h+2}). If ht p = c > h then
depth B_p >= c-(h-1) >= 2 and depth Z_p >= 1, so depth E_p >= 1 and p ∉ Ass E. So Ass E, and Ass(R/ann E) ⊆ Ass E, lie in height h.
For p ∈ NG(R) of height h, R_p is Gorenstein on its punctured spectrum, so (ann E)_p = tr ω_p (Prop 2.11). ∎
(DKT Remark 2.17(2) already has the agreement at height-h primes; the added point is that Ext^{h+1} has no other associated primes.)

## Examples (k any field)
E1 (PROVED). R = k[[x,y,z]]/(y²,x²y,x³z), d=1: (2) NO, (1) yes. The three generators are the 2-minors of rows (y,0),(xz,y),(0,x²), the ideal
has height 2, so R is CM (Hilbert-Burch), ω = <e1,e2 | y e1, xz e1+y e2, x² e2>. A map ω→R is (a,b) with a ∈ 0:y=(y,x²), b ∈ 0:x²=(y,xz),
xza+yb=0; so tr ω ⊆ (y,x²,xz). The maps (y,−xz), (x²,0), (0,y) are allowed
(xz·y−y·xz=0; x³z=0; y²=0), and their values generate (y,x²,xz). So tr ω = (y,x²,xz) = (x,y)∩(y,x²,z), associated primes (x,y) and m, h=0. By C, (2) fails:
ann Ext^1(Tr ω,R) = (x,y). By B1 (at (x,y), tr ω = (x,y) locally) (1) holds.
E2 (PROVED). R = k[[x,y,z]]/(x,y)^3, d=1: (1) NO, (2) yes. A = K[x,y]/(x,y)^3, n=(x,y), K=k((z)), p=(x,y). ω_A = coker of the linear 4→3
transposed Hilbert-Burch matrix over S=K[x,y], whose kernel S(−3) starts in coefficient degree 3. So a vector of A^4 maps to 0 in A^3
exactly when all its entries lie in n², and Ωω_A, the image of A^4 → A^3, is ≅ (A/n²)^4 (length 12 = 18 − 6). For a ∈ n,
a·1 on A/n² factors A/n² --a--> A → A/n² (n²a=0). So 𝔞_2(A) = n ≠ n² = tr ω_A (tr ω: DKT Remark 2.17(3)). B fails at p. tr ω is p-primary and ht p = 0 = h, so C gives (2).
   In other words n·Ext²_A(N,A) = 0 for every f.g. N.
E3 (PROVED), a 2-dimensional DOMAIN with (1) NO, (2) yes: R = B[[z]], B = k[[t^5,t^6,t^13,t^14]]. H = {0,5,6,10,11,…}, ω_B = (1,t,t²),
B:ω = t^{10}k[[t]], tr ω_B = t^{10}k[[t]]. No m lies in H∩(2+H) but not 1+H, so Ωω_B ≅ Y⊕Y, Y = H∩(1+H) = (t^6,t^13,t^14,t^15). t^{-1}Y ⊆ B, so
t^5 = t^{-1}·t^6 and all of m_B lie in tr Y; End(Y) is an overring in the fraction field and maps through free modules are Y·(B:Y) = tr Y,
an ideal of End(Y), so 𝔞_2(B) = tr Y. It is proper, as Y is not free. So
𝔞_2(B) = m_B ≠ tr ω_B. With p = m_B R (height 1, d=2; B→R_p flat with field fibre, so ω, Ω and traces base change) B fails:
m_B·Ext³_R(M,R)_p = 0 for every M. R/tr ω = (B/t^{10}k[[t]])[[z]] is CM, so tr ω is unmixed.
E4 (PROVED; COMPUTED toric_q2.py), a 2-dimensional DOMAIN with (2) NO, (1) yes: R = k[[z,w,x,y]]/(x²-yzw, xy-z³w, y²-xz²) = k[[s³,t³,s⁴t²,s⁵t]].
It is free over k[[z,w]] on 1,x,y. ω ≅ the fractional ideal with generators of degree (0,0),(-1,1); tr ω = (x,y,z²,zw) = (x,y,z)∩(x,y,z²,w): z is a
socle element of R/tr ω, h=1. C: (2) fails. At p=(x,y,z), tr ω_p = p_p, so B1 gives (1).
E5 (PROVED), NORMAL domain, d=5, (2) NO, (1) yes: completion, at the homogeneous maximal ideal, of the normal semigroup ring A⊗B (it stays a normal domain), A = k[x1,x2]^{(3)}, B = k[y1,y2,y3]^{(2)}; tr ω_A = m_A, tr ω_B = m_B
(ω·ω^{-1} = (x)(x)² and (y)(y)). ω_{A⊗B}=ω_A⊗ω_B and Hom splits, so tr ω = m_A·m_B = m_A R ∩ m_B R, primes of heights 2 and 3: radical, not height-unmixed.
E6 (PROVED), NORMAL domain, d=6, (1) NO: R = D[[u]], D = k[[X_{2x4}]]/I_2. Grade P=k[s,t,y1..y4] by deg s=t=1, y=-1, and let M_a be the completion of the weight-a part of P at the ideal of matrix entries (do the polynomial calculations first, then complete the finite modules and exact sequences); D=M_0 is the completion of the weight-zero part, ω=M_2,
tr ω = M_2M_{-2} = m². The syzygies of (s²,st,t²) over P are free on (t,−s,0) and (0,t,−s); their weight-0 part gives Ωω = M_{-1}², with End(M_{-1})=D and tr M_{-1} = M_1M_{-1} = m. So 𝔞_2(D)=m≠m².
Let p = mR. Then ht p = 5, R/tr ω_R = (D/m²)[[u]] has p as its only associated prime, and D→R_p is flat with field fibre, so 𝔞_2(R_p) = pR_p ≠ p²R_p = tr ω_{R_p}.
Here d+1−ht p = 2, so B fails at p and (1) fails.

Low dimension: h=d gives both yes (DKT). So (1),(2) hold for d=0; for generically Gorenstein R with d<=1; for R Gorenstein in codimension 1 with d<=2.
E1, E2 show failure for d=1; E3, E4 show failure for generically Gorenstein (even domains) at d=2. So the bounds d=0 (general) and d<=1 (generically Gorenstein) are sharp.
Sharpness of d<=2 for R Gorenstein in codimension 1 is not claimed.

## Matching the Lean models with this text (checked in writing, not in Lean)

**Canonical module.** Lean calls a finitely generated W canonical for a d-dimensional ring R with residue field k when Ext^d(k,W) ≅ k and Ext^i(k,W) = 0 for i ≠ d. The first nonvanishing degree of Ext^i(k,W) is the depth of W and the last is its injective dimension (Bruns and Herzog, *Cohen-Macaulay Rings*, Section 3.1, in particular Proposition 3.1.14). So W is maximal Cohen-Macaulay of type one and injective dimension d, which is their characterisation of the canonical module (Section 3.3). Conversely a canonical module completes to the dualizing module of the completion, which has these Ext groups against k by local duality; flat base change along a finite free resolution of k and faithful flatness give them over R. The isomorphism in degree d is R-linear because that Ext group is killed by the maximal ideal.

**E1.** In Lean the basis over k[[t]] is 1, x, x², x³, y, xy with x⁴ = t x³ and y² = x²y = 0: the free module for the monic one-variable quotient on 1, x, x², x³ plus the square-zero module on y, xy, with the same multiplication as k[[t]][x,y]/(y², x²y, x³(x−t)). The formal change z = x − t, with t as the chosen generator, gives the ring named above.

**E2.** The basis 1, x, y, x², xy, y² discards exactly the terms of degree at least three.

For E1 and E2 the quotient is finite over k[[t]], hence complete, and its maximal-ideal topology is the t-adic one because x and y are nilpotent modulo t; this justifies the power-series presentations. The dual over k[[t]] is a canonical module by finite Cohen-Macaulay duality, and canonical modules are unique up to isomorphism.

**E3.** The generators 5, 6, 13, 14 give 10, 11, 12, 13, 14, hence every larger exponent by adding 5; the only smaller ones are 0, 5, 6. Arbitrary coefficients in z give the Lean support condition. The module's support is H ∪ (1+H) ∪ (2+H).

**E4.** Put z = s³, w = t³, x = s⁴t², y = s⁵t. The three relations hold and reduce products in x, y to the span of 1, x, y over k[z,w]; the images have disjoint exponent classes modulo 3, so they are independent. Completing at the origin (the weights 1, 1, 2, 2 on z, w, x, y give a filtration cofinal with the maximal-ideal one) gives the three classes in Lean. The module has generators s, t, s⁵t² over k[[z,w]]; dividing by s identifies it with the fractional ideal generated by 1, t/s.

**E5.** Monomials of x-degree divisible by 3 and y-degree divisible by 2 are products of monomials of degrees 3 and 2, so the tensor product has exactly these as a basis; the grading is (x-degree)/3 + (y-degree)/2 and completion allows any series on the same support. Dividing the interior monomials by x1x2y1y2y3 (Danilov-Stanley) gives the module support in Lean, of residue 1 in both degrees.

**E6.** Send the first row of the matrix to s·y_i and the second to t·y_i. Every balanced monomial is a product of these. Two products with the same image have the same column indices and the same number of first-row factors, and the minors exchange which columns carry them, so they agree modulo the minors: this is the kernel and image on polynomials. Completion at the matrix entries and u gives the weight-zero series with any power of u. Dividing the interior balanced monomials by st·y1y2y3y4 gives weight two, and adjoining u gives the module support in Lean.

## Computations (COMPUTED)
- tor_check.py 40 16: F_101. 40 random finite length N over A: n·Tor_2(N,ω)=0 in all; control n·Tor_1≠0 in 23; n²Tor_1=0 in all.
  B: for N = Tr ω mod t^{>=16}, t^5 and t^6 do not kill Tor_1(N,ω), t^{10..14} do; factorisations Y→B→Y of t^5,t^6,t^13,t^14 listed.
- toric_search.py: 101 numerical semigroups (3-5 generators, multiplicity <=8, generators <22) of type >=3 with the interval property: 14 have 𝔞_2≠tr ω.
  (The script computes the intersection of the tr(Y_i), where Ωω=⊕Y_i. This is 𝔞_2: a kills \underline{End}(⊕Y_i) iff a·1 factors through a free module on each Y_i, iff a ∈ tr(Y_i) for all i.)
  Cyclic quotient surfaces 1/n(1,q), n<20: 𝔞_2 = tr ω always (HEURISTIC that this is general; not proved).

## Open
Smallest dimension of a normal counterexample (between 3 and 5 for (2), 3 and 6 for (1)). No check with Macaulay2 was made.
