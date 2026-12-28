# Non-special H_2-algebras, and H_2-algebras of neither standard type

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Theorems A and B are [Lean-verified](lean/README.md). Not peer reviewed. Novelty and priority are not established.

F is any field of characteristic != 2. In an associative algebra, x.y = (xy+yx)/2, [x,y] = xy-yx, and
the Jordan associator is (x,y,z) = (x.y).z - x.(y.z) = (1/4)[y,[x,z]]. In M_2(F): e = e11, h = e12+e21,
k = e12-e21 = eh-he. Here k^2 = -1, h^2 = 1, ek+ke = k, hk = -kh.
An *H_2-algebra* is a unital Jordan F-algebra containing H_2(F) with the same 1.
For an associative algebra with involution (A,*), write Z = Sym(A), N = Skew(A). Then
H_2(A,*) = H_2(F)(x)Z + k(x)N, with product (a(x)x)(b(x)y) = a.b (x) x.y + [a,b] (x) {x,y}, {x,y} = [x,y]/4.

**Theorem A.** There is a 15-dimensional H_2-algebra over F that is not special. It is a homomorphic image of
H_2(A,*) for a 16-dimensional associative algebra with involution. (Answers Q2: no.)

**Theorem B.** There are H_2-algebras isomorphic neither to any H_2(A,*) nor to any algebra of bilinear form.
The algebra of Theorem A is one. There is also a special and prime one. (Answers Q1: yes.)

## 1. What a special H_2-algebra must satisfy
**Lemma 1.** Let J be an H_2-algebra of the form (H_2(F)(x)Z + k(x)N) / I with Z, N from some (A,*) and I an ideal, and let
phi: J -> B^(+) be a homomorphism into an associative algebra. Then there are an associative algebra C and
linear maps zeta: Z -> C, nu: N -> C such that, for z,z' in Z and n in N,
(i) phi(k(x)n) = 0 iff nu(n) = 0;  (ii) nu({z,z'}) = [zeta z, zeta z']/4;  (iii) zeta({z,n}) = [zeta z, nu n]/4.
(Elements of J are written by representatives.)

Proof. phi(1) is an idempotent f, and phi(J) lies in fBf, so assume phi(1) = 1 (if f = 0, take C = 0).
Then phi is injective on the simple algebra H_2(F). Write e, h for phi(e), phi(h), and k := eh-he in B.
From e^2 = e, h^2 = 1, eh+he = h we get k^2 = -1, ek+ke = k, hk = -kh. Let C be the centralizer of {e,h} in B.

*zeta.* Put zeta(z) = phi(1(x)z). In J, (1(x)z, a, b) = 0 for a,b in H_2(F), so [a,[zeta z,b]] = 0.
So c = [zeta z,e] commutes with e, and c = [zeta z,e^2] = ec+ce = 2ec, i.e. (1-2e)c = 0; since (1-2e)^2 = 1, c = 0.
Likewise c' = [zeta z,h] commutes with h and 0 = [zeta z,h^2] = 2hc', so c' = 0. Thus zeta(z) is in C, and
phi(a(x)z) = a zeta(z) for a in H_2(F).

*nu.* Let y = phi(k(x)n). Since e.k = k/2 and h.k = 0 in M_2(F), ey+ye = y and hy+yh = 0. Put nu(n) = -ky.
Then (ky)e = k(y-ey) = (k-ke)y = e(ky) and (ky)h = -khy = h(ky), so nu(n) is in C, and y = k nu(n). As k is invertible, (i) holds.

(ii) In J, (e(x)z)(h(x)z') = (h/2)(x)z.z' + k(x){z,z'}. With eh = (h+k)/2, he = (h-k)/2, the image of the left side is
(1/2)(eh zeta z zeta z' + he zeta z' zeta z) = (h/2)(zeta z.zeta z') + (k/4)[zeta z,zeta z'], and zeta(z.z') = zeta z.zeta z'.
Compare and cancel k.
(iii) In J, (h(x)z)(k(x)n) = [h,k](x){z,n} = 2hk(x){z,n}, where hk = e22-e11 = 1-2e. The image of the left side is
(1/2)(hk zeta z nu n + kh nu n zeta z) = (1/2)hk[zeta z, nu n]. Cancel the invertible hk. QED

**Corollary 2 (obstruction).** If J is special, z_i, z_i' in Z and sum {z_i,z_i'} = 0 in J (that is, k(x)sum{z_i,z_i'} lies in I),
then for every m in N, sum ({z_i,{z_i',m}} - {z_i',{z_i,m}}) = 0 in J.
Proof. Apply nu, with phi injective. By (ii), (iii) and the Jacobi identity the image is (1/16) sum [[zeta z_i,zeta z_i'],nu m]
= (1/4)[nu(sum{z_i,z_i'}), nu m] = 0. QED
In the paper's notation this sum is -(1/4) sum (z_i,m,z_i'), an "undefined" odd bracket {m,{z_i,z_i'}}: it must be well defined.

## 2. Theorem A
Let A be the free associative algebra on z1, z2, m modulo all monomials with a repeated letter: dimension 1+3+6+6 = 16.
Let * be the involution with z1*=z1, z2*=z2, m*=-m. A is graded by multidegree. N in multidegree (1,1,1) has basis
P = z1z2m+mz2z1,  Q = z2z1m+mz1z2,  R = z1mz2+z2mz1.

Put d = [z1,z2] in N, and u = z1.z2, n1 = z1.m, w2 = [z2,m]. (u and w2 are in Z; n1 is in N.)
Let Z_111 be the part of Z in multidegree (1,1,1). Define
I_Z = <u, w2> + Z_111,   I_N = <d, n1, P+Q, P-R>,   I = H_2(F)(x)I_Z + k(x)I_N.

*I is an ideal of H_2(A,*).* It suffices that I_Z+I_N absorbs, under . and {,} (the bracket N x N never occurs in the product
because [k,k] = 0), Z+N. Products with 1 are clear ({1,-} = 0). Multiplication by anything of positive degree kills multidegree (1,1,1). The degree-2 elements
only meet the one missing letter, and results in Z_111 are harmless. The remaining results, in N_111, are:
u.m = (P+Q)/4;  [z1,w2] = [z1,[z2,m]] = P-R;
z2.n1 = (1/4)(z2z1m+z2mz1+z1mz2+mz1z2) = (Q+R)/4 = ((P+Q)-(P-R))/4;  d.m, {u,m}, {z2,n1}, z1.w2 lie in Z_111.
All are in I. So I is an ideal.

*Size.* dim Z = 1+2+3+3 = 9 and dim N = 1+3+3 = 7, so dim H_2(A,*) = 27+7 = 34. dim I_Z = 5, dim I_N = 4, dim I = 19.
So J = H_2(A,*)/I has dimension 15, and since I does not contain 1, J contains H_2(F) unitally.
S = Z/I_Z + N/I_N has basis 1, z1, z2, w1 = {z1,m} (even) and m, n2 = z2.m, t = {z2,w1} (odd).

*t is not 0 in J.* t = (1/16)[z2,[z1,m]] = (Q-R)/16. If Q-R = a(P+Q)+b(P-R), then a = 1, b = 1 and a+b = 0, so 2 = 0. Contradiction.

*J is not special.* {z1,z2} = d/4 = 0 in J. If J were special, Corollary 2 would give {z1,{z2,m}} = {z2,{z1,m}} in J.
The left side is {z1,w2/4} = (P-R)/16 = 0 in J, the right side is t != 0. Contradiction. QED

J is an image of a special algebra, so it satisfies every identity of special Jordan algebras: no Glennie-type identity detects it.

*Table of S.* Besides 1: z2.m = n2, z1.n2 = -4t, {z1,m} = w1, {z2,w1} = t (= -{w1,z2}); all other products and defined brackets are 0.
(z1.n2 = (P+R)/4; modulo I_N, R = P and Q = -P, so z1.n2 = P/2 and t = -P/8.)
Then J = H_2(F)(x)<1,z1,z2,w1> + k(x)<m,n2,t>.

## 3. Theorem B, first example
H_2(A,*) is special, being inside M_2(A)^(+). An algebra of bilinear form over a commutative associative A containing 1/2 is special:
it embeds in the Clifford algebra of the form (as a module this is the exterior algebra when 1/2 is in A; Bourbaki, Algebra IX, section 9, not checked against the book; directly: L_v = e_v + i_{f(v,-)} on the exterior algebra squares to f(v,v), giving A+V inside Cl(V,f) acting on Lambda_A(V)).
So the J of Theorem A is of neither type.

## 4. Theorem B, a special prime example
**Lemma 3.** Let E = F1+V be the Jordan algebra of a nondegenerate symmetric bilinear form f over F, with dim V >= 6 (possibly infinite).
Then E is not a homomorphic image of any H_2(A,*).
Proof. Let phi: H_2(A,*) -> E be onto. The standard H_2(F) embeds; u = phi(1-2e), v = phi(h) satisfy u^2 = v^2 = 1, u.v = 0, and
neither is scalar, so u,v are in V and are orthonormal. Let W = {u,v}^perp: f is nondegenerate on W and dim W >= 4.
If z in Z, s = phi(1(x)z) = a+x satisfies (s.v).v = s and (s.u).u = s, so x lies in Fv and in Fu, x = 0: phi(1(x)z) = zeta(z)1, a scalar.
If n in N, y = phi(k(x)n) satisfies u.y = v.y = 0, so y =: nu(n) is in W. As phi is onto, nu(N) = W.
Comparing products, with F-valued zeta: nu([z,z']) = 0, zeta([z,n]) = 0, and f(nu n,nu m) = -zeta(n.m).
For n,m,l in N, [n,m] is in N. Put T(n,m,l) = f(nu[n,m],nu l). Applying zeta to [n,m.l] = [n,m].l + m.[n,l] (left side is in [N,Z]) gives
T(n,m,l) = -T(n,l,m). T is also skew in n,m, so T is alternating. Hence if nu n = 0 then T(n,m,l) = T(m,l,n) = 0 for all l, so nu[n,m] = 0.
So nu[n,m] = 2 nu(n) x nu(m) for a well-defined alternating bilinear product x on W, with f(x x y, z) alternating.
Apply nu to (n.m).l - n.(m.l) = (1/4)[m,[n,l]]:   m x (n x l) = f(m,l)n - f(n,m)l   on W.   (1)
Choose n,l in W spanning a nondegenerate plane, c = n x l. By (1), f(c,c) = f(n, l x (n x l)) = f(n,n)f(l,l)-f(n,l)^2 != 0, and c is orthogonal to n,l.
As dim W >= 4 there is 0 != m in W orthogonal to n,l,c. By (1) m x c = 0, so for all w, 0 = w x (m x c) = f(w,c)m - f(m,w)c.
Choose w with f(m,w) != 0: c is a multiple of m, so f(c,c) is a multiple of f(m,c) = 0. Contradiction. QED

**Example.** Let R = F<x1,x2,x3,x4>, x_i* = -x_i. Let Cl be the Clifford algebra on v1..v4 with v_i^2 = -1, v_iv_j = -v_jv_i, W = <v_i>,
involution v_i* = -v_i, and pi: R -> Cl, x_i -> v_i. Let
J = { X in H_2(R,*) : pi(X) in D },   D = H_2(F) + k(x)W inside H_2(Cl,*).
D is closed, since (k(x)w)(k(x)w') = -w.w' is scalar, e.(k(x)w) = k(x)w/2, h.(k(x)w) = 0. It is the algebra of a nondegenerate form with
V = <1-2e,h> + k(x)W, dim V = 6. So J is a special H_2-algebra.
- *J is not H_2(A,\*)*, for any (A,*) and any embedding of H_2(F): pi maps J onto D (lift w to a combination of the x_i), and Lemma 3 applies.
- *J is not of bilinear form.* In an algebra A1+M of a form over commutative associative A1, associators (a,b,c) lie in M, so
  (a,b,c)^2 is in A1 and ((a,b,c)^2,b',c') = 0 for all b',c'. In J take y1 = x1^2+1, y2 = x2^2+1 (symmetric, in ker pi; they generate a free algebra)
  and D1 = [y1,-]. Then (y1,y1,y2) = g/4 with g = D1^2(y2) up to sign, and (g^2,y1,y1) = +-(1/4)D1^2(g^2). Identify y1^i y2 y1^j y2 y1^k with
  the monomial U^iV^jW^k: g^2 becomes (U-V)^2(V-W)^2 and D1 is multiplication by U-W, so D1^2(g^2) != 0.
- *J is prime.* An ideal K of J is an H_2(F)-subbimodule, so K = H_2(F)(x)K_Z + k(x)K_N (paper, Section 2). If 0 != n in K_N then 0 != n^2 in K_Z, as
  (k(x)n)^2 = -1(x)n^2 and R is a domain. So if K, L are nonzero ideals pick 0 != z in K_Z, 0 != w in L_Z. y = zwz = 2z.(z.w)-z^2.w is in K and L, and y^2 != 0 is in K.L. QED

This does not conflict with Zelmanov's theorem: J is prime, not simple, and contains H_2(ker pi,*).

*Remark.* A direct sum H_2(A,*) + E with E as in Lemma 3 (dim V >= 6) projects onto E, so it is not of type H_2; and for noncommutative enough A it is
not of bilinear form. So Q1 taken literally has decomposable answers too; the examples above are not of this kind (the second is prime).
