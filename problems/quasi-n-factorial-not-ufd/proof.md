# Quasi-n-factorial atomic domains that are not UFDs

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The Theorem is [Lean-verified](lean/README.md). Not peer reviewed. Novelty and priority are not established.

**Theorem.** Let N >= 2 and let k be a countable field. There is an integral domain S containing k such that
1. S is a bounded factorization domain (so atomic), with S^x = k^x, and S is integrally closed;
2. S is quasi-n-factorial for every n with 2 <= n <= N;
3. S is not factorial.

With N = 2 this answers "yes" to the closing Open Problem of arXiv:2507.05188v2 and "no" to Question 5.1 of arXiv:2610.40688v1.

Idea: start with a ring with one non-prime atom p and nothing else in low degree. Repeatedly write every other atom of degree >= 2 as a product of two new elements. In the limit the only atoms are p and the elements of degree 1. In degrees <= N the ring always looks like a UFD, so short products of degree-1 atoms are unique.

## 0. Conventions
A *graded-degree domain* (gd-domain) is a domain R containing k with deg: R\{0} -> {0,1,2,...} such that
deg(fg) = deg f + deg g; deg(f+g) <= max(deg f, deg g) if f, g, f+g are nonzero; and deg f = 0 iff f in k^x. Put deg 0 = -infinity.

Then R^x = k^x (a unit has degree 0), every nonunit has degree >= 1, and a nonzero f is a product of at most deg f nonunits. So R is a BFD. Also, if deg g < deg f then deg(f+g) = deg f. For M >= 0 let R_{<=M} = {f : deg f <= M}, a k-subspace. "Associate" means equal up to k^x.

## 1. Splitting an atom
Let R be a gd-domain, a an atom of R, d = deg a >= 2. In R[x, x^-1] (x an indeterminate) put y = a/x and R' = R[x, y].

Since xy = a, R' is the direct sum of the R x^i (i >= 0) and the R y^j (j >= 1), and it is Z-graded by the power of x (y has weight -1), with weight-0 part exactly R. Also R' = R[X,Y]/(XY - a).

**1a. Degree.** For nonzero f = sum f_i x^i in R[x,x^-1] set deg f = max_i (deg f_i + i). This is additive: let i, j be the largest indices attaining the maxima M, M' for f, g. In the coefficient of x^(i+j) of fg, the term f_i g_j has degree M + M' - (i+j). Any other term f_s g_t, s+t = i+j, has s > i or t > j, so deg f_s + s < M or deg g_t + t < M', and its degree is strictly smaller. So deg fg >= M + M', and <= is clear. The max inequality is clear, and deg extends that of R.
On R': deg(r x^i) = deg r + i and deg(r y^j) = deg r + j(d-1). As d >= 2 all are >= 0, with equality only for r in k^x and i = j = 0. So R' is a gd-domain with deg x = 1, deg y = d - 1 >= 1.

**1b. a is no longer an atom.** a = xy, and x, y are nonunits.

**1c. Other atoms survive.** Let q be an atom of R not associate to a. Then q is an atom of R'. Suppose q = fg in R'. In a Z-graded domain the factors of a nonzero homogeneous element are homogeneous, so after swapping f = r x^i, g = s y^i with i >= 0 and r, s in R. Then q = r s a^i. If i >= 1, a divides q in R, so q, an atom, is associate to a: excluded. So i = 0, and f or g is a unit of R.

**1d. Non-divisibility survives.** If q, r in R and q does not divide r in R, then q does not divide r in R': if r = qh, take weight-0 parts.

**1e. Integral closure.** If R is integrally closed so is R'. Inside R[x,x^-1], f = sum f_i x^i lies in R[y,y^-1] iff f_i x^i = f_i a^i y^(-i) has f_i a^i in R for all i. For i >= 0 this is automatic, and for i = -j < 0 it says f_i in a^j R, i.e. f_i x^i in R y^j. So R' = R[x,x^-1] ∩ R[y,y^-1] inside Frac(R)(x), an intersection of integrally closed domains with the same fraction field.

## 2. Low degrees look like a UFD
Fix N. Say R is *N-factorial-like* if there are a gd-domain T that is a UFD and a k-linear bijection φ: R_{<=N} -> T_{<=N} that preserves degree and satisfies φ(fg) = φ(f)φ(g) whenever deg f + deg g <= N.

**Lemma 2.** If R is N-factorial-like and a is an atom of R with d = deg a >= 2, then R' = R[x, a/x] is N-factorial-like.

*Case d <= N.* Put b = φ(a), of degree d. It is an atom of T: if b = uv with nonunits u, v, both have degree < d <= N, and a = φ^-1(u) φ^-1(v) (apply φ to the right side) is a product of nonunits. So b is prime in T. Let T' = T[X,Y]/(XY - b), identified as in Section 1 with T[X, b/X], a gd-domain by 1a with deg X = 1, deg Y = d - 1.
T' is a UFD: T'/XT' = (T/bT)[Y] is a domain, so X is prime; T'[X^-1] = T[X,X^-1] is a UFD; T' is atomic (a BFD); Nagata's theorem applies.
Now R'_{<=N} is the direct sum of the R_{<=N-i} x^i (i >= 0) and the R_{<=N-j(d-1)} y^j (j >= 1), and T'_{<=N} is described the same way. Let φ' apply φ to coefficients, x -> X, y -> Y. It is a degree-preserving linear bijection. By bilinearity, multiplicativity need only be checked on homogeneous terms of total degree <= N (each pair of terms of f and g has total degree <= deg f + deg g). For r x^i · s x^j and r y^i · s y^j it is immediate. For r x^i · s y^j with m = min(i,j), the product is r s a^m times x^(i-j) or y^(j-i), and deg(r s a^m) <= N; so φ(r s a^m) = φ(r)φ(s)b^m, matching XY = b.

*Case d > N.* Let T' = T[X,Y], a polynomial ring with deg X = 1, deg Y = d - 1 and the evident degree. It is a UFD and a gd-domain. Terms involving XY have degree >= d > N, and likewise xy = a in R'. Any r y^j with j >= 1 and degree <= N < d has j(d-1) <= N <= d-1, so j = 1. Hence R'_{<=N} is the sum of the R_{<=N-i} x^i and the R_{<=N-(d-1)} y; T'_{<=N} is the corresponding sum. Define φ' as before. A product of an x^i term and a y^j term (i, j >= 1) has total degree >= d > N and is never tested, nor is a product of two y terms, of degree >= 2(d-1) >= 2N > N; the other products are immediate. QED

**Lemma 3.** Let R be N-factorial-like, 1 <= n <= N, and let b_1...b_n = c_1...c_n in R with all b_i, c_i of degree 1. Then the b_i and c_i agree up to order and associates.
*Proof.* All partial products have degree <= n <= N, so φ(b_1)...φ(b_n) = φ(c_1)...φ(c_n) in T. Degree-1 elements of a gd-domain are atoms, and T is a UFD, so after reordering φ(b_i) = u_i φ(c_i) with u_i in k^x. Apply φ^-1. QED

## 3. The starting ring
Let R_0 = k[s^2, st, t^2] inside k[s,t], i.e. the polynomials all of whose terms have even total degree, and let deg = (N+1)/2 times total degree. R_0 is a gd-domain whose nonzero degrees are multiples of N+1.
- (R_0)_{<=N} = k, so R_0 is N-factorial-like with T = k (φ the identity).
- p = s^2 has degree N+1 >= 3, the least positive degree, so p is an atom.
- p divides (st)^2 = s^2 t^2, but p does not divide st in R_0. So p is not prime.
- R_0 is integrally closed: it is k[s,t] ∩ Frac(R_0), since Frac(R_0) lies in the even part of the localization of k[s,t] at its nonzero even elements.

## 4. The limit
Build R_0 ⊂ R_1 ⊂ ... as follows. All R_m will be countable; when R_i is built, fix a list r_{i,0}, r_{i,1}, ... of its elements. Fix a bijection m -> (i(m), j(m)) from {0,1,...} to pairs with i(m) <= m. At stage m let r = r_{i(m),j(m)}. If r is an atom of R_m of degree >= 2 not associate to p, let R_{m+1} = R_m[x_m, r/x_m] as in Section 1. Otherwise R_{m+1} = R_m. Let S be the union.

By Section 1 the degrees are compatible, so S is a gd-domain: a BFD with S^x = k^x. It is integrally closed: an element of Frac(S) that is integral over S lies in some Frac(R_m) and is integral over R_m once m is large, and R_m is integrally closed by 1e and Section 3. By Lemma 2 every R_m is N-factorial-like. As we never split an associate of p, 1c gives that p is an atom of every R_m, hence of S (a factorization in S happens in some R_m, and units agree). By 1d, p does not divide st in any R_m, hence not in S, while p | (st)^2. **So p is a non-prime atom and S is not a UFD.**

**Atoms of S.** Every atom of S has degree 1 or is associate to p. Suppose r is an atom of S with deg r >= 2, not associate to p. Say r = r_{i,j} in R_i, treated at stage m >= i. As units agree, r is an atom of R_m, so it is split at stage m and is a product of two nonunits of R_{m+1} ⊂ S: contradiction.

**Quasi-n-factoriality for n <= N.** Let α_1...α_n = β_1...β_n with atoms of S. Let e, f be the numbers of α's, β's associate to p. Comparing degrees, e(N+1) + (n-e) = f(N+1) + (n-f), so eN = fN and e = f. Cancel p^e (and absorb a unit). What is left is an equality of products of n-e atoms of degree 1 on each side. If n = e we are done. Otherwise it lies in some R_m and Lemma 3 applies. QED

## Remarks
- *Consistency with the known theorem* (CITED: Coykendall-Smith 2011, Thm 2.10; reproved as arXiv:2507.05188v2 Thm 7). A length-factorial atomic domain is a UFD, so S must fail to be quasi-n-factorial for some n > N. Nothing above contradicts this: Lemma 3 stops at degree N.
- So no single n, and no finite set of n, can replace "all n" in the Alternate UFD Definition of arXiv:2507.05188v2.
- Against formula (10) of arXiv:2610.40688v1, (p+x)(p+y) = p(p+x+y+z): in S the elements p+x etc. that are not associate to p and have degree >= 2 are not atoms.
- Countability is only for the bookkeeping; transfinite recursion should handle any field (not written out, not claimed).
- Not claimed: whether S can be Noetherian, Krull or Dedekind. Those cases stay open here.
