# Lim's minimal-degree conjecture for every prime power

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. Theorem A and the Corollary are also [proved in Lean](lean/README.md), partly by a different route; the Observation is not. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

Notation is that of M. Y. Lim, arXiv 2612.35750v1. q is any power of any prime p, psi a nontrivial linear character of F_q, Lambda a set partition of [n] with arc labels a_{ij} in F_q^x. d(Lambda) is the sum of j-i-1 over the arcs; xi_Lambda is the supercharacter, that is, lambda (below) induced from N to UT_n(q). lambda^S is the character lambda (below) induced from N to S. N_{Lambda,e}(q) counts the distinct irreducible constituents of xi_Lambda of degree q^e, and N_{n,e}(q) the irreducible characters of UT_n(q) of degree q^e.

- Crossing: arcs (i,k),(j,l) with i<j<k<l; it is recorded as (i,j) in Cr(Lambda).
- cN = {(i,k) : i<k} minus {(i,k) : (i,j) an arc, i<k<j}; cS = cN u Cr(Lambda). n, s are the pattern algebras,
  N = 1+n, S = 1+s. The set cN is closed, and so is cS.
- e* = sum over arcs of a_{ij} e*_{ij}, and lambda(1+x) = psi(e*(x)) is a linear character of N.
- k-chain (k >= 1): i_0<...<i_{k+2} with every (i_j,i_{j+2}) an arc. m(Lambda) = number of maximal chains.
- t(Lambda) := number of 2-chains. A maximal chain of length k contains k crossings and k-1 two-chains, and
  maximal chains partition the crossings, so **t(Lambda) = |Cr(Lambda)| - m(Lambda)**.

## Input

- (C1) CITED, André 2004 (Hecke algebras for the basic characters of the unitriangular group), Prop. 2, Thm 2 and
  Cor. 1, as quoted in the source, Section 2, with no condition on p (also André-Nicolás Thm 4.2, as stated with a proof
  sketch in Marberg arXiv 1012.2191, Theorem 3.1; the originals were not opened.
  The same bijection, for every q, is also in Le arXiv 1008.2269, Thm 2.8 and Cor. 2.9): S is a group, N is normal in S, lambda is
  S-invariant, and phi -> phi^{UT_n(q)} is a bijection from the irreducible constituents of lambda^S to those of xi_Lambda.
  Hence such phi has phi|_N = phi(1) lambda, and the corresponding constituent of xi_Lambda has degree
  q^{d(Lambda)-|Cr(Lambda)|} phi(1).

## Lemma 1 (PROVED)
s·n is contained in n, and e*(s·n) = 0. (The mirror statements n·s in n and e*(n·s) = 0 also hold, by the reflected
argument; they are what make N normal and lambda invariant.)

*Proof.* Let (i,j) in cS, (j,k) in cN. Suppose (i,k) is not in cN, or (i,k) is an arc. Then there is an arc (i,l)
with l >= k > j. So (i,j) is not in cN, hence (i,j) is in Cr, and there is an arc (j,l') with l' > l >= k.
Then (j,k) is not in cN, a contradiction. []

## Lemma 2 (PROVED)
For r in [n] let T_r be the set of 2-chains x = (i_0,i_1,i_2,i_3,i_4) with i_2 = r. All x in T_r have the same i_0
(the predecessor of r in its part), written o(r), and x is determined by i_1. Put

    U_r = span{ e_{o(r), i_1(x)} : x in T_r },   W_r = span{ e_{i_1(x), r} : x in T_r }.

Both lie in s, since (i_0,i_1) and (i_1,i_2) are crossings, and dim U_r = dim W_r = |T_r|. Let r' <= r, u in U_{r'}, w in W_r. Then

    phi(1+w)^{-1} phi(1+u) phi(1+w) = c(u,w) phi(1+u)

for every irreducible constituent phi of lambda^S (as a matrix representation), where c(u,w) = 1 if r' < r, and
c(u,w) = psi( a_{o(r),r} * sum_{x in T_r} u_x w_x ) if r' = r (u_x, w_x are the coordinates).

*Proof.* wu = 0: a nonzero term needs r = o(r'), but o(r') < r' <= r. Next, uw is a scalar multiple of e_{o(r'),r}.
If r' < r, the arc starting at o(r') ends at r' < r, so (o(r'),r) is in cN and is not an arc; thus uw is in n and e*(uw) = 0.
If r' = r, then uw = (sum_x u_x w_x) e_{o(r),r}, and (o(r),r) is an arc, so uw is in n with
e*(uw) = a_{o(r),r} sum_x u_x w_x.
The group commutator is

    (1+u)^{-1}(1+w)^{-1}(1+u)(1+w) = 1 + (1+u)^{-1}(1+w)^{-1}(uw - wu) = 1 + g·uw,  g in S.

As g - 1 is in s, Lemma 1 gives g·uw in n and e*(g·uw) = e*(uw). Since phi is scalar on N with character lambda, phi of
the commutator is the scalar psi(e*(uw)). []

No logarithm, no division and no condition on p is used; q even is included.

## Theorem A (PROVED, given C1): Lim's Conjecture 2.16 for every prime power q
Every irreducible constituent phi of lambda^S satisfies phi(1)^2 >= q^{t(Lambda)}. Consequently N_{Lambda,e}(q) = 0 whenever
e < d(Lambda) - (|Cr(Lambda)| + m(Lambda))/2.

*Proof.* Let r_1 < ... < r_k be the values of r with T_r nonempty. For (u_1,...,u_k) in U_{r_1} x ... x U_{r_k} let

    A(u_1,...,u_k) = phi(1+u_1) phi(1+u_2) ... phi(1+u_k)  in End(V_phi).

There are q^{|T_{r_1}|+...+|T_{r_k}|} = q^t such tuples. Claim: these operators are linearly independent.
Induct on k; k = 0 is trivial (the one operator is the identity). Suppose sum c(u_1,...,u_k) A(u_1,...,u_k) = 0.
Conjugate by phi(1+w), w in W_{r_k}. By Lemma 2 the factors 1,...,k-1 are fixed and the last is multiplied by
chi_{u_k}(w) = psi(a sum_x (u_k)_x w_x), where a is a nonzero label. The chi_u, u in U_{r_k}, are pairwise distinct linear
characters of the additive group W_{r_k}, because a is nonzero, psi is nontrivial and the pairing is perfect.
Distinct characters are linearly independent, so for each fixed u_k

    ( sum over u_1,...,u_{k-1} of c(u_1,...,u_k) phi(1+u_1)...phi(1+u_{k-1}) ) phi(1+u_k) = 0.

phi(1+u_k) is invertible; cancel it and use induction. This proves the claim, so phi(1)^2 = dim End(V_phi) >= q^t.
By C1 the degree q^e of the matching constituent of xi_Lambda satisfies
e >= d - |Cr| + t/2 = d - |Cr| + (|Cr| - m)/2 = d - (|Cr| + m)/2. []

## Corollary (PROVED, given C1)
For every q, xi_Lambda has at most q^{m(Lambda)} distinct irreducible constituents. (The source proves this for p >= n and
conjectures it in general.)

*Proof.* The sum of phi(1)^2 over constituents of lambda^S is lambda^S(1) = q^{|Cr|}, and each term is at least q^{|Cr|-m}. []

## Observation: the small-degree asymptotic (Conjecture 1.3) follows from published results

For 1 <= e <= n/2 - 1, |N_{n,e}(q) - (n-2e-1)(q-1)^(n-2) q^e| <= B_n q^(n+e-3), where B_n is the number of set partitions. This is Lim's own counting argument (Theorem 2.5 and Lemmas 4.1 and 4.3 of the source), whose uses of p >= n can be replaced as follows. By Marberg (arXiv 1012.2191, Theorem 3.2(1)), for every q the number of constituents of xi_Lambda is the number of coadjoint S-orbits on the q^|Cr| functionals f on s that agree with e* on n. The orbit of f has size q^(rank B_f), where B_f(x,y) = f(xy-yx). The source's Lemma 2.13 gives rank B_f >= |Cr| - m; it is stated in a subsection that assumes p >= n, but its proof does not use this. So there are at most q^m(Lambda) constituents for every q. If N_{Lambda,e} > 0 then e >= d - |Cr| >= m (Dipper and Guo for the first inequality, the source's lemma for the second), so N_{Lambda,e} <= q^m <= q^e. Write N_{n,e} as the sum over Lambda of (q-1)^(n-l) N_{Lambda,e}, with l the number of parts. l = 1 contributes nothing; l >= 3 contributes at most q^(n-3) q^e per Lambda. For l = 2, Lambda is 3-noncrossing, so a nonzero N_{Lambda,e} equals q^(m_odd) with e = d - |Cr_odd|; m_odd >= e forces no 2-chains and |Cr| = e, which happens for exactly n-2e-1 partitions, each contributing (q-1)^(n-2) q^e; every other Lambda with two parts contributes at most q^(n-2) q^(e-1). Dividing by q^(n+e-2) and letting q tend to infinity over all prime powers gives Conjecture 1.3.
