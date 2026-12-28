# An IDF-domain with the D-property that is not MCD-finite

Answers "no" to arXiv:2611.41221v1, Question 6.4.

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The Theorem is [Lean-verified](lean/README.md), with a close variant of the ring below. Not peer reviewed. Novelty and priority are not established.

Conventions as in the source. D-property: for nonzero a, b, c, if a | bc and every common divisor of a and b is a unit, then a | c. IDF: each nonzero element has finitely many irreducible divisors up to associates. Antimatter: no irreducibles (so trivially IDF). An MCD of (a_1,...,a_n) is a common divisor d such that the only common divisors of (a_1/d,...,a_n/d) are units. MCD-finite: every finite nonempty tuple of nonzero elements has finitely many MCDs up to associates.

**Theorem.** There is a countable domain R of characteristic 0 such that
1. any two nonzero elements of R either generate the unit ideal or have a common nonunit divisor; hence R has the D-property;
2. R is antimatter, hence IDF;
3. some triple in R has infinitely many pairwise nonassociate MCDs.

So R is an IDF D-domain that is not MCD-finite. By Eftekhari-Khorsandi, Theorem 2.1 (CITED; quoted in the source as the theorem with TeX label `thm:ek`), R[X] is not IDF, so IDF does not ascend to polynomial rings over IDF D-domains.

**Idea.** Repeatedly adjoin a common divisor x to each non-comaximal pair (a,b). A bad triple survives because its ideal J has height at least 3, while a proper 2-generated ideal has height at most 2; this lets x be chosen congruent to 1 modulo J, so nothing changes near V(J).

## 1. The starting ring

Let L = Q(sqrt2), B = L[u1,u2,u3], M = (u1,u2,u3)B, and R_0 = Q + M. Let J = (u1,u2,u3)R_0, and for n >= 1 let t_n = n + sqrt2 in L.

(1a) R_0 = Q[u_i, sqrt2 u_i : i = 1,2,3], since sqrt2 u_i u_j = (sqrt2 u_i)u_j. So R_0 is a finitely generated Q-algebra. It is a domain, M is a maximal ideal (R_0/M = Q), and Frac(R_0) = L(u1,u2,u3) since sqrt2 = (sqrt2 u1)/u1.

(1b) M has height at least 3 in R_0. B is integral over R_0 (sqrt2 is integral over Q). The chain 0 < (u1) < (u1,u2) < M of primes of B contracts to a chain in R_0 that is strict by incomparability.

(1c) For t in L^*, put J_t = (t u1, t u2, t u3)R_0, an ideal inside M. The radical of J_t is M. Indeed M is generated as an ideal by the elements s u_i with s in L, and (s u_i)^2 = (t u_i)(s^2 t^{-1} u_i) lies in J_t. In particular rad(J) = rad(J_t) = M, so some power of J lies in J_t (J is finitely generated). **Hence in every ring containing R_0, a prime contains all t u_i if and only if it contains J.**

(1d) If m != n then t_m/t_n is not in (R_0)_M. Otherwise t_m/t_n = f/g with f in R_0, g in R_0 \ M. Taking constant terms in t_m g = t_n f gives t_m/t_n in Q. But (m + sqrt2) = q(n + sqrt2) with q rational forces q = 1 and m = n.

## 2. The invariant

Call a domain S containing R_0 *good* if it is a finitely generated Q-algebra and
- (G1) JS != S, and every prime of S containing J has height at least 3;
- (G2) for every prime p of S containing J and all m != n, t_m/t_n is not in S_p.

R_0 is good: by (1c) its only prime containing J is M; use (1b) and (1d).

**Lemma 1.** Let S be good. (i) For every t in L^*, every common divisor in S of t u1, t u2, t u3 is a unit of S. (ii) t_m/t_n is not in S for m != n. (iii) No proper ideal (a,b)S contains J; more precisely, every minimal prime p of a proper ideal (a,b)S fails to contain J.

Proof. S is Noetherian. (i) Let y be a nonunit common divisor; y != 0. A minimal prime p of yS has height at most 1 by Krull, and contains all t u_i, hence J by (1c). This contradicts (G1). (ii) By (G1) there is a prime p containing J; apply (G2). (iii) Such p has height at most 2 by Krull. QED

## 3. The basic step

Let S be good with fraction field K, and let a, b be nonzero in S with (a,b)S != S. Take indeterminates s1,s2,s3 and put

  S_1 = S[s1,s2,s3],  x = 1 + s1 u1 + s2 u2 + s3 u3,  S' = S_1[a/x, b/x], a subring of S_1[1/x].

**Lemma 2.** (i) S' is good. (ii) Every nonunit of S is a nonunit of S'. (iii) x, a/x and b/x are nonunits of S'.

Proof. S' is a domain, finitely generated over Q, and contains S. Also S'[1/x] = S_1[1/x].

(i) *JS' != S'.* It is enough that J S_1[1/x] is a proper ideal. Since x is 1 modulo J S_1, the quotient is (S/JS)[s1,s2,s3], which is nonzero.

Now let P be a prime of S' containing J, and p = P ∩ S, which contains J. Since x - 1 lies in J S_1, contained in JS' and so in P, x is not in P. Therefore S'_P is a localization of S'[1/x] = S_1[1/x], which is a localization of the polynomial ring S_1 and so flat over S. Hence S_p -> S'_P is a flat local homomorphism, so it is faithfully flat. Going down holds for it, so ht P >= ht p >= 3. This proves (G1).

Also S'_P ∩ K = S_p: if r, s are in S, s != 0 and r/s is in S'_P, then r is in s S'_P ∩ S_p = s S_p by faithful flatness. Since t_m/t_n is in K but not in S_p by (G2) for S, it is not in S'_P. This proves (G2).

(ii) Let c be a nonunit of S. If c = 0 this is clear. Otherwise let p be a minimal prime of cS; its height is at most 1, so by (G1) some u_i is not in p. The ideal p S_1[1/x] is proper, since the quotient is (S/p)[s1,s2,s3] localized at the image of x, which is a nonzero polynomial over the domain S/p (its constant term is 1). So c is a nonunit of S_1[1/x], hence of the subring S'.

(iii) Let p be a minimal prime of (a,b)S. By Lemma 1(iii) some u_i is not in p; say u_1, by symmetry. Since p != 0, choose a valuation v of K, with value group G, whose valuation ring dominates S_p. Then v >= 0 on S, v(a) > 0, v(b) > 0 and v(u_1) = 0.

As s1 = (x - 1 - s2 u2 - s3 u3)/u1, we have K(s1,s2,s3) = K(x,s2,s3) with x, s2, s3 algebraically independent over K. Order G x Z lexicographically with G dominant. Define w on K[x,s2,s3] by letting w of a polynomial be the minimum of (v(c), e) over its terms c x^e s2^i s3^j with c != 0. This is the standard monomial (Gauss) extension of v, with w(x) = (0,1) and w(s2) = w(s3) = (0,0), and it extends to a valuation of K(x,s2,s3).

Then w >= 0 on S. Also w(s2) = w(s3) = 0, and w(s1) >= 0 because each of x/u1, 1/u1, s2 u2/u1, s3 u3/u1 has w >= 0. Finally w(a/x) = (v(a),-1) > 0 and w(b/x) = (v(b),-1) > 0, since v(a), v(b) > 0 in G. So w >= 0 on S', and x, a/x, b/x have strictly positive value. Hence none of them is a unit of S'. QED

## 4. The limit

Every good ring is countable. Build R_0 ⊂ R_1 ⊂ R_2 ⊂ ... with bookkeeping, so that every pair (a,b) of nonzero elements (a = b allowed) of every R_n is treated at some stage m >= n. When (a,b) is treated at stage m: if (a,b)R_m = R_m put R_{m+1} = R_m; otherwise let R_{m+1} be the ring S' of Section 3 for S = R_m. All R_n are good by Lemma 2(i). Let R be the union. R is a countable domain. By Lemma 2(ii), **a nonunit of some R_n is a nonunit of every later R_m, hence of R** (an inverse in R would lie in some R_m). The converse is clear.

*Property 1.* Let a, b be nonzero in R with (a,b)R != R. They lie in some R_n and are treated at some stage m >= n, where (a,b)R_m != R_m. Then x, a/x, b/x lie in R_{m+1}, and x is a nonunit of R_{m+1}, hence of R. So a, b have a common nonunit divisor in R.

*D-property.* Let a | bc with a, b coprime and a, b, c nonzero. By Property 1, 1 = ra + sb with r, s in R. So c = rac + sbc is divisible by a.

*Antimatter.* Let a be a nonzero nonunit of R. Treat the pair (a,a): a = x(a/x), where x and a/x are nonunits of R_{m+1}, hence of R. So a is not irreducible. R has no irreducibles, and is IDF.

*Not MCD-finite.* Put a_i = u1 u_i for i = 1,2,3, and d_n = t_n^{-1} u1, all in R_0. Then a_i = d_n (t_n u_i) with t_n u_i in R_0, so d_n is a common divisor of (a_1,a_2,a_3).

It is an MCD in R. Let y in R divide t_n u_1, t_n u_2, t_n u_3 in R. Then y and the three quotients lie in some R_m, so y is a unit of R_m by Lemma 1(i), hence of R.

For m != n the elements d_m and d_n are not associates in R. Otherwise d_n/d_m = t_m/t_n would lie in some R_k, contradicting Lemma 1(ii).

So (a_1,a_2,a_3) has infinitely many MCDs up to associates. QED

## 5. Consistency checks (PROVED, by hand)

- *Source TeX label `lem:pair-mcd` (a pair in a D-domain has at most one MCD).* No conflict; the bad tuple has three entries, the least possible.
- *Source TeX label `thm:tidf-d-is-psp` (TIDF D-domains are PSP).* No conflict; R is antimatter and not a field, so it is not Furstenberg.
- *The obvious danger.* A nonunit common divisor x of u1, u2 gives J ⊂ (x,u3). If (x,u3) were proper, a common nonunit divisor of x and u3 would later divide u1, u2 and u3. Here, with y_i = u_i/x, we have x(1 - s1 y1 - s2 y2) - s3 u3 = 1, so x and u3 are comaximal and are left alone. The naive step S[x, a/x, b/x] with x an indeterminate does fail for exactly this reason.
- *Where height 3 is used.* In Lemma 1(iii), hence in Lemma 2(iii). For a triple of height at most 2 the argument breaks, as it must for a pair.
