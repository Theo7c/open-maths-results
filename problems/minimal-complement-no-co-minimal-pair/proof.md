# A set that has, and arises as, a minimal additive complement but lies in no co-minimal pair

Status: full resolution (candidate), answer YES, of the last co-minimal question in Section 6 of Burcroff-Luntzlara,
arXiv:2006.12481v2 (called Q3 in this note). The claim is part 3 of the Theorem; parts 1 and 2 are supporting facts that
overlap earlier work (see Credit at the end). AI-written, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed.
Also proved in Lean, with some steps done differently (see lean/README.md). Novelty and priority are not established (see PRIOR-ART.md).

Conventions. All sets are subsets of Z; N0 = {0,1,2,...}; mN0 = {0,m,2m,...}. C is a *complement* to W if C+W = Z, and a
*minimal* complement if in addition (C\{c})+W != Z for every c in C. (Same as the source: "no proper subset"; removing
more elements only shrinks the sum.) An integer z *depends* on c if z is not in (C\{c})+W. C is a minimal complement to W
iff C+W = Z and every c in C has a dependent integer. (C,W) is co-minimal if each is a minimal complement to the other.

**Theorem.** Let F = {-1,-5,-9,...} = -1-4N0 and C = 2N0 u F. Then
1. {0,1,2,3} is a minimal complement to C, so C has a minimal complement;
2. C is a minimal complement to W0 = {1,0,-2,-6,-10,...} = {0,1} u (-2-4N0), so C arises as one;
3. C belongs to no co-minimal pair.

## Proof of 1
Odd integers: 2N0+1 gives all odd z >= 1; F+0 and F+2 give -1,-5,... and 1,-3,-7,..., so all odd z <= 1.
Even integers: 2N0+0 gives all even z >= 0; F+1 and F+3 give 0,-4,-8,... and 2,-2,-6,..., so all even z <= 2.
Each of the four is needed: -1 is only F+0, -4 is only F+1, -3 is only F+2, -2 is only F+3 (2N0+{0,1,2,3} is
non-negative, and F+0, F+1, F+2, F+3 lie in the different classes 3, 0, 1, 2 mod 4).

## Proof of 2
Even integers: 2N0+(-2-4k) over all k covers every even integer.
Odd integers: 2N0+1 covers those >= 1; F+0 = {-1,-5,...} and F+(-2) = {-3,-7,...} cover those <= -1. So C+W0 = Z.
Dependents. An odd sum is (even of C)+1 or f+w with f in F, w in W0 even; the second kind is <= -1.
- 2n (n >= 0): z = 2n+1 >= 1 can only be (even)+1, so only with c = 2n.
- f = -1-4k: z = f = 3 mod 4 is negative, so it is not (even)+1; and f'+w with w = -2-4j is 1 mod 4. So w = 0, f' = f.

## Proof of 3
Suppose (C,W) is co-minimal. Let We, Wo be the even and odd elements of W. For a parity class P put W_P for the elements
of W in P (so 2N0+W_P lies in P), and P' for the other class; F+W_P lies in P'. "Bounded below" includes empty.

**(*)** If We (say) is non-empty and bounded below with minimum e, and an even z depends on 2n in C, then z = 2n+e.
Indeed z = 2n+w with w in We (z even), so z-e is in 2N0, and z = (z-e)+e forces z-e = 2n. Likewise for Wo.

**Case A: We and Wo both bounded below.** 2N0+W is bounded below, so F+Wo contains all sufficiently negative even integers
and F+We all sufficiently negative odd ones. As F lies in one class mod 4, We meets both even classes mod 4 and Wo both odd
classes. So We has an element e' > e = min We and Wo an element o' > o = min Wo. Take n with 2n >= max(e'-e, o'-o). By (*) an
integer depending on 2n is 2n+e or 2n+o. But 2n+e = (2n-(e'-e))+e' with 2n-(e'-e) in 2N0 and different from 2n, and similarly
for 2n+o. So 2n has no dependent. Contradiction.

**Case B: We and Wo both unbounded below.** Then 2N0+W = Z, so no f in F has a dependent. Contradiction.

**Case C: exactly one is unbounded below.** Let P be the parity with W_P unbounded below, Q the other.
(i) For every n, (2N0\{2n})+W_P = P. So an integer depending on 2n lies in Q; it is 2n+w with w in W_Q, so W_Q is non-empty.
Let q = min W_Q. By (*) it is 2n+q. Hence, for every n >= 0, 2n+q depends on 2n, so 2n+q is not in F+W_P.
Thus every element of F+W_P (a subset of Q) is <= q-2.
(ii) 2N0+W_Q has no element below q, so every element of Q below q is in F+W_P. So F+W_P = {q-2, q-4, q-6, ...} exactly.
(iii) max F = -1, so W_P has a maximum p = q-1. Also q-4 = f+w with f in F, w in W_P; that is, w = q-4+1+4k = p-2+4k
for some k >= 0, and w <= p gives k = 0. So p and p-2 are both in W_P.
(iv) F+{p,p-2} = {p-1,p-5,...} u {p-3,p-7,...} = {q-2,q-4,q-6,...} = F+W_P.
(v) W_P is infinite; pick w in W_P other than p, p-2 and let W' = W\{w}. W'_P is still unbounded below, so 2N0+W'_P = P.
And Q is covered by 2N0+W_Q together with F+{p,p-2}. So C+W' = Z, and W is not a minimal complement to C. Contradiction.

The cases are exhaustive, so C is in no co-minimal pair. QED

## Why it works
To make each even element of C necessary, W must be infinite towards minus infinity in one parity class. The
negative part F forces two particular elements of W in that class, and these two already do all the work only that class can do.
So all the infinitely many other elements are individually removable, but they cannot all be removed: W has no minimal
subset that still works.

## What this does not answer
C is unbounded in both directions. The source's narrower question, whether a set (mN+A) u B u F' with B and F' finite
(its "eventually periodic" sets, bounded below) can have the same property, stays open here.

## Credit for parts 1 and 2
- Part 1: that C has a minimal complement already follows from Chen and Yang, SIAM J. Discrete Math. 26 (2012) 1532-1536,
  Theorem 1 (every set of integers unbounded above and below has one). Only the explicit complement is given here.
- Part 2: related to Zhou, arXiv:2010.12162, Proposition 2 (sets mN u F with F in one class mod m arise as minimal
  complements). There F is finite; here F is infinite, so the explicit proof is kept.
- Biswas and Saha, arXiv:1906.05837, Lemma 2.1, give a weaker separation: 2Z u {1} has a minimal complement but never arises as one.
