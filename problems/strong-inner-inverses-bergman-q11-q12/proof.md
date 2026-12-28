# Bergman's Questions 11 and 12 on strong inner inverses

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Theorems 1 and 2 are [Lean-verified](lean/README.md), Theorem 1 with a different ring from the one below. Not peer reviewed. Novelty and priority are not established.
Source: G. M. Bergman, *Strong inner inverses in endomorphism rings of vector spaces*, Publ. Mat. 62 (2018) 253-284, arXiv:1611.00972. Read: arXiv v2 TeX, and Questions 11 and 12 in the journal PDF.

Rings are unital; "regular" means von Neumann regular; maps are written on the left. For elements x, y and j >= 1 put (the journal's relations (3))

    A_j : x y^j x^j = y^(j-1) x^j        B_j : y^j x^j y = y^j x^(j-1).

y is a *strong inner inverse* of x if all A_j, B_j hold. CITED (Bergman, Lemma 1, equations (2)-(3), and Definition 3): this is equivalent to
x^i y^j x^k = y^(j-i) x^j y^(j-k) for all 0 <= i,k <= j. We use two instances:

    (1) x y x = x        (2) x^(j-1) y^j x^j = y x^j   (j >= 1).

For self-containedness, (2) follows from the A's: x^i y^j x^j = y^(j-i) x^j by induction on i, since
x^(i-1)(x y^j x^j) = (x^(i-1) y^(j-1) x^(j-1)) x = y^(j-i) x^(j-1) x. Take i = j-1.

Question 12 is answered by Theorem 2, proved in Section 2. Question 11 was answered earlier, with a stronger (unit-regular) example, by [claim C2110 of yin-math-research](https://github.com/vtejdn/yin-math-research/blob/5372d5b160102561c2f3ee8da614cf7314ed1367/mathematics/claims/Yin_C_A2110_v1.md) (27 December 2026); Theorem 1 is a different construction.

> **Theorem 1 (Question 11: no; another example).** For every finite field F there are a countable regular F-algebra R, a subring of a direct product of full matrix rings over F, and x in R, such that the image of x in every Pierce stalk of R has a strong inner inverse, but x has no strong inner inverse in R. In fact no w in R satisfies x w x = x and x^(j-1) w^j x^j = w x^j for all j >= 1.
>
> **Theorem 2 (Question 12: every subset).** Let K be a field and S any subset of {A_j, B_j : j >= 1}. There are a direct product R of full matrix rings over K and x, y in R that satisfy every relation in S and no other A_j or B_j.

## 1. The two-chain space

K is a field, p >= 0, q >= 1. V = V_{p,q} has basis a_1..a_p, b_1..b_q, b+. Write a_{p+1} = b_{q+1} = b+. Define

- x: a_h -> a_{h+1} (h <= p), b_h -> b_{h+1} (h <= q), b+ -> 0;
- y ("step down"): a_h -> a_{h-1} for 2 <= h <= p+1, a_1 -> 0, b_h -> b_{h-1} for 2 <= h <= q, b_1 -> 0.

If p >= 1 then y b+ = a_p; if p = 0 then y b+ = 0. So y^i b+ = a_{p+1-i} for i <= p, and 0 for i > p.

**Lemma 1 (PROVED; COMPUTED over F_2 for 0<=p<=10, 1<=q<=10, `check.py`).** On V_{p,q}: if p < q the only relation that fails is A_{p+1}; if p > q the only one that fails is B_{q+1}; if p = q none fails.

*Proof.* The span of a_1..a_{p+1} is stable under x and y, which act as up and down shifts of one chain.
There x^j a_h = a_{h+j} if h+j <= p+1, else 0. If it is 0, both sides of A_j kill a_h; otherwise both sides give a_{h+1}.
For B_j on a_h: if h = 1 the left side is 0, and the right side is y^j a_j or 0, so 0; if h >= 2 then x^j y a_h = x^j a_{h-1} = x^(j-1) a_h, so the sides agree. So all relations hold there. It remains to test b_h, 1 <= h <= q.

A_j on b_h. If h+j <= q, no b+ is met and both sides are b_{h+1}. If h+j > q+1, then x^j b_h = 0 and both sides are 0. If h+j = q+1, then x^j b_h = b+ and we compare x y^j b+ with y^(j-1) b+. For j <= p both are a_{p+2-j}. For j = p+1 the left is 0 and the right is a_1 (or b+ if p = 0), which is not 0. For j > p+1 both are 0. The case j = p+1 needs h = q-p >= 1, that is p < q.

B_j on b_h. If h >= 2, then x^j y b_h = x^j b_{h-1} = x^(j-1) b_h, so the sides agree. If h = 1 the left is 0 and the right is y^j x^(j-1) b_1. For j <= q this is y^j b_j = 0. For j = q+1 it is y^(q+1) b+, nonzero exactly when q+1 <= p. For j > q+1 it is 0. QED

**Lemma 2 (PROVED).** For p, q >= 1, x has a strong inner inverse in End(V_{p,q}).

*Proof.* Say p <= q. Put a'_h = a_h - b_{q-p+h} for 1 <= h <= p. Then x a'_h = a'_{h+1} for h < p and x a'_p = b+ - b+ = 0. So V is the direct sum of the x-chains a'_1..a'_p and b_1..b_q, b+, and the down shift on each is a strong inner inverse (first part of the proof of Lemma 1). If p > q, exchange the letters. QED

**Lemma 3 (PROVED; COMPUTED exhaustively over F_2 for (1,2),(2,1),(1,3),(3,1)).** Let p, q >= 1, p != q, and let w in End(V_{p,q}) satisfy (1) and (2) with w in place of y. Then the coefficient of a_p in w b+ is 0 if p < q and 1 if p > q.

*Proof.* Let c, d be the coefficients of a_p, b_q in w b+. As b+ = x b_q, (1) gives x w b+ = b+. Comparing b+-coefficients, c + d = 1.
Let p < q. Then b+ = x^q b_1, so (2) with j = q gives w b+ = x^(q-1) w^q b+, in im x^(q-1). Here x^(q-1) b_1 = b_q, x^(q-1) b_2 = b+ if q >= 2, and x^(q-1) a_h is b+ or 0 because 1+(q-1) >= p+1. So im x^(q-1) lies in span(b_q, b+), and c = 0. If p > q, by symmetry d = 0, so c = 1. QED

## 2. Theorem 2

PROVED. For each relation rho not in S take a block (matrix ring, x, y) in which rho is the only relation that fails:

- rho = A_j, j >= 1: End V_{j-1,j} (Lemma 1, p < q);
- rho = B_j, j >= 2: End V_{j,j-1} (Lemma 1, p > q);
- rho = B_1: the ring K with x = 0, y = 1. All A_j read 0 = 0, B_1 reads 0 = 1, and B_j for j >= 2 reads 0 = 0.

Let R be the product of these blocks (if S contains all relations, take R = K, x = y = 0). A relation holds in a product exactly when it holds in every factor. So precisely the relations in S hold. QED

**What this covers.** "Ring" in Question 12 is unrestricted, so this answers it as asked. The rings found are direct products of full matrix rings over any prescribed field, so the answer is also "every subset" within von Neumann regular rings. Letting R act on the direct sum of the blocks' spaces, the same x, y lie in End_K(W): W is finite-dimensional if S omits finitely many relations and countable-dimensional otherwise. Not covered: smaller classes such as commutative rings, where arbitrary subsets cannot in general be realised (though fields occur among the blocks).

## 3. The ring R of Theorem 1

Let F be a finite field. For m >= 1, M_m = End(F^m) with basis v_1..v_m, and v_m^* is the last coordinate function. P = product of all M_m, a regular ring. In P take X = (v_h -> v_{h+1}, v_m -> 0)_m, Y = (v_h -> v_{h-1}, v_1 -> 0)_m and E = (v_m v_m^*)_m.

**Step 1 (PROVED). A countable regular subring.** There is a countable regular subring P0 of P containing F, X, Y, E. Start with the countable subring they generate; repeatedly adjoin one inner inverse in P for each element and take the subring generated; take the union.

**Step 2 (PROVED). Making corner entries converge.** For s in P0 let s[m] = v_m^* s_m v_m in F. P0 is countable and F is finite. So by a diagonal argument there is an infinite set N' of positive integers along which s[m] is eventually constant for *every* s in P0. Call the eventual value L(s).

Choose p_n, q_n in N' (n >= 1), both tending to infinity, with p_n < q_n for n even and p_n > q_n for n odd. (If N' = {c_1 < c_2 < ...}, take (c_n, c_{n+1}) or (c_{n+1}, c_n).)

**Step 3 (PROVED). Definition of R.** Let V_n = V_{p_n,q_n} over F, Q = product of all End(V_n), D = direct sum of all End(V_n), an ideal of Q. Identify span(a_1..a_{p_n}) with F^{p_n} and span(b_1..b_{q_n}) with F^{q_n}. For s in P0 let s^A in Q act on the a-part of V_n as s_{p_n} and as 0 on the b's and b+; let s^B act on the b-part as s_{q_n} and as 0 on the a's and b+. Let G = {s^A + t^B : s, t in P0}.

Consider sequences of vectors u = (u_n), u_n in V_n, and of functionals v = (v_n), v_n in V_n^*. Let a = (a_{p_n}), b = (b_{q_n}), e = (b+), with coordinate functionals a^*, b^*, e^*. Put

    U  = { s^A a + t^B b + c e : s,t in P0, c in F },     U* = { a^* s^A + b^* t^B + c e^* : s,t in P0, c in F }.

These are F-spaces; GU lies in U and U*G lies in U*. For v in U* and u in U the scalar sequence vu is a sum of terms (s s')[p_n], (t t')[q_n] and constants (cross terms vanish), so by Step 2

    (3)  vu is eventually constant; write <v,u> in F for its eventual value.

Let J0 be the additive span of the products uv = (u_n v_n) in Q, u in U, v in U*. Define **R = D + G + J0**.

*R is a subring:* GG lies in G, and GJ0 and J0G lie in J0. By (3), (uv)(u'v') = u(vu')v' differs from <v,u'> u v' by an element of D. Also 1 = 1^A + 1^B + e e^* lies in R. R is countable since F, P0 and D are.

*Elements:* x = X^A + X^B + e a^* + e b^* and y = Y^A + Y^B + a e^* lie in R. Their n-th components are the x and y of Section 1 on V_{p_n,q_n}.

**Step 4 (PROVED). R is regular.** We use the standard fact: if J is an ideal of R, R/J is regular and every element of J has an inner inverse in J, then R is regular. (Given r, pick z with r' = r - rzr in J and z' with r'z'r' = r'. Then r = rzr + (r - rzr) z' (r - rzr) lies in rRr.) D is a direct sum of matrix rings, so it is regular. So it suffices that T = R/D is regular. Let J = (D + J0)/D, an ideal of T.

- *T/J is regular.* (s,t) -> s^A + t^B induces a surjective unital ring homomorphism P0 x P0 -> R/(D+J0) = T/J (unital because 1 - 1^A - 1^B = e e^* is in J0). Images of regular rings are regular.
- *J is regular.* Let U', U*' be U, U* modulo eventually zero sequences. Then < , > is a well-defined pairing of U*' with U', and (u,v) -> uv mod D is well defined and bilinear on U' x U*'.

  *The pairing is nondegenerate.* Let u = s^A a + t^B b + c e be not eventually zero. If c != 0, then <e^*,u> = c != 0. If s^A a is not eventually zero, choose z in P0 with (sE)z(sE) = sE. Evaluating the p_n-th component at v_{p_n} gives (s^A a) (a^* z^A s^A a) = s^A a. So a^* z^A s^A a is not eventually zero, that is <a^* z^A, u> != 0. Use t and b in the same way. On the other side, if v = a^* s^A + ... with a^* s^A not eventually zero, choose z with (Es)z(Es) = Es; then <v, z^A a> != 0. The b and e cases are the same.

  Now let j in J be nonzero, j = u_1 v_1 + ... + u_r v_r mod D with r minimal. Then the u_k are linearly independent in U' and the v_k in U*' (a dependence would shorten the sum). By nondegeneracy there are v'_i in U*, u'_i in U with <v'_i,u_k> = <v_i,u'_k> = delta_ik. (The map U*' -> F^r, v -> (<v,u_k>)_k, is onto: otherwise some nonzero combination of the u_k pairs to 0 with everything. The other side is the same.) Put j' = sum u'_k v'_k. Then j j' j = sum over i,k,l of u_i <v_i,u'_k> <v'_k,u_l> v_l = sum u_i v_i = j. QED

**Step 5 (PROVED). y is a strong inner inverse of x modulo D.** By Lemma 1, for fixed j the relations A_j and B_j can fail on V_{p_n,q_n} only if min(p_n,q_n) + 1 = j, which happens for finitely many n. So each relation holds in T = R/D.

**Step 6 (PROVED). All Pierce stalks.** A Pierce stalk is R/I with I maximal among proper ideals generated by central idempotents. Let 1_n in D be the identity of End(V_n), a central idempotent of R.

- *Some 1_n is not in I.* Then I + 1_n R is generated by central idempotents and is larger than I, so it is R. Write 1 = i + 1_n r with i in I. Multiplying by 1 - 1_n gives 1 - 1_n = i(1 - 1_n) in I. So R/I is a quotient of R/(1-1_n)R = End(V_n). The image of x is that of x_n, which has a strong inner inverse by Lemma 2.
- *Every 1_n is in I.* Then D = sum of the 1_n R lies in I, so R/I is a quotient of T, and the image of y is a strong inner inverse of the image of x by Step 5.

Relations pass to quotients, so nothing need be known about the central idempotents of T; any unexpected ones are covered by the second case.

**Step 7 (PROVED). x has no strong inner inverse in R.** Suppose w in R satisfies (1) and (2) with x. Write w = d + g + sum u_k v_k with d in D, g in G, u_k in U, v_k in U*. For large n, d_n = 0, and g_n b+ = 0. So the coefficient of a_{p_n} in w_n b+ is the sum of (a^* u_k)_n (v_k e)_n, which is eventually constant by (3), since a^* is in U* and e is in U. But w_n satisfies (1) and (2) with x_n in End(V_n), so by Lemma 3 this coefficient is 0 for every even n and 1 for every odd n. Contradiction. QED

This proves Theorem 1.

## 4. Remarks

- x does have a strong inner inverse in the full product Q (Lemma 2 in each coordinate). The obstruction is that R only allows eventually constant corner coefficients.
- The pairs (x_n, y_n) have the shape Bergman suggested: exactly one relation fails in each matrix ring, a different one each time for the choice {p_n,q_n} = {c_n,c_{n+1}}.
- Infinite F is not claimed for Theorem 1: Step 2 uses that F is finite. Question 11 does not need it.
