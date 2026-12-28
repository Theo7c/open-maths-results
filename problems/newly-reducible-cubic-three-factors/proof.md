# Question 1.9 of arXiv:2008.01222 has answer YES

Question (Illig, Jones, Orvis, Segawa, Spinale, arXiv:2008.01222v1, Question 1.9): is there f in Q[x] of degree 3
such that f is irreducible and f(f(x)) is a product of three distinct factors, each of degree 3?

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The theorem is [Lean-verified](lean/README.md). Not peer reviewed. Novelty and priority are not established.
The proof is by hand; `checks/verify_example.py` (sympy factorisation) and `checks/verify_independent.py` (exact fractions, no computer algebra system) confirm it separately.

**Theorem.** Let f(x) = -8/21 (9x^3 - 126x^2 + 581x - 896). Then f is irreducible over Q and

f(f(x)) = 64/21609 (12x^3 - 182x^2 + 903x - 1456)(36x^3 - 504x^2 + 2345x - 3633)(108x^3 - 1386x^2 + 5901x - 8351),

a product of three pairwise distinct irreducible cubics.

**Proof.** Put h = 14/3, lam = -24/7, n = 7/9, m = 14/9, u = 1/2. Expanding,
f(x) = lam((x-h)^3 - n(x-h) - m), and lam n (u^3 - u) = 1, h = lam m (u^3 - 1).

1. *f is irreducible.* f(h + t) = lam(t^3 - n t - m) = (lam/9)(9t^3 - 7t - 14), and 9t^3 - 7t - 14 is Eisenstein
   at 7. Fix a root t, let alpha = h + t (a root of f) and K = Q(t) = Q(alpha), [K:Q] = 3, with t^3 = n t + m.
2. *One root of f(x) = alpha in K.* f(h + ut) = lam(u^3 t^3 - n u t - m) = lam(u^3(n t + m) - n u t - m)
   = lam n (u^3 - u) t + lam m (u^3 - 1) = t + h = alpha. So y1 = h + t/2 satisfies f(y1) = alpha.
3. *The other two.* Write y = x - h. The roots y of lam(y^3 - n y - m) = alpha have sum 0, and any two of them,
   y and y', satisfy y^2 + y y' + y'^2 = n (subtract the two cubic equations and divide by y - y').
   So the other two are the roots of Y^2 + ut Y + (u^2 t^2 - n), i.e. Y = (-ut ± sqrt(4n - 3u^2 t^2))/2. In K,
   4n - 3u^2 t^2 = 28/9 - 3t^2/4 = [3/4 (t^2 + t - 14/9)]^2
   (expand and reduce with 9t^3 = 7t + 14: (9/16)(t^4 + 2t^3 - 19t^2/9 - 28t/9 + 196/81) = (9/16)(448 - 108t^2)/81).
   Hence the three roots of f(x) = alpha are
   y1 = 14/3 + t/2,  y2 = 49/12 + t/8 + 3t^2/8,  y3 = 21/4 - 5t/8 - 3t^2/8,
   all in K and pairwise distinct (1, t, t^2 is a basis).
4. *Factorisation.* Each y_i is irrational (f(y_i) = alpha is not rational), so its minimal polynomial q_i has degree 3,
   and q_i divides f(f(x)) because f(f(y_i)) = f(alpha) = 0. The q_i are distinct: if y_k = s(y_i) for an embedding
   s of K, then alpha = f(y_k) = s(f(y_i)) = s(alpha), so s = id and k = i. Three distinct monic irreducible cubics
   divide f(f(x)), which has degree 9, so f(f(x)) = (leading coeff) q1 q2 q3. The explicit cubics above are these
   (checked by multiplying out exactly; each has no rational root by the rational root test). ∎

**Remarks.** The section y1 = h + (alpha - h)/2 is affine in alpha. f is not in Z[x] and no scaling conjugate
f(cx)/c is (its x-coefficient -664/3 is invariant under such conjugation).
