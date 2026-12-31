# A closed, openly Eulerian set of density 0 whose closure has measure close to 1

Answers (Q2) of L. Demangos and I. Longhi, *Densities on Dedekind domains, completions and Haar measure*, arXiv:2009.04229v6 (Math. Z.), negatively in both forms.
Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). Lean-verified ([details](lean/README.md)): Theorem 1(a) for the stated Dedekind domains, 1(b) for every global Dedekind domain (bounded shapes), and Theorem 2 for D = Z, n = 1; the remarks are not. Not peer reviewed. Novelty and priority are not established.

## Setting (definitions from the source)
D is a Dedekind domain satisfying their Assumption: D is countable and all nonzero ideals have finite index. Assume D has infinitely many nonzero primes. D^ = prod_p D_p is the profinite completion, mu is Haar measure on D^^n with total mass 1, and X^ is the closure of X in D^^n. ||a|| = |D/a|.
- X in D^n is **almost closed** if X and X^ ∩ D^n are "close": the closure of their symmetric difference has measure 0. A closed X (X = X^ ∩ D^n) is almost closed, since the difference is empty.
- X(p) is the closure of the image of X in D_p^n. X is **openly Eulerian** if X^ = prod_p X(p) and every X(p) is open. This is the case of **openly Eulerian type** where every block T_i of the partition of the primes is a single prime.
- A **global** Dedekind domain is a ring of S-integers of a global field F, S finite and nonempty, containing the archimedean places. Put F_S = prod_{v in S} F_v and N(r) = prod_{v in S} |r|_v for r in F*. Asymptotic density with respect to B in F_S^n is the limsup/liminf of |X ∩ rB| / |D^n ∩ rB| as min_v |r|_v -> infinity. The source requires (B1) |D^n ∩ rB| = (c+o(1)) N(r)^n with c > 0, and a translation condition (B2). Their standard examples (products of unit balls of norms) are bounded.

## Theorem 1
Let n >= 1 and 0 < eps < 1.

(a) Let D be as above, and for each j let E_j be a subset of D^n containing no set c + bD^n (c in D^n, b a nonzero ideal). Then there is a closed, openly Eulerian X in D^n with mu(X^) >= 1 - eps, all of whose points are values k_j with k_j not in E_j (for j in some subset of N).

(b) If D is global, there is a closed, openly Eulerian X in D^n with mu(X^) >= 1 - eps and |X ∩ rB| = O(1 + log N(r)) (for N(r) >= 1) for every bounded B. So X has asymptotic density 0 for every bounded B satisfying (B1), while mu(X^) >= 1 - eps.

So for every global Dedekind domain and every n, mu(X^) need not be the upper asymptotic density of X, nor its density.

A bounded shape satisfying both (B1) and (B2) exists in every global field: a product of local norm balls (source, Remark 4.10).

### Construction
Enumerate the basic open sets c + aD^^n (c in D^n, a a nonzero ideal; countably many) as B_1, B_2, ..., and enumerate D^n as z_1, z_2, .... Start with K_0 empty and C_0 = D^^n. At stage j >= 1, C_{j-1} = prod_p U_p with all U_p clopen and U_p = D_p^n except at finitely many "used" primes, and K_{j-1} is a finite subset of D^n ∩ C_{j-1}.

1. *Keep.* If B_j ∩ C_{j-1} is nonempty, it is open (C_{j-1} is clopen). By density of D^n in D^^n it contains some c' in D^n, hence also c' + bD^n for some nonzero ideal b. Choose k_j in (c' + bD^n) \ E_j and set K_j = K_{j-1} ∪ {k_j}. Otherwise K_j = K_{j-1}.
2. *Exclude.* If z_j is in C_{j-1} but not in K_j, choose an unused prime p and an exponent e so large that ||p||^{en} >= 2^j/eps and z_j is not congruent to k mod p^e for each of the finitely many k in K_j. This is possible because z_j - k is nonzero and the intersection of the p^e is 0. Set U_p = D_p^n \ (z_j + p^e D_p^n), and C_j = C_{j-1} intersected with this condition. Otherwise C_j = C_{j-1}.

Then K_j lies in C_j: k_j is in C_{j-1} by step 1, and the condition added in step 2 holds on all of K_j. Each prime is used at most once.

Let C = ∩ C_j = prod_p U_p, where U_p = D_p^n if p is never used. Let X = D^n ∩ C and K = ∪ K_j.

### Proof of (a)
**X = K.** For i >= j, K_j ⊂ K_i ⊂ C_i, and the C_i decrease, so K ⊂ C and K ⊂ X. Conversely let z = z_j be in X. Then z is in C_{j-1}. If z were not in K_j, stage j would exclude it from C_j, which contains C. So z is in K.

**X^ = C.** C is closed, so X^ ⊂ C. Let B_j be a basic open set meeting C. It meets C_{j-1}, which contains C, so k_j was chosen, and k_j is in B_j ∩ K = B_j ∩ X. So X meets every basic open set that meets C, and X is dense in C.

**Closed.** X^ ∩ D^n = C ∩ D^n = X.

**Openly Eulerian.** Every U_p is clopen, and nonempty since ||p||^{en} > 1. The projection of C = X^ to D_p^n is U_p. X^ is compact, so this projection is the closure X(p) of the image of X. Hence X(p) = U_p is open and X^ = prod_p X(p).

**Measure.** The prime used at stage j has mu_p(U_p) = 1 - ||p||^{-en} >= 1 - eps 2^{-j}. By the product formula (source, Cor. 4.2), mu(X^) >= prod_j (1 - eps 2^{-j}) >= 1 - eps. ∎(a)

### Proof of (b)
For k in F_S^n let H(k) = prod_{v in S} max_i |k_i|_v. Let E_j = {k in D^n : H(k) < 2^j}. We show that E_j contains no c' + bD^n. D is a cocompact lattice in F_S (CITED, standard), so F_S = D + K with K compact. Take a point of F_S that is large at every v in S and write it as s + k with s in D and k in K; the local coordinates of k are uniformly bounded, so some s in D has |s|_v > 1 for all v in S. The sets E_j are then used in the construction of 1(a). Take 0 ≠ a in b and k(m) = c' + a s^m (1,...,1). Every coordinate satisfies |k(m)_i|_v -> infinity for every v in S, so H(k(m)) -> infinity. So we may choose H(k_j) >= 2^j.

Let B be bounded, |b_i|_v <= R_v for b in B, and R = prod R_v. If k is in rB then max_i |k_i|_v <= |r|_v R_v for each v, so H(k) <= R N(r). Since X = {k_j}, |X ∩ rB| <= #{j : 2^j <= R N(r)} = O(1 + log N(r)). Divide by |D^n ∩ rB| = (c+o(1)) N(r)^n, with N(r) -> infinity. The quotient tends to 0. ∎

**Remarks.**
- For D = Z, n = 1 the set satisfies |X ∩ [-N,N]| = O(log N). The same holds in N, and sum over nonzero k in X of 1/|k| converges, so logarithmic and analytic densities are 0 too.
- Consistency with the source: Prop. 6.18 (Poonen-Stoll type) is not contradicted, because the Poonen-Stoll condition (ps) fails for X. If it held, the density would be mu(X^). The source's proposition on sets with d^+(X) = mu(X^) (Proposition 6.4 in v6) has a hypothesis on d^+(X) that fails here. "Openly" is used exactly as defined (each X(p) open).
- Upper Buck density satisfies the source's axioms and always equals mu(X^), so no X can have density 0 for *every* density in their sense. The question is about asymptotic density.

## Theorem 2 (D = Z, n = 1): the density is almost unconstrained
For every A ⊂ Z and 0 < eps < 1 there is a closed, openly Eulerian X ⊂ Z with mu(X^) >= 1 - eps such that X Δ A has upper asymptotic density at most eps (counting in [-T,T]).

*Proof.* Run the construction with |k_j| >= 2^j, but at stage j exclude z_j only if also z_j is not in A. Choose the modulus q_j = p^e with, in addition, q_j >= 2|z_j| and q_j >= 2^{j+1}/eps. The proofs that K ⊂ X, X^ = C, X is closed and openly Eulerian, and mu(X^) >= 1 - eps never used that all non-kept points are excluded, so they still hold. A point of X \ A is in K, which has density 0. A point x of A \ X was excluded at some stage j, and x ≠ z_j because z_j is not in A. So x = z_j + q_j t with t ≠ 0, and |x| >= q_j|t| - |z_j| >= q_j|t|/2. For each j at most 4T/q_j such x lie in [-T,T]: if
q_j > 2T there are none, since |x| >= q_j/2 > T; if q_j <= 2T, then t runs over the integers in an interval of length 2T/q_j >= 1, at
most 2T/q_j + 1 <= 4T/q_j of them. The total is at most 4T sum_j eps 2^{-j-1} = 2T eps. Divide by 2T+1. ∎

So the lower and upper densities of X are within eps of those of A. In particular closed openly Eulerian sets of measure close to 1 may have density near any chosen value, or no density.

## What was already known or implicit (credit)
- **A related example by F. Araújo**, *Sarnak's program for Erdos sieves I*, arXiv:2602.24031v1 (27 Feb 2026), Proposition 3.24. Let S be the union of the intervals ]2^{2^{2i}}, 2^{2^{2i+1}}] and remove the classes i*1_S(i) + p_i^4 Z. He shows the remaining set has no logarithmic density; he does not mention Q2 or Eulerian sets. A footnote there credits an independent example to the user "Leeham", found with a language model. Araújo's example implicitly answers the density form over the integers: with symmetric intervals (admissible by the source's Remark 4.10), the corresponding sieved set in Z is closed and openly Eulerian with measure prod_i (1 - p_i^-4) > 0 but has no density (checked in the AI review of 31 December 2026). It was not found to answer the upper-density form. Theorem 1 gives a direct counterexample to both.
- **The source's remark** (find a closed X and a density d with d(X) ≠ mu(X^)) has a very short answer, essentially noted by Araújo (his remark that no Erdős sieve has weak light tails for every Følner sequence). Take the squarefree integers X and intervals I_N of length N with no squarefree number (Chinese remainder theorem). Limsup/liminf of |Y ∩ I_N|/|I_N| satisfies (Dn1)-(Dn7), gives d(X) = 0, and mu(X^) = 6/pi^2. Theorem 1 gives such an example for ordinary asymptotic density.
- Using primes to remove integers one at a time is classical (Gundlach-Klüners, arXiv:2407.08438, §3). The source's own counterexample 1 uses powers of one fixed element, not successive distinct primes; credit it for the related small-measure covering idea only. The added step here is protecting a sparse set that is dense in the final product.
