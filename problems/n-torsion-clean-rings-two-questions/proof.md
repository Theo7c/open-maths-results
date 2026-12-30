# Two questions of Danchev and Matczuk on n-torsion clean rings

Status (30 December 2026): AI-written; reviewed by AI models only; not peer reviewed; novelty not established. Main statements checked in Lean 4 ([report](lean/REPORT.md)). See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md).

Labels: PROVED means a proof is written out here; CITED means taken from the named source; COMPUTED means checked by a program on the stated cases only.

Source: P. Danchev, J. Matczuk, *n-Torsion clean rings*, arXiv:1801.04182v1 (only arXiv version); Contemp. Math. 727 (2019) 71-82.
**Numbering:** this file uses the source's own numbers, **Questions 2 and 3 of arXiv:1801.04182v1**. v1 is the only arXiv version (abstract page checked 28 December 2026; no journal reference shown). The source's Question 1 is about M_n(F_{2^k}) and Question 4 asks for strongly n-torsion clean rings with n even. The journal text (Contemp. Math. 727) was not opened (the publisher's page refused access), so whether it renumbers or answers these questions is unknown.

Rings are associative with 1 ≠ 0. **Definition 1 of the source:** R is (strongly) n-torsion clean if every r in R is r = e + v with e² = e, v^n = 1 (and ev = ve), and n is the smallest natural number with this property. "Smallest" means least, not least under divisibility; the proofs use it that way.

- Question 2: "Let R be a strongly n-torsion clean ring. Is it true that n = exp(U(R))?" **Answer: yes** (Theorem A).
- Question 3: "Let R be an n-torsion clean ring. Is then necessary U(R) of finite exponent?" **Answer: no** (Theorem B).

## Part A. Strongly n-torsion clean implies n = exp U(R)

**Lemma 1** [CITED: source Lemma 2.1; short proof given]. If a = e + v, e² = e, ev = ve, v^n = 1, then (a^n − 1)((a − 1)^n − 1) = 0.
*Proof.* All of a, e, v commute. Since a(1−e) = v(1−e), we get a^n(1−e) = 1−e. Since (a−1)e = ve, we get (a−1)^n e = e. So the first factor kills 1−e, the second kills e, and the product kills (1−e) + e = 1. ∎

**Theorem 2** [PROVED]. Let n ≥ 1 and let R be any ring in which (a^n − 1)((a − 1)^n − 1) = 0 for all a. Then w^n = 1 for every unit w of R.

*Proof.* Write φ(x) = (x^n − 1)((x − 1)^n − 1), monic in Z[x] of degree 2n.

1. *A finite commutative subring.* Put a = 3·1: (3^n − 1)(2^n − 1)·1 = 0 with a nonzero integer coefficient, so c = char R is finite and nonzero (this is the argument of the source's Lemma 2.2(1)). Let w be a unit of R and S = (Z/c)[w], a commutative subring containing 1. As φ(w) = 0 and φ is monic, S is a finite Z/c-module, so S is finite. Hence w^i = w^j for some i < j, and as w is invertible in R, w^{j−i} = 1. So w has finite order and w^{−1} = w^{j−i−1} ∈ S is a unit of S.
2. *Local factors.* By the structure theorem for Artinian commutative rings (a finite commutative ring is Artinian), S = S_1 × … × S_m with each S_i a finite commutative local ring, maximal ideal J_i, residue field k_i of size q_i and characteristic p_i. The identity holds for all elements of S, so projecting, it holds in each S_i. Fix i and drop the index: from here on S denotes the local factor S_i.
3. *n-th powers on 1 + J.* Let j ∈ J. Then (−j)^n − 1 is a unit of S (n ≥ 1), so the identity at a = −j gives (−1 − j)^n = 1, that is (−1)^n (1 + j)^n = 1. For j = 0 this says (−1)^n = 1 in S. Therefore (1 + j)^n = 1 for every j ∈ J. (No parity assumption: if n is odd this step shows 2 = 0 in S.)
4. *q − 1 divides n.* In k, a field with q elements, every x satisfies x^n = 1 or (x − 1)^n = 1. The equation y^n = 1 has exactly g = gcd(n, q − 1) solutions in k, as k^* is cyclic of order q − 1. So q ≤ 2g. If g ≠ q − 1, then g is a proper divisor of q − 1, so 2g ≤ q − 1 < q, a contradiction. So q − 1 = g divides n. (Valid in every characteristic, and for q = 2.)
5. *Conclusion.* |S^*| = (q − 1)|J|, and |1 + J| = |J| is a power of p, since J has the filtration J ⊇ J² ⊇ … ⊇ J^m = 0 whose successive quotients are vector spaces over k; so |J| is coprime to q − 1. The finite abelian group S^* is therefore T × (1 + J) for a subgroup T with |T| = q − 1. By step 4, t^n = 1 for t ∈ T; by step 3, n-th powers are trivial on 1 + J. So S^* has exponent dividing n, and w^n = 1 in each factor, hence in the whole finite ring of step 1. (Alternatively, without the splitting: the prime-to-p part of the order of a unit b divides q − 1, hence n by step 4, and its p-part is the order of b^{q−1} ∈ 1 + J, which divides n by step 3.) ∎

**Theorem A** [PROVED]. If R is strongly n-torsion clean, then U(R) has finite exponent, equal to n.
*Proof.* Lemma 1 and Theorem 2 give s := exp U(R) finite with s | n. Every element of R is e + v with ev = ve and v a unit, and v^s = 1. So s has the property in the definition, and minimality of n gives n ≤ s. Hence n = s. ∎

**Corollary 3** [PROVED]. R is strongly n-torsion clean if and only if R is strongly clean and exp U(R) = n.
*Proof.* (⇒) Theorem A. (⇐) Every element has a strongly clean decomposition, whose unit is n-torsion, so R is strongly m-torsion clean for some m ≤ n; by Theorem A m = exp U(R) = n. ∎
This sharpens source Theorem 2.14 (finite exponent, no value).

**What the source already proves** [CITED; Lemma 2.1, Theorem 2.15, Theorem 2.4(4) and the remarks after Corollary 2.16 read in arXiv v1].
- Lemma 2.1 is our Lemma 1.
- Theorem 2.15 (n odd) says: R is strongly n-torsion clean ⇔ n = lcm(2^{k_1} − 1, …, 2^{k_t} − 1) and R is a subdirect product of copies of the fields F_{2^{k_i}} ⇔ R is clean, all unit orders are odd and at most n, and some unit has order n. Its statement and proof do not mention exp U(R).
- The source asserts the equality for odd n once, after Corollary 2.16: "For odd n, by Theorem 2.15, n=exp(U(R))", with no further argument. It does follow in two lines from condition (2): each coordinate image of a unit in F_{2^{k_i}} has order dividing 2^{k_i} − 1, hence dividing n; so every unit u satisfies u^n = 1 (its order is the l.c.m. of the coordinate orders, which divides n); thus exp U(R) | n, and minimality of n gives equality as in Theorem A. So **odd n is fully covered by the source** (this short step is left to the reader there). Note that the numerical bounds in condition (3) alone would not give it: orders bounded by n need not have l.c.m. n.
- For even n the source settles Question 2 only for particular rings and classes: M_2(F_2) (Example 1.5), M_3(F_2) (strongly 84-torsion clean, credited to P. Nielsen), Example 2.7, and further cases in Proposition 1.2(2) (rings with U(R) = 1 + J(R)) and Proposition 2.8 (subdirect products of fields).
- **Matrix rings, later work** [CITED, read]. Abyzov, Cohen, Danchev, Tapkin, arXiv:2112.14617v3, Corollary 6.20: M_k(F) is strongly exp(U(M_k(F)))-torsion clean for F a finite field of odd characteristic; they describe this as partially settling the question. Their Theorem 6.19, quoted from Abyzov and Tapkin (J. Algebra Appl. 21 (2022)), also gives n = exp U(M_k(F)) for every finite field F when n is even. This is our reading; the paper does not say it in these words. In detail (reading the apparent m/n in its statement as the matrix size): for even torsion parameter r, take the potent exponent r + 1; necessity gives exp U(M_k(F)) | r; every matrix ring over a finite field is strongly clean by Theorem 6.19 and its invertible-potent refinement, so the unit exponent itself works; minimality gives equality.
- **What is added here in Part A:** the case n even for arbitrary rings, by a uniform argument (Theorem 2) that also reproves odd n without the structure theory behind Theorem 2.15.

**Hand checks.**
- F_q: exponent q − 1. The bound is tight: for q = 7, n = 3, the solutions of x³ = 1 or (x−1)³ = 1 are {1,2,4} ∪ {2,3,5}, which misses 0 and 6. For q = 4, n = 3: works, odd n, characteristic 2.
- F_2 × F_3: exponent 2. n = 1 fails (not boolean). n = 2 works.
- Z/4: units {1, 3}, exponent 2. 0 = 1+3, 1 = 0+1, 2 = 1+1, 3 = 0+3, so n = 2; n = 1 fails.
- T_2(F_2): U = {I, I + E_12}, exponent 2. n = 1 fails; n = 2 (source Example 1.3).
- M_2(F_2): exponent 6 and strongly 6-torsion clean (source Example 1.5). It is 2-torsion clean but not strongly, so "strongly" is essential in Theorem A.

## Part B. An n-torsion clean ring whose unit group has infinite exponent

Let F be a finite field with q elements, characteristic p. Set t = 2 if p ≤ 3 and t = 1 if p ≥ 5, so p^t ≥ 4, and N = (q − 1)p^t. (For F = F_2, N = 4.) Then x^N − 1 = (x^{q−1} − 1)^{p^t}, in which every element of F^* is a root of multiplicity p^t ≥ 4.
(★) So a square matrix U over F killed by a product of at most 4 linear factors x − λ, λ ∈ F^*, satisfies U^N = 1.

**Lemma 4** [PROVED]. Let k ≥ 1. Fix the first k − 1 columns of a k × k matrix T over F so that T_{j+1,j} = 1 and T_{ij} = 0 for i > j + 1. For every monic f of degree k there is exactly one last column making T similar to the companion matrix of f. Its entry T_{kk} is the one that gives T the trace of the companion matrix.
*Proof.* In V = F[x]/(f) let g_1 = 1 and g_{j+1} = x g_j − Σ_{i≤j} T_{ij} g_i for j < k. Each g_j is monic of degree j − 1, so they form a basis of V. In this basis multiplication by x has the given first k − 1 columns, and it has some last column. This gives existence. For uniqueness, if T is similar to the companion matrix of f then f(T) = 0; let G_j(x) be the polynomials given by the same recursion. Then e_j = G_j(T)e_1, and f(T)e_1 = 0 expresses T e_k in terms of e_1, …, e_k. The trace is a similarity invariant and the other diagonal entries are fixed. ∎
So: if the first k − 1 columns are fixed and T_{kk} is chosen to give the right trace, then the entries T_{1k}, …, T_{k−1,k} can be chosen (uniquely) to realise f.

**Proposition 5** [PROVED]. Every square matrix A over F, of any size, is A = E + U with E² = E and U^N = 1.

*Proof.* The property is invariant under similarity and under block-diagonal sums. By the rational canonical form we may take A to be the companion matrix of a monic f of degree k. Let τ be its trace. We build T = E + U as in Lemma 4.

*k = 1.* A = (τ). If τ ≠ 0 take E = 0, U = τ. If τ = 0 take E = 1, U = −1.

*k ≥ 3.* Index blocks partition {1, …, k} into intervals:
- k odd: E-blocks {1}, {2,3}, {4,5}, …, {k−1,k}; U-blocks {1,2}, {3,4}, …, {k−2,k−1}, {k}.
- k even: E-blocks {1}, {2}, {3,4}, …, {k−1,k}; U-blocks {1,2,3}, {4,5}, …, {k−2,k−1}, {k}.

Each pair (j, j+1) of neighbours lies in exactly one block, of exactly one of the two families. Let E be block diagonal: ε ∈ {0, 1} on {1}, 0 on {2} (k even), and [[0,0],[1,1]] on each pair. Each block is idempotent, so E² = E. Let U' be the (k−1) × (k−1) block-diagonal matrix with a lower unipotent Jordan block (1 on the diagonal and just below it) on each U-block other than {k}, and

    U = [ U'  w ]
        [ 0   u ]      with w ∈ F^{k−1} arbitrary and u ∈ F^*.

The blocks of U' have size at most 3, so (U' − 1)³ = 0, and hence (U − 1)³(U − u) = 0: the matrix U − u maps everything into the first k − 1 coordinates, where U acts as U'. By (★), U^N = 1.

Now T = E + U has first k − 1 columns as in Lemma 4 (subdiagonal entries all 1, nothing below them), and they depend only on ε. The trace of T is ε + u + (a constant depending only on k). Every element of F is ε + u with ε ∈ {0,1}, u ∈ F^*: use u = s if s ≠ 0, and 0 = 1 + (−1). So we can make the trace τ. The last column of E is (0, …, 0, 1)^T, so T_{ik} = w_i for i < k is free. By Lemma 4 a suitable w makes T similar to A.

*k = 2, and q ≥ 3 or τ = 1.* Take E = [[0,0],[1,1]], U = [[v, w],[0, u]] with v, u ∈ F^*. Then (U − v)(U − u) = 0, so U^N = 1 by (★). The trace of E + U is 1 + v + u. If q ≥ 3, any s ∈ F is v + u with v, u ≠ 0 (choose v ∉ {0, s}); if q = 2, v = u = 1 gives trace 1. The entry w is free, so Lemma 4 applies.

*k = 2, q = 2, τ = 0.* Then A is [[0,c],[1,0]]. If c = 1 then A² = 1; take E = 0, U = A. If c = 0 take E = 1 (the identity matrix) and U = A + 1, with U² = A² + 1 = 1. ∎

**Theorem B** [PROVED]. Let F be a finite field and R = ∏_{k≥1} M_k(F). Then R is n-torsion clean for some n ≤ N = (q − 1)p^t, but U(R) contains an element of infinite order. In particular U(R) does not have finite exponent.
*Proof.* Apply Proposition 5 in each coordinate: every r ∈ R is e + v, e² = e, v^N = 1. So the set of exponents that work is nonempty and has a least element n ≤ N. Let v_k = 1 + Z_k, Z_k the nilpotent k × k Jordan block. If v_k^m = 1 with m ≥ 1, then Z_k is a root of (1 + x)^m − 1, a nonzero polynomial of degree m, while the minimal polynomial of Z_k is x^k; so m ≥ k. Hence (v_k)_k has infinite order. ∎

For F = F_2 this says ∏_k M_k(F_2) is n-torsion clean with n ≤ 4.

**Corollary 6** [PROVED]. U(R') can also be a torsion group of infinite exponent: take the subring R' of R of all sequences (a_k) for which there are λ ∈ F and k_0 with a_k = λ·1 for all k ≥ k_0.
*Proof.* R' is a subring. Decompose the finitely many other coordinates by Proposition 5, and in the tail use λ = 0 + λ if λ ≠ 0 and 0 = 1 + (−1) if λ = 0; the parts lie in R' and the units are N-torsion (−1 and λ are in F^*, and (q−1) | N). A unit of R', an element of U(R'), is determined by finitely many elements of finite groups, so has finite order. The units equal to v_k in place k and 1 elsewhere have unbounded orders. ∎

**Relation to Theorem A.** Neither ring is strongly m-torsion clean for any m, by Theorem A.

**Hand check, F_2, k = 3.** ε free, E = [[ε,0,0],[0,0,0],[0,1,1]], U = [[1,0,w_1],[1,1,w_2],[0,0,1]], T = [[1+ε,0,w_1],[1,1,w_2],[0,1,0]]. Its characteristic polynomial (char 2) is
x³ + ε x² + (1 + ε + w_2) x + (w_2(1+ε) + w_1). As (ε, w_1, w_2) runs over the 8 triples, each of the 8 monic cubics occurs exactly once. U − 1 = [[0,0,w_1],[1,0,w_2],[0,0,0]] has cube 0, so U⁴ = 1.

### Second route, by citation

Abyzov, Cohen, Danchev, Tapkin, arXiv:2112.14617v3, **Theorem 1.3** covers every F_q with q ≥ 4 (even q included): every matrix is an idempotent plus a unit u with u^lcm(q−1,2) = 1. So the matrix step was already known for q = 2 (Cîmpean-Danchev/Šter) and all q ≥ 4; only q = 3 of Proposition 5 is not matched by the sources read, and the product step for q ≥ 4 follows at once from Theorem 1.3. The negative answer to Question 3 is therefore a near-immediate consequence of known results.

The case F = F_2 of Proposition 5 also follows from a published theorem.
- [CITED, statement seen only second-hand] J. Šter, Linear Algebra Appl. 544 (2018) 339-349: every matrix over Z_2 is E + M with E idempotent and M⁴ = 0. The article itself was not opened (the publisher's page refused access); the statement is as quoted by Shitov, arXiv:1904.10911 (read): "M_n(Z_2) is a nil-clean ring of index at most 4".
- [CITED, read] A. Cîmpean, P. Danchev, arXiv:1912.01104, Theorem 2.1 and its proof: from Šter, A = (1 + E) + (1 + M) with (1 + M)⁴ = 1, for every size of matrix. The product ring is not formed there.
- [CITED, read] Abyzov, Cohen, Danchev, Tapkin, arXiv:2112.14617v3, Theorem 1.5: for odd q > 3, every M_k(F_q) is (q − 1)-torsion clean. So ∏_k M_k(F_q) is (q − 1)-torsion clean exactly (least n for the product is at least that of a factor). This gives a sharper bound than Proposition 5's bound for those q.

So the matrix input for Question 3 was known (except for q = 3). Passing to the product is not new either: [P. Danchev, *A generalization of π-regular rings*](https://doi.org/10.3906/mat-1808-74) (2019), Example 2.13 ([author copy](https://www.researchgate.net/publication/332045625_A_generalization_of_-regular_rings)) records ∏ M_k(F₂) as a nil-clean ring, crediting [J. Šter](https://doi.org/10.1016/j.laa.2018.01.015), Linear Algebra Appl. 544 (2018), Examples 3.1 and 3.2 and the bound (A − E)⁴ = 0 for every size. Over F₂ the negative answer to Question 3 is therefore a consequence of these results, which the Lean proof verifies.

## Exact value over F_2
- The exact n for ∏_k M_k(F_2) is 4 [CITED lower bound; upper bound PROVED here]. The source (p. 12) reports a SageMath check by C. Lomp that M_4(F_2) has exact value 4; it was not rerun here. The product maps onto M_4(F_2) by a coordinate projection, so n ≥ 4, and Proposition 5 gives n ≤ 4. Cîmpean-Danchev Theorem 2.1 also states "exactly 4-torsion clean" for sizes 4, 12, 20, …. The same holds for the ring R' of Corollary 6 with F = F_2.

## Not claimed
- Questions 1 and 4 of the source.
- Novelty. See [PRIOR-ART.md](PRIOR-ART.md) for what was searched.

## Computer check of small cases [COMPUTED]
`checks/check_prop5.py` (pure Python; output in `checks/check_prop5-output.txt`) was run on 28 December 2026 on a Linux desktop (0.21 s). For q = 2 (k ≤ 6, N = 4), q = 3 (k ≤ 4, N = 18) and q = 5 (k ≤ 3, N = 20) it built E and U by the Proposition 5 recipe for every choice, checked E² = E, U^N = 1, that E + U is cyclic (e_1 a cyclic vector), and that the characteristic polynomials of E + U cover every monic f of degree k (each exactly once for q = 2, k ≥ 3). All PASS. The script checks the construction of E and U and which monic companion polynomials are covered, on these sizes only; the general proof is on paper and does not rely on it.
