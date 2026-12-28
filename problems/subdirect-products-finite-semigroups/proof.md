# Subdirect products C x S with S finite

Status: AI-written proof, full resolution (candidate) of the two questions below, checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed. Novelty and priority are not established. For one case (rank 1, S regular) this written proof cites a published theorem. A separate Lean proof, listed on the problem page, proves Theorems A and B and the answers to both questions, including that case. It verifies the theorems, not this text step by step, and its arguments differ in places. It does not cover the third closing question or the "smallest example" remark. Claude Sonnet and Gemini Helium checked that its statements match the questions and theorems here.

Answers the first two closing questions of Clayton-Reilly-Ruskuc, arXiv:2404.18122v1, Section 5 (same questions in the journal version, Bull. Aust. Math. Soc., doi 10.1017/s0004972724000613).

**Conventions.** C, G are commutative, written additively. "Subdirect product in C x S" means a subsemigroup P of C x S projecting onto C and onto S. For s in S put P_s = {c : (c,s) in P}; so P_s is nonempty and P_s + P_t ⊆ P_{st}. S is always finite and nonempty, K is its minimal ideal (completely simple). "Simple" = no proper ideal; a finite simple semigroup is completely simple. A left group is L x H with L left zero, H a group; right groups are dual. "Countable" includes finite.

## Results

**Theorem A (abelian groups).** Let G be a finitely generated abelian group of torsion-free rank r and S a finite semigroup. The number of subdirect products in G x S is
- finite, if r = 0 or S is simple;
- if r = 1: countable iff S is regular; otherwise continuum many, even up to isomorphism;
- if r >= 2 and S is not simple: continuum many, even up to isomorphism.

So the first question ("Is it true that if S is a finite regular semigroup, then there are only countably many subdirect products in any G x S, where G is a finitely generated abelian group") has answer **no** (smallest example: G = Z^2, S = {0,1} under multiplication). Countability for every such G holds exactly when S is simple.

**Theorem B (commutative semigroups).** For a finite semigroup S the following are equivalent:
1. S is a left group or a right group;
2. for every finitely generated commutative semigroup C there are only countably many subdirect products in C x S;
3. the same, up to isomorphism;
4. N_0^2 x S has fewer than continuum many subdirect products up to isomorphism.

So this answers the second question under either reading (as sets, or up to isomorphism).

The case r = 1, S regular uses the CITED Main Theorem of 2404.18122. Everything else is proved below from standard facts (structure of finite simple semigroups, Dickson's lemma).

## 1. Separating isomorphism types

**Lemma 1.** Let C be Z^r (r >= 1) or N_0^2, S finite, e an idempotent of K. Let P, P' be subdirect products in C x S with C x {e} ⊆ P, and f : P -> P' an isomorphism. Then there is an automorphism α of C such that f(c,s) has first coordinate α(c) for every (c,s) in P. Hence, with N_P(c) = #{s : (c,s) in P}, we have N_{P'}(α(c)) = N_P(c) for all c.

*Proof.* Let χ : P -> C be f followed by the first projection, a homomorphism, onto because P' projects onto C. Put ψ(c) = χ(c,e); this is an additive map C -> C with ψ(0) = 0, since χ(0,e) is an idempotent of C and 0 is the only one. For (c,s) in P,
(0,e)(c,s)(0,e) = (c, ese), so χ(c,ese) = χ(c,s).
As e is in K, eSe is the group H_e with identity e. If n = |H_e|, then (c,ese)^n = (nc,e), so nχ(c,s) = ψ(nc) = nψ(c), and χ(c,s) = ψ(c) as C embeds in a torsion-free group. Thus ψ is onto. A surjective endomorphism of Z^r is an automorphism. For N_0^2, ψ extends to a surjective, hence bijective, endomorphism of Z^2, so ψ is injective on N_0^2 and is an automorphism. Take α = ψ. Finally f is a bijection taking the elements of P over c into those of P' over α(c), and, α being injective, onto them. ∎

Aut(Z^r) is countable and Aut(N_0^2) = {id, coordinate swap}. All the semigroups here are countable, so C x S has at most continuum many subsets.

**Two-parameter fact.** N_0^2 has continuum many nonempty subsemigroups, and so does Z^2: for real β > 0 take A_β = {(x,y) in N_0^2 : y > βx}. It is closed under addition and nonempty, and distinct β give distinct sets.

## 2. S not simple

**Proposition 2.** If S is not simple, C is Z^r (r >= 2) or N_0^2, and F is a finite abelian group, then (C x F) x S has continuum many subdirect products up to isomorphism.

*Proof.* K is a proper ideal of S. For a nonempty subsemigroup A of C let
P^A = (C x F x K) ∪ (A x F x (S\K)).
It is closed: a product with a factor over K lies over K; a product of two elements over S\K has first coordinate in A + A ⊆ A, and lies over S\K or over K, both allowed. It projects onto C x F since K is nonempty, and onto S since A is nonempty.

View P^A inside C x (F x S). It is subdirect there: it projects onto C, and onto F x S as A is nonempty. The minimal ideal of F x S is F x K, and (0,e), e an idempotent of K, is an idempotent in it with C x {(0,e)} ⊆ P^A. The fibre size N(c) is |F||S| for c in A and |F||K| otherwise. By Lemma 1, P^A ≅ P^{A'} implies A' = α(A) with α in the countable group Aut(C). So each isomorphism class contains countably many P^A. There are continuum many A (for Z^r use A_β x Z^{r-2}), hence continuum many classes. ∎

*Smallest case:* S = {0,1} is a semilattice, so regular, and (Z^2 x {0}) ∪ (A x {1}) are the subdirect products.

## 3. S simple, G a group

**Proposition 3.** If S is finite and simple and G is an abelian group with G/nG finite, where n is the order of the maximal subgroups of S, then G x S has only finitely many subdirect products. In particular this holds for every finitely generated G.

*Proof.* Let P be one, e an idempotent of S and x in P_e. Let d be in G. Choose t in S with (d-2x, t) in P. Then (x,e)(d-2x,t)(x,e) = (d, ete), and ete lies in H_e as S is completely simple. The n-th power is (nd, e). So nG ⊆ P_e for every idempotent e.
Given s in S let e be an idempotent in its L-class; then se = s and P_s + nG ⊆ P_s + P_e ⊆ P_s. So each P_s is a union of cosets of nG, giving finitely many choices for each of the finitely many s. ∎

## 4. Rank at most one

r = 0: G x S is finite.

r = 1: write G = Z x F, F finite.

*S regular.* Let P be subdirect in (Z x F) x S and Q ⊆ F x S its projection. Q is a subsemigroup and projects onto S (and F). Q is regular: let (f,s) be in Q, y an inverse of s (sys = s, ysy = y), (g,y) in Q, m = |F|. Then
((g,y)(f,s))^{m-1}(g,y) = ((m-1)(g+f)+g, (ys)^{m-1}y) = (-f, y)
is in Q (F written additively; for m = 1 it is (g,y) itself), and (f,s)(-f,y)(f,s) = (f,s). So P is a subdirect product in Z x Q with Q finite and regular. By the Main Theorem of 2404.18122 (CITED) there are countably many such P for each Q, and there are finitely many Q.

*S not regular.* Take the cited paper's own sets: K_1 a minimal non-regular J-class, I = {x : J_x < K_1} (nonempty, an ideal), L = S \ (I ∪ K_1), and for 0 in M ⊆ N_0
P_M = ({0} x L) ∪ (M x K_1) ∪ (Z x I),
which is subdirect in Z x S (their Prop. 4.1(1), CITED; it is a short check using K_1K_1 ⊆ I and that L K_1, K_1 L ⊆ K_1 ∪ I). Then P_M x F, reordered, is subdirect in (Z x F) x S, and is subdirect in Z x (F x S). The kernel K of S is in I, so it contains Z x {(0,e)} with (0,e) an idempotent of the kernel of F x S. Over c the fibre has size |F|·(|I| + |K_1|[c in M] + |L|[c = 0]). By Lemma 1 an isomorphism P_M x F ≅ P_{M'} x F gives M' = ±M, and M, M' ⊆ N_0 give M = M'. So there are continuum many up to isomorphism.

With Propositions 2 and 3 this proves Theorem A. (Z^r x F with r >= 2 and S not simple is Proposition 2.) ∎

## 5. Proof of Theorem B

(2)⇒(3)⇒(4) are clear.

**(1)⇒(2).** By symmetry (C is commutative, so reversing products in S reverses them in C x S) let S = L x H be a left group, n = |H|. Every idempotent (l,1) satisfies se = s for all s, and s^n is idempotent for every s. Let c_1,...,c_k generate C and P be subdirect. Choose (c_i, s_i) in P. Then (nc_i, s_i^n) is in P and, for (c,s) in P, (c,s)(nc_i, s_i^n) = (c + nc_i, s). So P_s + nc_i ⊆ P_s for all s, i.
Let π : N_0^k \ {0} -> C be the map v -> Σ v_i c_i, onto, and X_s = π^{-1}(P_s). Then X_s is closed under adding each n·ε_i (ε_i the unit vectors). For each residue r in {0,...,n-1}^k, X_s ∩ (r + nN_0^k) is therefore an up-set of r + nN_0^k ≅ N_0^k (without 0 if r = 0, which changes nothing), so by Dickson's lemma it is determined by its finite set of minimal elements. There are countably many possibilities for X_s, hence for P_s = π(X_s), hence for P. ∎

**(4)⇒(1).** Let S be neither a left nor a right group.
If S is not simple, use Proposition 2 with C = N_0^2, F trivial.
If S is simple, it is a Rees matrix semigroup over a group with index sets I, Λ, and |I|, |Λ| >= 2 (if |Λ| = 1 it is a left group, if |I| = 1 a right group). Pick i_0, λ_0. For s in the H-class (i,λ) let k(s) in {0,1,2} be the number of true statements among i ≠ i_0, λ ≠ λ_0; S_0, S_1, S_2 denote the sets where k = 0, 1, 2, all nonempty. For D ⊆ N_0 define P^D ⊆ N_0^2 x S by

- over s in S_0: all of N_0^2;
- over s in S_1: {(x,y) : x >= 1};
- over s in S_2: {(x,y) : x >= 2} ∪ ({1} x D).

*Closed.* st has the row of s and the column of t. So k(st) <= k(s) + k(t), and the x-coordinates add. Every element (x,y,s) of P^D has x >= 1 if k(s) >= 1. Let (x,y,s), (x',y',t) be in P^D.
 - k(st) = 0: nothing to check.
 - k(st) = 1: k(s) >= 1 or k(t) >= 1, so x + x' >= 1.
 - k(st) = 2: the row of s is not i_0 and the column of t is not λ_0, so k(s) >= 1 and k(t) >= 1, and x + x' >= 2.

*Subdirect.* Onto N_0^2 via S_0; onto S as every fibre is nonempty.

*Isomorphism types.* S_0 = H_{i_0 λ_0} contains an idempotent e, S is its own kernel, and N_0^2 x {e} ⊆ P^D. Fibre sizes: N(0,y) = |S_0|; N(1,y) = |S_0| + |S_1| + |S_2|[y in D]; N(x,y) = |S| for x >= 2. If P^D ≅ P^{D'}, Lemma 1 gives α in {id, swap}. The swap is impossible: it sends (0,2), with fibre |S_0|, to (2,0), with fibre |S| > |S_0|. So α = id and D = D'. There are continuum many D. ∎

## Remarks
- Theorem B says that no new behaviour appears beyond C = N_0^2: this one C detects failure. For groups G = Z^2 does.
- The non-simple construction and the lift-generators idea for left groups came from an earlier AI-written sketch; Lemma 1, Proposition 3, the simple case of (4)⇒(1) and the rank-one case were worked out here.
- Credit, Theorem A: Clayton, Reilly and Ruskuc proved that Z x Z has continuum many semigroup subdirect products up to isomorphism (arXiv:2311.04994v3, Main Theorem and Prop. 3.11). In particular Z^2 has continuum many subsemigroups, and putting each such A into (Z^2 x {0}) ∪ (A x {1}) is another route to the counterexample for the first question. The proof above uses the simpler half-plane family A_β instead.
- Credit, Theorem B: Question 4.2 of Clayton-Ruskuc (doi 10.1017/S1446788718000605; read in arXiv:1803.08091) already asks, for one fixed finitely generated infinite commutative semigroup S, which finite T give S x T only countably many pairwise non-isomorphic subsemigroups or subdirect products, and whether the answer depends on S. The equivalence of 1 and 4 in Theorem B settles the subdirect-product part of that question for the fixed factor N_0^2 only.
- Not addressed: the third closing question (bicyclic monoid, free monogenic inverse monoid).
