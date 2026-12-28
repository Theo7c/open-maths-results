# Dramburg, Question 6.5 (arXiv:2609.03288v1): answer "yes"

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The Theorem is [Lean-verified](lean/README.md); the Corollary and the remarks are not. Not peer reviewed. Novelty and priority are not established.

**Theorem.** Let k be algebraically closed and let A., B. be locally finite, standard graded k-algebras with A ≅ B as ungraded algebras. Then A/A_+^2 and B/B_+^2 have isomorphic Gabriel quivers.

Conventions. Modules are unital left modules. The Gabriel quiver of a finite-dimensional R has the simple R-modules as vertices and dim Ext^1_R(S,T) arrows S→T (the opposite convention changes nothing). A_0 need not be semisimple, basic or connected. "Standard" forces degrees ≥ 0; local finiteness makes A_0 and A_1 finite-dimensional.

Transport the grading of B along the isomorphism: C is one algebra with two gradings C = ⊕A_i = ⊕B_i, each generated in degrees 0 and 1. C is finitely generated. Let S_1..S_n be the simple A_0-modules, seen as C-modules through C → C/A_+ = A_0. Let T_1..T_m be the simple B_0-modules, seen as C-modules through C → C/B_+ = B_0.

## Step 1. The quivers are Ext-quivers over C

Let J be the kernel of C → A_0 → A_0/rad A_0. Then A_+ ⊆ J, so A_+^2 ⊆ J^2. J acts as 0 on every S_i. If 0→S_j→X→S_i→0 is exact over C, then JX ⊆ S_j and J^2X = 0, so A_+^2 X = 0. Hence every such extension is one of C/A_+^2-modules, and Ext^1_C(S_i,S_j) = Ext^1_{C/A_+^2}(S_i,S_j). The simple C/A_+^2-modules are exactly the S_i, since A_+/A_+^2 is a nilpotent ideal. The same holds for B with the T_j. So it is enough to find a bijection π with T_l ↔ S_{π(l)} and

  dim Ext^1_C(T_l,T_l') = dim Ext^1_C(S_{π(l)},S_{π(l')}) for all l, l'.

## Step 2. Degeneration along a grading

For t in k let θ_t: C→C be the algebra endomorphism with θ_t(a) = t^i a for a in A_i (0^0 = 1). For t ≠ 0 it is an automorphism; θ_0 is the projection C → A_0 ⊆ C. For a finite-dimensional C-module M, given by ρ: C → End_k(V), let M_t be V with action ρ_t = ρ∘θ_t. For each c in C, ρ_t(c) is polynomial in t. M_1 = M, and M_0 is the restriction of M to A_0, inflated along C → C/A_+ = A_0.

**Lemma 1 (ranks of idempotents).** For any idempotent e of C (not assumed homogeneous), dim eM = dim eM_0.
*Proof.* P(t) = ρ_t(e) is an idempotent matrix with polynomial entries, d = dim V. Then {t : rank P(t) = r} = {rank P(t) ≥ r} ∩ {rank(1−P(t)) ≥ d−r} is Zariski open in the affine line. These finitely many disjoint open sets cover the line, which is irreducible as k is infinite, so only one is non-empty. Compare t = 1 and t = 0. ∎

**Lemma 2 (Ext^1).** For finite-dimensional M, N: dim Ext^1_C(M,N) ≤ dim Ext^1_C(M_0,N_0).
*Proof.* Let V, W be the underlying spaces, ρ, σ the actions, E = Hom_k(V,W), and Der_t the space of linear δ: C→E with δ(ab) = σ_t(a)δ(b) + δ(a)ρ_t(b). Extensions of M_t by N_t are classified by Der_t modulo inner derivations a ↦ σ_t(a)h − hρ_t(a), h in E, and the h giving 0 form Hom_C(M_t,N_t). So

  dim Ext^1_C(M_t,N_t) = dim Der_t − dim E + dim Hom_C(M_t,N_t).

Let G be a finite generating set of C and F → C the map from the free algebra on G, with kernel R. Restriction to G identifies Der_t with the tuples in E^G whose induced derivation F→E vanishes on R. (It then factors through F/R = C.) These are linear equations in finitely many unknowns, possibly infinitely many equations, with coefficients polynomial in t. A minor of maximal size that is non-zero at t=0 is non-zero for all but finitely many t. So dim Der_t ≤ dim Der_0 for all but finitely many t. The same argument with the equations σ_t(g)h = hρ_t(g), g in G, gives dim Hom_C(M_t,N_t) ≤ dim Hom_C(M_0,N_0) for all but finitely many t. Choose such t ≠ 0. As θ_t is an automorphism, twisting by it is an autoequivalence of C-modules, so Ext^1_C(M_t,N_t) ≅ Ext^1_C(M,N). ∎

Both lemmas hold equally for the B-grading.

## Step 3. Matching the simples

Let p_il = [T_l|A_0 : S_i] and q_ji = [S_i|B_0 : T_j]: non-negative integers, P is n×m and Q is m×n. Let f_j in B_0 be a primitive idempotent belonging to T_j. As k is algebraically closed, dim f_jT_l = δ_jl, so dim f_jM = [M:T_j] for every finite-dimensional B_0-module M, by exactness of M ↦ f_jM.

Apply Lemma 1 to e = f_j, M = T_l and the **A-grading**. The C-module (T_l)_0 is T_l|A_0 inflated, so it has a C-module filtration in which S_i occurs p_il times. Therefore

  δ_jl = dim f_jT_l = dim f_j(T_l)_0 = Σ_i p_il dim f_jS_i = Σ_i q_ji p_il.

So QP = I_m. By symmetry (primitive idempotents of A_0, the modules S_i, the B-grading) PQ = I_n. Hence n = m, and P, Q are mutually inverse non-negative integer matrices, so P is a permutation matrix. (If p_il, p_i'l > 0 with i ≠ i', then from (QP)_jl = 0 for j ≠ l, columns i and i' of Q are both supported in row l, so they are proportional and Q is singular. Thus each column of P has one non-zero entry; it is 1 since P is invertible over the integers.) And Q = P^{-1} is its transpose. With p_il = δ_{i,π(l)}:

  T_l|A_0 ≅ S_{π(l)} as A_0-modules and S_{π(l)}|B_0 ≅ T_l as B_0-modules.

In other words, the A-degeneration of T_l is S_{π(l)}, and the B-degeneration of S_{π(l)} is T_l, as C-modules.

## Step 4. Conclusion

Lemma 2 for the A-grading with M = T_l, N = T_l' gives dim Ext^1_C(T_l,T_l') ≤ dim Ext^1_C(S_{π(l)},S_{π(l')}). Lemma 2 for the B-grading with M = S_{π(l)}, N = S_{π(l')} gives the reverse inequality. With Step 1 this proves the theorem. ∎

## Consequences and scope

**Corollary (PROVED).** With r_A = rad(A/A_+^2) and r_B likewise, (A/A_+^2)/r_A^2 ≅ (B/B_+^2)/r_B^2 as algebras. *Proof.* Also dim T_l = dim S_{π(l)}, by Step 3. A finite-dimensional algebra R over an algebraically closed field with rad^2 = 0 is (R/rad) ⋉ rad (Wedderburn–Malcev), and is determined by its quiver and the dimensions of its simple modules. ∎

**Weaker hypotheses (PROVED by the same argument).** Generation in degrees 0 and 1 was used only for: degrees ≥ 0, C finitely generated, A/A_+^2 finite-dimensional. So the theorem holds for non-negatively graded, finitely generated algebras with A_0 and B_0 finite-dimensional. (Then A_+/A_+^2 is a finitely generated A_0-bimodule, so it is finite-dimensional.)

**Not claimed.** Nothing about A_0 ≅ B_0 (false in general: the two gradings of a preprojective algebra in the paper), nor A/A_+^2 ≅ B/B_+^2. The S and T are usually different C-modules (C = k[x], graded by x and by x−1). Finite-dimensionality of A_0 is essential to the method.

**No conflict with known negative answers.** Question 6.2 has a claimed counterexample (Hwzw/algebra-number-theory-drafts, P25; not checked here): primitive idempotents need not be moved to homogeneous ones by an automorphism. The proof never does that. It uses only ranks of idempotents on finite-dimensional modules.

## Question 6.6 (common bigrading up to automorphism)

Not answered. Question 6.6 asks for an isomorphism ψ making the two gradings compatible. The proof builds no ψ: it only compares finite-dimensional modules and dimensions. What it does give is a necessary condition that always holds: a counterexample to 6.6 cannot be found by comparing Gabriel quivers, the number and dimensions of the simples, or the quotients in the Corollary. The paper presents 6.6 as "something stronger" that one may hope for if 6.5 is positive. A positive 6.5 does not imply 6.6 by any argument here.

## Computation (COMPUTED, sanity only)

`check.py`, exact arithmetic mod 1000003: for the path algebra of a:1→2 with loops x, y and xa = ay, with one grading having A_0 = kA_2 and another, moved by a non-homogeneous automorphism, having B_0 = k×k, the Ext^1 matrices agree. Lemmas 1 and 2 held on 25 random module pairs in both gradings, with 50 strict jumps at t = 0. Lemma 1 was tested on a non-homogeneous idempotent. Not part of the proof.
