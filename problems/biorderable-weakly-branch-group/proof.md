# A biorderable weakly branch group (arXiv:2612.40770v1, Question 7)

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The Theorem, "not finitely generated" and "not branch" (the first statement of Proposition 6) are checked in Lean (see lean/README.md). Not peer reviewed. Novelty and priority are not established.

**Theorem.** Let T be a rooted tree in which every vertex of level n has the same finite number d_n ≥ 2 of children (for example the binary tree). There is a countable, biorderable, weakly branch subgroup G ≤ Aut T.

**Scope.** G is **not finitely generated**. The source's definition of weakly branch does not ask for finite generation, so this answers "Does there exist a biorderable branch or weakly branch group?" with yes, through the weakly branch case. This note does not give a finitely generated example; a [later note](../finitely-generated-biorderable-weakly-branch-group/README.md) does. The a_n below are obtained by a Baire category argument, not by formulas.

**The branch half is not ours.** That no *branch* group is biorderable is proved in `adjacent-math/rfrs-branch-groups/paper/BranchGroupsGeneralizedTorsion.md` of the GitHub repository Infinilux/xiaoti-kuangzuo (commit 7009d1b0f, 2026-12-26). That file says its argument does not exclude all weakly branch groups. Nothing below depends on it: that our G is not branch is proved directly in Proposition 6.

## 0. Conventions

Actions are on the left. T_v is the subtree at v, ∂T_v its space of rays, a non-empty perfect compact metrizable space. "g fixes T_v" means pointwise. rist_G(v) is the set of g in G that fix every vertex outside T_v; Rist_G(n) is the product of the rist_G(v) over level n. G is weakly branch if it is transitive on every level and Rist_G(n) ≠ 1 for all n (source, Section 2). Biorderable: there is a total order invariant under left and right multiplication; equivalently there is a positive cone, a conjugation-invariant subsemigroup P with G = P ⊔ {1} ⊔ P^-1.

A subgroup P ≤ Aut T_v is **topologically free (TF)** if no non-trivial element of P fixes any T_w with w in T_v. Then for p ≠ 1 in P the set of rays fixed by p is closed with empty interior.

Fix a ray v_0 (the root), v_1, v_2, ... with v_n on level n.

## 1. Genericity lemma

**Lemma 1 (PROVED).** Let S = T_{v_n}, let P ≤ Aut S be countable and TF, and let K be the set of a in Aut S acting on the children of the root of S as a fixed d_n-cycle. Then for some a in K the natural map P * ⟨x⟩ → Aut S, x ↦ a, is injective with TF image.

*Proof.* K is non-empty and clopen in the compact metrizable group Aut S, so Baire's theorem applies to it. For 1 ≠ w in P * ⟨x⟩ (x of infinite order) and a vertex z of S let O(w,z) be the set of a in K such that w(a) does not fix T_z. There are countably many pairs (w,z), and each O(w,z) is open. If a lies in all of them, then w(a) ≠ 1 for all w ≠ 1 and the image is TF. So it suffices that O(w,z) is dense in K.

Let a in K and m ≥ 1. We change a, without changing its action on levels ≤ m of S, so that it lies in O(w,z). Write w = s_L ... s_1, L ≥ 1, where each s_i is x, x^-1 or a non-trivial element of P, no two consecutive letters are in P, and no two consecutive letters are x, x^-1 or x^-1, x. Call a ray *free* if its stabiliser in P is trivial. By TF and Baire, the free rays are comeagre in ∂S. Choose a free ξ_0 in ∂T_z and put ξ_i = s_i(a) ξ_{i-1}. We modify a step by step so that ξ_0, ..., ξ_L are pairwise distinct. Suppose ξ_0, ..., ξ_i are distinct, and that ξ_i is free if i = 0 or s_i = x^±1.

- *s_{i+1} = p in P.* Then i = 0 or s_i = x^±1, so ξ_i is free and ξ_{i+1} = pξ_i ≠ ξ_i. For i > 0, ξ_i was chosen (next two cases) outside the P-orbits of ξ_0, ..., ξ_{i-1}, so ξ_{i+1} is different from these too.
- *s_{i+1} = x.* So far a has been used on the *sources* ξ_j (j < i, s_{j+1} = x) and ξ_{j+1} (j < i, s_{j+1} = x^-1). As the ξ's are distinct, ξ_i is one of these only if s_i = x^-1, which is excluded. So there is a vertex c on ξ_i, of level ≥ m in S, with no used source in ∂T_c. Replace a by a' = a∘h with h supported on T_c. This changes no earlier ξ_j and no action on levels ≤ m. Aut T_c is transitive on ∂T_c (T is spherically homogeneous), so a'ξ_i = a(hξ_i) can be made any point of the non-empty open set a(∂T_c). Choose it free and outside the countable set Pξ_0 ∪ ... ∪ Pξ_i; this is possible, since the free rays are comeagre in the non-empty open set a(∂T_c), which has no isolated points, so by Baire's theorem removing countably many rays leaves some.
- *s_{i+1} = x^-1.* The same with *targets* (images under a of the used sources): ξ_i is a used target only if s_i = x, which is excluded. Take a' = h∘a with h supported on a small T_c around ξ_i without used targets. Then a'^-1 ξ_i = a^-1(h^-1 ξ_i) can be chosen as before.

At the end w(a)ξ_0 = ξ_L ≠ ξ_0 and ξ_0 is in ∂T_z, so w(a) does not fix T_z. Since m ≥ 1, a is still in K. ∎

## 2. The group

Define a_n, U_n = ⟨a_0, ..., a_n⟩ and U_{-1} = 1 recursively. Given U_{n-1}, let

- St_n = stabiliser of v_n in U_{n-1}; J_n = {u in U_{n-1} : u fixes T_{v_n}}, a normal subgroup of St_n;
- P_n = image of St_n in Aut T_{v_n}, so P_n ≅ St_n/J_n.

Let a_n be given by Lemma 1 for P = P_n, extended by the identity outside T_{v_n}. Let Q_n = ⟨P_n, a_n⟩ = P_n * ⟨a_n⟩ ≤ Aut T_{v_n}; it is TF. Put G = ∪ U_n.

This needs P_n to be TF. P_0 = 1 is. The rest is part of the induction in Lemma 2.

**Lemma 2 (PROVED).** For all n ≥ 0, P_n is TF, and with Ω_n = U_{n-1}/J_n (left cosets) and Ω_{n,v} = {uJ_n : uv_n = v} for v on level n:

(a) For ω = uJ_n the element b_ω = u a_n u^-1 depends only on ω, is supported on T_{uv_n}, and g b_ω g^-1 = b_{gω} for g in U_{n-1}.
(b) The normal closure N_n of a_n in U_n is the internal direct product, over the vertices v of level n, of the subgroups F_v = ⟨b_ω : ω in Ω_{n,v}⟩, and F_v is free with basis {b_ω : ω in Ω_{n,v}}. (Some Ω_{n,v} could a priori be empty; Lemma 3 shows they are not.)
(c) U_n = N_n ⋊ U_{n-1}.
(d) The stabiliser of v_n in U_n acts on T_{v_n} as Q_n.
(e) J_{n+1} = {f u : f in N_n with F_{v_n}-component 1, u in J_n}.

*Proof.* Assume P_n is TF, so that a_n is defined.
(a) An element of J_n is trivial on T_{v_n} and a_n is trivial outside it, so they commute. The rest is clear.
(b) The b_ω generate a subgroup normalised by U_{n-1} by (a) and by a_n = b_{J_n}, so it is N_n. Elements b_ω, b_ω' over different vertices have disjoint supports, so the F_v commute, and N_n is their direct product, since an element of F_v that is also a product of elements of the other F_v' is trivial on T_v and outside T_v. For freeness, first let v = v_n. The b_ω with ω in Ω_{n,v_n} = St_n/J_n act on T_{v_n} as the elements p a_n p^-1, p in P_n, one for each p. In P_n * ⟨a_n⟩ these freely generate the normal closure of a_n (kernel of the retraction to P_n; standard). For v = uv_n, u in U_{n-1}, conjugate by u. For v not in the orbit F_v = 1.
(c) U_n = N_n U_{n-1}. Let g be in N_n ∩ U_{n-1}. It fixes level n. On T_{v_n} it acts as an element of P_n and also, by (b), as an element of the normal closure of a_n in P_n * ⟨a_n⟩. These meet trivially, so g fixes T_{v_n}. For u in U_{n-1} the element u^-1 g u is again in N_n ∩ U_{n-1}, so g fixes T_{uv_n}. On vertices v of level n outside the orbit of v_n every b_ω is trivial on T_v, so g is too. So g = 1.
(d) N_n fixes level n, so the stabiliser is N_n ⋊ St_n; it acts on T_{v_n} as the group generated by the p a_n p^-1 and P_n.
(e) Let g in U_n fix T_{v_{n+1}}. Then g fixes the parent v_n and acts on T_{v_n} as an element of Q_n fixing T_{v_{n+1}}, so by TF g fixes T_{v_n}. Conversely, fixing T_{v_n} implies fixing T_{v_{n+1}}. Write g = f u by (c), with u in St_n. On T_{v_n} it acts as f_{v_n}·p, where p in P_n is the action of u and f_{v_n}, the F_{v_n}-component of f, acts by an element of the normal closure of a_n. In P_n * ⟨a_n⟩ this is 1 iff p = 1 and f_{v_n} acts trivially, that is, u in J_n and f_{v_n} = 1.
*P_{n+1} is TF.* An element of P_{n+1} is the restriction to T_{v_{n+1}} of an element q of Q_n (by (d)). If it fixes T_w with w in T_{v_{n+1}}, then q fixes T_w, so q = 1. ∎

**Lemma 3 (PROVED).** G is weakly branch and not finitely generated.
*Proof.* *Level-transitive:* U_{n-1} is transitive on level n. For n = 0 this is trivial. If it holds for n and x is a child of y on level n, take u in U_{n-1} with uy = v_n; a power of a_n moves the child ux of v_n to v_{n+1}. So U_n is transitive on level n+1. *Rigid stabilisers:* 1 ≠ a_n is in rist_G(v_n) ≤ Rist_G(n) for every n (and rist_G(v) ≠ 1 for every v, by conjugation). *Not finitely generated:* by Lemma 2(c) U_{n-1} ≠ U_n for all n, and G is the union of this strictly increasing chain. ∎

## 3. An invariant order on N_n

**Lemma 4 (PROVED).** Suppose Ω_n has a total order invariant under U_{n-1}. Then N_n has a positive cone C_n invariant under conjugation by U_n.

*Proof.* Let A_v be the ring of formal power series over Z in non-commuting variables X_ω, ω in Ω_{n,v} (possibly infinitely many: arbitrary formal sums of monomials, of which there may be infinitely many in a degree). Products are well defined, because a word splits into two words in only finitely many ways. The Magnus map μ_v: F_v → A_v^×, b_ω ↦ 1 + X_ω, is a homomorphism. It is injective (Magnus; the short proof): if w = b_{ω_1}^{e_1} ... b_{ω_k}^{e_k} with k ≥ 1, all e_j ≠ 0 and ω_j ≠ ω_{j+1}, then (1+X)^e = 1 + eX + (higher powers of X), and the monomial X_{ω_1}...X_{ω_k} can only arise by taking the linear term of every factor, because its neighbouring letters differ and there are only k factors. So its coefficient in μ_v(w) is e_1...e_k ≠ 0. For 1 ≠ f = (f_v) in N_n let i = i(f) ≥ 1 be the least degree in which some μ_v(f_v) - 1 is non-zero, and let ℓ(f) be the family of its degree-i parts, an element of ⊕_v Z[Ω_{n,v}^i] ⊆ Z[Ω_n^i]. It is a finite sum, since f involves finitely many b_ω, and it is non-zero. The sets Ω_{n,v}^i, for different v, are disjoint in Ω_n^i, so no information is lost.

From (1+A)(1+B) = 1 + A + B + AB, applied in each A_v, for f, f' ≠ 1:

1. ℓ(f^-1) = -ℓ(f);
2. if i(f) < i(f') then ℓ(ff') = ℓ(f'f) = ℓ(f); if i(f) = i(f') and ℓ(f) + ℓ(f') ≠ 0 then ℓ(ff') = ℓ(f) + ℓ(f');
3. ℓ(hfh^-1) = ℓ(f) for h in N_n, since (1+B)(1+A)(1+B)^-1 = 1 + (1+B)A(1+B)^-1 has the same lowest part as 1 + A. (If A_v has lowest degree > i in some coordinate, it still has after conjugation.)
4. ℓ(gfg^-1) = g·ℓ(f) for g in U_{n-1}, where g permutes Ω_n^i diagonally. By Lemma 2(a) conjugation by g maps F_v to F_{gv} by b_ω ↦ b_{gω}, and this is compatible with X_ω ↦ X_{gω}.

Order Ω_n^i lexicographically. This total order is invariant under the diagonal action of U_{n-1}. Call a non-zero element of Z[Ω_n^i] positive if the coefficient of its largest monomial is positive. Exactly one of y, -y is positive, sums of positive elements are positive, and U_{n-1} preserves positivity. Let C_n = {f ≠ 1 : ℓ(f) positive}. By 1, N_n = C_n ⊔ {1} ⊔ C_n^-1. By 2, C_n is a semigroup. By 3 and 4, it is invariant under N_n and U_{n-1}, hence under U_n = N_n U_{n-1}. ∎

## 4. The induction

**Proposition 5 (PROVED).** For every n ≥ 0: (i) Ω_n = U_{n-1}/J_n has a U_{n-1}-invariant total order; (ii) U_n has a positive cone C(U_n) with C(U_n) ∩ U_{n-1} = C(U_{n-1}).

*Proof.* *Start.* Ω_0 is one point, and C(U_{-1}) is empty.

*(i) for n and a cone for U_{n-1} give (ii) for n.* Take C_n from Lemma 4 and let π: U_n → U_{n-1} be the retraction with kernel N_n. Put C(U_n) = {g : π(g) in C(U_{n-1}), or g in C_n}. It is a semigroup: the only case to look at is π(g) positive and g' in C_n (or the reverse), where π(gg') = π(g) is positive. It is conjugation-invariant because C(U_{n-1}) is invariant in U_{n-1} and C_n is invariant under U_n. The trichotomy is clear, and so is C(U_n) ∩ U_{n-1} = C(U_{n-1}).

*(i) for n gives (i) for n+1.* By Lemma 2(e), π(J_{n+1}) = J_n, so gJ_{n+1} ↦ π(g)J_n is a well-defined map ρ: Ω_{n+1} = U_n/J_{n+1} → Ω_n. It is U_n-equivariant, where U_n acts on Ω_n through π. U_n acts transitively on Ω_n, and the stabiliser of the point o = J_n is H = N_n J_n. The fibre over o is ρ^-1(o) = N_n J_n/J_{n+1}. By Lemma 2(e), sending f in N_n to fJ_{n+1} and taking the F_{v_n}-component identifies this fibre with F_{v_n}:

  f u J_{n+1} = f J_{n+1} ↔ f_{v_n}  (f in N_n, u in J_n ≤ J_{n+1}),

and f J_{n+1} = f' J_{n+1} iff f_{v_n} = f'_{v_n}. Under this identification H acts on F_{v_n} as follows: h in N_n by left multiplication by h_{v_n}; u in J_n by conjugation by u, because u f J_{n+1} = (u f u^-1) u J_{n+1} = (u f u^-1) J_{n+1}, and u fixes v_n, so it normalises F_{v_n}. The order on F_{v_n} with positive cone C_n ∩ F_{v_n} (y < y' iff y^-1 y' in C_n) is preserved by left multiplication and, by Lemma 4, by conjugation by u. So the fibre over o has an H-invariant total order. Carry it to the fibre over go by g in U_n; this does not depend on the choice of g, as the order over o is H-invariant. Now order Ω_{n+1} by: x < y if ρ(x) < ρ(y), or if ρ(x) = ρ(y) and x < y in that fibre. This is a U_n-invariant total order. ∎

**End of the proof of the Theorem (PROVED).** C = ∪ C(U_n) is a positive cone in G = ∪ U_n: by the compatibility in (ii), C ∩ U_n = C(U_n), so each axiom can be checked inside one U_n. So G is biorderable, and G is weakly branch by Lemma 3. ∎

**Proposition 6 (not used in the Theorem; added after the reviews of the Theorem, see PROVENANCE.md).** G is not a branch group: Rist_G(1) has infinite index in G.

*Proof.* By Lemma 2(c) there is a retraction π_n: U_n → U_{n-1} with kernel N_n, for every n ≥ 1. It is the identity on U_{n-1}, so the composites U_n → U_{n-1} → ... → U_0 are compatible and define a homomorphism τ from G onto U_0 = ⟨a_0⟩ ≅ Z.

Let g in G fix T_{v_1}. Take n ≥ 1 with g in U_n. Then g fixes T_{v_{n+1}}, so g is in J_{n+1}. By Lemma 2(e), π_n(J_{n+1}) = J_n; repeating this, τ(g) is in J_1, the set of elements of U_0 that fix T_{v_1}. As U_0 = Q_0 is TF, J_1 = 1. So τ(g) = 1. If g fixes T_w for another vertex w of level 1, write w = hv_1 with h in G (Lemma 3). Then h^-1 g h fixes T_{v_1}, and since U_0 is abelian, τ(g) = τ(h^-1 g h) = 1.

Let v be a vertex of level 1. Since d_0 ≥ 2 there is a vertex w ≠ v of level 1, and every element of rist_G(v) fixes T_w. So rist_G(v) ≤ ker τ for every such v, hence Rist_G(1) ≤ ker τ, which has infinite index in G. A branch group (source, Section 2) has Rist_G(n) of finite index for every n. ∎

## 5. The first groups by hand

- U_0 = ⟨a_0⟩ ≅ Z, J_1 = 1, Ω_1 = Z with a_0 acting by translation.
- Binary tree: N_1 = F(b_even) × F(b_odd), b_k = a_0^k a_1 a_0^-k, and U_1 = (F_∞ × F_∞) ⋊ Z = ⟨a_0, a_1 | [a_1, a_0^k a_1 a_0^-k] = 1 for all odd k⟩.
- *The two known obstructions do not apply.* (1) In a biorderable group [x, y^k] = 1 with k ≠ 0 forces [x,y] = 1. Here a_1 and a_0^2 generate a free group, although a_1 and a_0 a_1 a_0^-1 commute. (2) The source's Theorem 6 gives a sufficient condition for generalised torsion: an element g swapping two vertices v, w with trivial sections there, so that g^2 fixes T_v. G has no such element, since it is biorderable. For instance a_0 swaps the two level-1 vertices of the binary tree, but a_0^2 ≠ 1 fixes no subtree, by TF.
- For c = [a_0, a_1] = b_1 b_0^-1 one gets ℓ(c) = X_1 - X_0. Its conjugates in U_1 have ℓ = X_{k+1} - X_k, and no non-empty sum of these is 0, as it must be.
- J_2 = {f in N_1 : f_{v_1} = 1} = F(b_odd) if v_1 is the vertex of the even b_k. So U_1/J_2 lies over Ω_1 = Z with fibres free groups. It is totally ordered with J_2 not normal.

## 6. Computation (COMPUTED, `check.py`, not used in the proof)

`check.py` implements the recursive order on U_2 for the binary tree, only from the definitions above, with random stand-ins for a_0, a_1, a_2 on 13 levels. On 3000 seeded samples (many of them commutators): sign(g^-1) = -sign(g), sign(kgk^-1) = sign(g), products of two elements of equal sign keep it (946 cases), and sign(g) = 0 exactly when g acts trivially on the 13 levels (every word of sign 0, and every fifth sample). No failure.

## 7. What is not claimed

- No finitely generated example in this note, no explicit formulas for the a_n, no statement about particular groups in the literature.
