# A nonelementary inclusive variety of bands (answer to Lyapin's Notebook 6.7: yes)

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The theorem is [Lean-verified](lean/README.md). Not peer reviewed. Novelty and priority are not established.

Conventions (Mashevitzky, Algebra Universalis 86:14 (2025), Defs. 2.2 and 3.1). X is a countably infinite alphabet, X⁺ the
free semigroup (nonempty words). S satisfies u ∈̂ V (u ∈ X⁺, V ⊆ X⁺) if for every homomorphism ψ: X⁺ → S there is
v ∈ V with ψ(u) = ψ(v). An inclusive variety is a class defined by a set of such inclusions. Nonelementary: not the
class of models of any set of first-order sentences.

**Theorem.** There are u ∈ X⁺ and a countably infinite V ⊆ X⁺ such that the class K of all bands satisfying u ∈̂ V
(i.e. the class defined by {x ∈̂ {x²}, u ∈̂ V}) is not axiomatizable in first-order logic. More precisely, there is a
countable band T ∉ K all of whose finite subsemigroups are in K.

Maps act on the left and products are composed right to left: (ab)(d) = a(b(d)).

## 1. The band T

Points: D = {e, z1, z2} ∪ {g_i, h_i, q_i : i ∈ ℕ}, where ℕ = {0, 1, 2, …}. Generating maps D → D, with their *type*:

| map | type | e | z1 | z2 | g_i | h_i | q_i |
|---|---|---|---|---|---|---|---|
| P | p | e | e | e | q_i | e | q_i |
| W1 | w1 | e | e | z2 | e | e | e |
| W2 | w2 | e | z1 | e | e | e | e |
| C | c | e | z1 | z2 | h_i | h_i | e |
| F_j (j ∈ ℕ) | y | e | z1 | z2 | z1 if i ≤ j, else e | z1 if i > j, else e | e |

(W1 keeps z2 and W2 keeps z1.) Let Θ = {p, w1, w2, c, y} and

Fix(p) = {e} ∪ {q_i}, Fix(w1) = {e, z2}, Fix(w2) = {e, z1}, Fix(c) = {e, z1, z2} ∪ {h_i}, Fix(y) = {e, z1, z2}.

**(1)** By the table, every generator of type τ maps D into Fix(τ); every generator of type τ fixes Fix(τ)
pointwise; and Fix(τ) is mapped into itself by every generator.

In the semigroup (2^Θ, ∪) × (all maps D → D) take the elements ({τ}, G) for each generator G of type τ, and (Θ, const_d)
for d ∈ D. Let T be the subsemigroup they generate. The first coordinate is the *content* c(·). Write d for (Θ, const_d),
and G for ({τ}, G). For m ∈ T: d·m = d and m·d = m(d) (as points).

**(2)** If m is a product of generators then m(D) ⊆ ⋂_{τ∈c(m)} Fix(τ), by (1). Useful intersections:
Fix(p) ∩ Fix(τ) = {e} for τ ≠ p, and Fix(w1) ∩ Fix(w2) = {e}. So a product of generators of content Θ is (Θ, const_e) = e.
Hence T = M ⊔ D, where M is the set of products of generators with content ≠ Θ, and D is a left zero
semigroup and an ideal. A product of elements of M is in M if its content is not Θ, and is e otherwise.
Also m·e = e for all m ∈ M.

**(3)** If a, m ∈ M and c(a) ⊆ c(m) then am = m, by (1) and (2). In particular mm = m, so T is a band. Also F_jF_k = F_k, so
the elements of M with a one-element content are exactly the generators.

**(4)** Three distinct types have Fix-intersection ≠ {e} only if they are {c, y, w1} (intersection {e, z2}) or
{c, y, w2} (intersection {e, z1}). Any four types have intersection {e}. This follows from (2).

## 2. The inclusion

Letters: w1, w2, p, c, s, and x_i, y_i (i ∈ ℕ). Let A = {w1, w2, p, c, y_0}. Let φ: X⁺ → T be given by
w1 ↦ W1, w2 ↦ W2, p ↦ P, c ↦ C, s ↦ z2, x_i ↦ g_i, y_i ↦ F_i (other letters, if any, ↦ e). Put

 u = w1 w2 p c y_0,  V = {v ∈ X⁺ : φ(v) ≠ e}.

φ(u) = e as its content is Θ. So φ(u) ≠ φ(v) for all v ∈ V, and **T ∉ K**. V is countably infinite.
Every nonempty word over A that omits at least one letter of A is in V (its φ-image is in M). Other members of V used below, with φ-values:

- p x_i (q_i); p x_i w1 w2 c y_0 (q_i); w2 y_i x_i (z1, since i ≤ i); y_i x_i (z1); w1 y_i s (z2);
- y_i c x_{i+1} (F_i h_{i+1} = z1, since i+1 > i);
- w2 c y_0 x_0 (z1); w2 y_0 x_0 (z1); c x_0 (h_0); y_0 x_0 (z1);
- w1 w2 p y_i and w1 p c y_i (in M: contents omit c, respectively w2).

## 3. Every finite subsemigroup of T satisfies u ∈̂ V

Suppose S ≤ T, ψ: X⁺ → S is a homomorphism and ψ(v) ≠ e' := ψ(u) for all v ∈ V. We show S is infinite. Write u = l_1 l_2 l_3 l_4 l_5
and a_k = ψ(l_k). "Contradiction by deletion" means: ψ(v) = e' for a nonempty word v over A omitting a letter of A.

**Step 1: a_1, …, a_4 ∈ M.** If k ≤ 4 is least with a_k ∈ D then e' = ψ(l_1…l_k), a contradiction by deletion.

**Step 2: a_5 ∈ M.** Suppose a_5 = d ∈ D. Let m_k = a_k⋯a_4 and s_k = m_k(d), s_5 = d, so e' = s_1.
- c(m_1) ≠ Θ: otherwise ψ(l_1…l_4) = e, and e' = e·d = e, a deletion.
- If c(a_k) ⊆ c(m_{k+1}) with k ≤ 3 then m_k = m_{k+1} by (3), and l_k can be deleted. So the contents of m_4, m_3, m_2, m_1
  strictly increase and have exactly 1, 2, 3, 4 elements. By (4), e' = s_1 = e.
- s_2 ≠ e, otherwise ψ(l_2…l_5) = e'. As c(m_2) has 3 elements, (4) gives c(m_2) = {c, y, w} with w ∈ {w1, w2}, and s_2 = z, where
  z is the point ≠ e of Fix(w).
- Let k ∈ {2,3,4} be the index with w ∈ c(a_k) but w not in the content of a_{k+1}⋯a_4 (empty content if k = 4). Then a_k is a product
  of generators of type w and of types in c(a_{k+1}⋯a_4), as the content grows by one element. The latter fix s_{k+1}. So the first generator of
  type w to act in a_k acts on s_{k+1}. If s_{k+1} ≠ z the result is e, and then s_2 = e, a contradiction. So s_{k+1} = z, which is fixed by
  all generators of types c, y, w. Hence s_k = s_{k+1} and l_k can be deleted. Contradiction.

**Step 3: e' = e, and a_1, …, a_5 are generators of five different types.** All a_k ∈ M. If a_{k+1}⋯a_5 has content Θ for some k ≥ 1 then it is e and
e' = e, a deletion. So these products lie in M for k ≥ 1. If c(a_k) ⊆ c(a_{k+1}⋯a_5), delete l_k by (3). So the five contents strictly increase from size ≥ 1,
c(a_1⋯a_5) = Θ and e' = e. For each k the union of the c(a_j), j ≠ k, is not Θ, otherwise the word u without l_k has value e = e'. So each
c(a_k) contains a type that lies in no other c(a_j). These are five different types, so each c(a_k) is a singleton. Use (3).

From now on ψ(v) ≠ e for all v ∈ V. Write a_{w1}, a_{w2}, a_p, a_c, a_y for the images of the letters of A.

**Step 4: ψ(x_i) ∈ D for all i.** Otherwise ψ(p x_i w1 w2 c y_0) is a product of elements of M with content Θ, so it is e.

**Step 5: a_p = P, a_{w1} = W1, a_{w2} = W2, a_c = C, a_y = F_j for some j.** Let d = ψ(x_0) ∈ D.
- By w2 c y_0 x_0 ∈ V, a_{w2}a_c a_y(d) ≠ e. By (4), {a_{w2}, a_c, a_y} have types {c, y, w} with w ∈ {w1, w2}, and the value is
  the point z ≠ e of Fix(w).
- a_p has one of the two other types and a_p(d) ≠ e. If a_p has type in {w1, w2}, then d is the point ≠ e of its Fix. That point is fixed by types c, y
  and sent to e by type w, so a_{w2}a_c a_y(d) = e, a contradiction. So a_p = P, and d is some g_k or q_k. Every generator of type ≠ p sends q_k to e,
  so d = g_k.
- z2 cannot be reached from g_k by generators (table), so z = z1 and w = w2. The remaining letter has a_{w1} = W1.
- c x_0, y_0 x_0 ∈ V and W2(g_k) = e, so a_c, a_y ≠ W2. Hence a_{w2} = W2.
- w2 y_0 x_0 ∈ V: W2(a_y(g_k)) ≠ e, so a_y(g_k) = z1 and a_y ≠ C. So a_y = F_j and a_c = C.

**Step 6: for each i, ψ(x_i) = g_{k(i)} and ψ(y_i) = F_{j(i)}.** Let X_i = ψ(x_i) ∈ D and Y_i = ψ(y_i).
- If Y_i ∈ D then ψ(w2 y_i x_i) = W2(Y_i) ≠ e gives Y_i = z1, and ψ(w1 y_i s) = W1(Y_i) ≠ e gives Y_i = z2. Contradiction. So Y_i ∈ M.
- P(X_i) ≠ e, so X_i is some g_k or q_k. W2(Y_i(X_i)) ≠ e, so Y_i(X_i) = z1. From q_k generators reach only q_k and e. So X_i = g_k. From g_k the
  point z1 is reached only by using a generator of type y. So y ∈ c(Y_i).
- z1 ∈ Y_i(D) and z1 ∉ Fix(p) ∪ Fix(w1), so p, w1 ∉ c(Y_i) by (2).
- ψ(w1 w2 p y_i) ≠ e gives c ∉ c(Y_i), and ψ(w1 p c y_i) ≠ e gives w2 ∉ c(Y_i) (otherwise the content is Θ).
- So c(Y_i) = {y}, and Y_i = F_{j(i)} by (3).

**Step 7.** ψ(y_i x_i) = F_{j(i)}(g_{k(i)}) ≠ e gives k(i) ≤ j(i).
ψ(y_i c x_{i+1}) = F_{j(i)}(h_{k(i+1)}) ≠ e gives k(i+1) > j(i). So k(0) < k(1) < k(2) < …, and S contains infinitely many
elements g_{k(i)}. ∎ (Section 3)

## 4. K is not elementary

Suppose K = Mod(Σ) for a set Σ of first-order sentences. Let Δ be the positive and negative diagram of T (a constant for each element). A finite part of
Σ ∪ Δ mentions finitely many elements of T, including those occurring in its multiplication facts. They lie in a finitely generated subsemigroup S of T (take S = {e} if there are none). S is finite: it is contained in the
subsemigroup generated by finitely many generators and points; by (3) each element of M in it is a product of at most 4 of these generators
(drop a factor whose type occurs further right), and it contains only finitely many points, the images of finitely many points under finitely many maps.
By Section 3, S ∈ K, so S models that finite part. By compactness Σ ∪ Δ has a model N. Then N ∈ K and T embeds in N. K is closed under subsemigroups,
as inclusions are universally quantified over assignments. So T ∈ K, a contradiction. ∎

## 5. Robustness of the answer

- *One inclusion or many.* The definition (the 2025 paper, abstract and Introduction) allows a set of inclusions. Two are used here, and one of them is the band law. Within bands a single
  inclusion u ∈̂ V suffices. Not claimed: that one inclusion alone defines such a class among all semigroups.
- *Empty words, empty V, repeated letters.* No empty word and no empty V is used. V is countably infinite, u is not in V, and u has
  five different letters (words in V, such as pp, and the band law do repeat letters).
- *Alphabet.* V needs infinitely many letters. With finitely many letters, V is equivalent over bands to a finite set, because finitely generated free bands are finite.
- *"Elementary" as "definable by finite inclusions" or "by one sentence".* Both are stronger than the notion refuted here, so K is nonelementary in those senses too.
- *Semilattices.* No conflict with the published theorem that inclusive varieties of semilattices are elementary: T is not commutative.
