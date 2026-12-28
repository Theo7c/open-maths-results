# The boundary case d = 2s-1 of the uniform witness problem

Status: AI-written proof, checked by AI reviewers only (see PROVENANCE.md). The theorem is [Lean-verified](lean/README.md). Not peer reviewed. Novelty and priority are not established.

**Theorem.** Let s >= 2 be fixed and d = 2s-1. For all sufficiently large n, every s-witness family F in binom([n], d+1) has |F| <= binom(n-1, d). Hence W_{2s-1,s}(n) = binom(n-1,2s-1) for large n.

(s-witness: each F in F has B_F in binom(F,s) with F ∩ F' != B_F for all F' in F. The star gives the lower bound, CITED: 2606.24776v1, Introduction.)

This answers the question in "Some remarks" of arXiv 2606.24776v1: for no fixed s >= 2 does W_{2s-1,s}(n) > binom(n-1,2s-1) hold for infinitely many n. The case s=2 is the 4-uniform case.

Every step below is labelled PROVED unless stated. Constants c, C, K, ... > 0 depend only on s. "n large" depends only on s. Members of F have size 2s.

## 0. Definitions
- The *degree* of a d-set E is the number of members of F containing E. E is *uncovered* if the degree is 0 and *private* if it is 1.
- For an s-set B let L(B) = {F \ B : B ⊂ F ∈ F}. A set S is a *transversal* of L(B) if it meets every member of L(B). So B is a witness of F ⊃ B iff F \ B is a transversal of L(B).
- B is a *star set* if L(B) is nonempty and its members have a common element; fix one, x_B, the *centre*. Then x_B ∉ B, and every member of F containing B contains x_B.
- We fix one witness B_F for each F.

**Lemma 1.** If L(B) is nonempty and B is not a star set, then at most s² n^{s-2} s-sets are transversals of L(B). In particular B is a witness of at most s² n^{s-2} members of F.
*Proof.* Fix L_1 in L(B). A transversal S contains some y_1 ∈ L_1 (s choices). Since L(B) has no common element, some L_2 ∈ L(B), chosen depending only on y_1, misses y_1. S contains some y_2 ∈ L_2 (s choices), y_2 != y_1. The remaining s-2 elements have at most n^{s-2} choices. ∎

**Lemma 2.** If F has a witness B that is a star set, then F \ {x_B} is private.
*Proof.* F contains x_B. Any member of F containing F \ {x_B} ⊃ B contains x_B, so equals F. ∎

From now on assume |F| >= binom(n-1,d) (otherwise there is nothing to prove).

**Lemma 3.** All but at most K n^{d-1} d-sets are private and contain a star set.
*Proof.* By Lemma 1 at most binom(n,s) s² n^{s-2} <= s² n^{2s-2} = s² n^{d-1} members have no star-set witness. For every other F pick a star-set witness B; F \ {x_B} is private and contains B. These private sets are distinct for distinct F. So there are at least binom(n-1,d) - s² n^{d-1} >= binom(n,d) - (s²+1) n^{d-1} of them. ∎

## 1. A centre with many star sets
**Lemma 4.** There are a vertex o and a set W ⊂ [n] \ {o} with |W| >= c_0 n such that every z ∈ W lies in at least η' n^{s-1} star sets with centre o.

*Proof.* Consider pairs (T,T') of star sets with x_T != x_{T'} and T ∩ T' = {z}, for some vertex z. Suppose x_T ∉ T' and x_{T'} ∉ T. Then E = T ∪ T' has size 2s-1 = d. If E ∪ {w} ∈ F, it contains T, so contains x_T, and x_T ∉ T ∪ T', so w = x_T. Likewise w = x_{T'}, a contradiction. So E is uncovered. By Lemma 3 there are O(n^{d-1}) such E, each from O(1) pairs. If x_T ∈ T', then T' contains z and x_T != z, so given T there are O(n^{s-2}) choices of T'; the total is O(n^{2s-2}). The case x_{T'} ∈ T is symmetric. As 2s-2 = d-1, there are O(n^{2s-2}) such pairs altogether. Also, for each fixed z, only O(n^{2s-3}) pairs of star sets through z share another vertex.

Let η = 1/(8 d!). Call z *messy* if at least n^{2s-5/2} of the one-point pairs above meet in z. There are O(n^{1/2}) messy vertices. Call z *low* if it is in fewer than η n^{s-1} star sets. Let z be neither. Let D be the number of star sets through z and D_1 the largest number of them with one common centre x(z). The number of ordered pairs of star sets through z with different centres is at least D(D-D_1), and is O(n^{2s-5/2}). So D - D_1 = O(n^{s-3/2}).

Partition [n] into the classes {z : z neither messy nor low, x(z) = x}, one for each x, and singletons for the messy and low vertices. Star sets not inside one class contain a messy vertex (O(n^{s-1/2}) of them), or a low vertex (at most η n^s), or two vertices z, z' from different classes with x(z) != x(z'). In the last case the star set has a centre different from x(z) or from x(z'), so it is among the O(n^{s-3/2}) minority star sets at one of its vertices; that is O(n^{s-1/2}) in total. So at most 2η n^s star sets are not inside one class.

Suppose every class has size at most c_0 n, c_0 = 1/(d(d-1)). In a uniformly random ordered d-tuple from [n]^d, the probability that two entries are in the same class is at most binom(d,2) c_0 = 1/2. So at least n^d/(2 d!) d-sets have all their vertices in distinct classes. A star set contained in such a d-set is not inside one class (s >= 2), so at most 2η n^s · n^{s-1} = n^d/(4 d!) of these d-sets contain a star set. So at least n^d/(4 d!) d-sets contain no star set, contradicting Lemma 3 for n large.

So some class W has more than c_0 n elements; for n large it is not a singleton. Let o be its common value x(z). Each z ∈ W is in at least η n^{s-1} - O(n^{s-3/2}) >= (η/2) n^{s-1} star sets with centre o. No star set with centre o contains o, so o ∉ W. ∎

Fix o and W.

## 2. The counting identity
Let
- F_0 = {F ∈ F : o ∉ F},
- M = {E a d-set : o ∉ E, E ∪ {o} ∉ F},
- F_0* = the members of F_0 containing a private d-set; choose one, A_F, for each,
- F_0' = F_0 \ F_0*: every d-subset of such an F has degree >= 2,
- P = {A_F : F ∈ F_0*} and Ex = M \ P.

For F ∈ F_0*, the set A_F lies in no member other than F, and o ∉ F, so A_F ∈ M. The map F -> A_F is injective. Since |{F ∈ F: o ∈ F}| = binom(n-1,d) - |M|,

  **|F| = binom(n-1,d) + |F_0'| - |Ex|.**  (1)

An uncovered d-set not containing o is in Ex.

It remains to show |F_0'| <= |Ex|. For F ∈ F_0', B_F is not a star set, by Lemma 2.

**Lemma 5.** Let F ∈ F_0', B = B_F, and let Z be an (s-1)-set disjoint from F ∪ {o}. Then B ∪ Z ∈ M. If B ∪ Z ∉ Ex, then there is w ∈ F \ B with B ∪ Z ∪ {w} ∈ F.
*Proof.* |B ∪ Z| = d, and ({o} ∪ B ∪ Z) ∩ F = B, so {o} ∪ B ∪ Z ∉ F. If B ∪ Z ∈ P then it lies in a member B ∪ Z ∪ {w} of F. As its intersection with F is not B, w ∈ F \ B. ∎

Let Λ = 2 s² binom(d,s). Call F ∈ F_0' *good* if B_F ∪ Z ∈ Ex for at least Λ n^{s-2} sets Z as in Lemma 5, and *bad* otherwise.

**Lemma 6.** There are at most |Ex|/2 good F.
*Proof.* Let β be the number of sets B that are B_F for some good F. Each has at least Λ n^{s-2} supersets in Ex, and each d-set has binom(d,s) s-subsets, so β Λ n^{s-2} <= binom(d,s)|Ex|. By Lemma 1 there are at most s² n^{s-2} β good F. ∎

## 3. Bad sets
**Lemma 7.** Let F ∈ F_0' be bad, B = B_F. For at least c_2 n^{s-1} sets Z ⊂ W \ F with |Z| = s-1 there is w ∈ F \ B such that F_Z = B ∪ Z ∪ {w} ∈ F and every witness B'' of F_Z meets Z.

*Proof.* There are at least binom(c_0 n - 2s, s-1) sets Z ⊂ W \ F. For all but Λ n^{s-2} of them Lemma 5 gives F_Z. Let B'' be a witness of F_Z with B'' ∩ Z = ∅. Then B'' ⊂ B ∪ {w}, so there are two cases.
 (a) B'' = B. Then Z ∪ {w} is a transversal of L(B), and B is not a star set. By Lemma 1 there are at most s² n^{s-2} such sets Z ∪ {w}, and each determines Z = (Z ∪ {w}) \ F.
 (b) B'' = (B \ {b}) ∪ {w} for some b ∈ B. Since F ∈ F_0', F \ {b} has degree >= 2. So there is e ∉ F, fixed for each b (independent of Z), with G_b = (F \ {b}) ∪ {e} ∈ F. Since b ∈ F_Z but b ∉ G_b, these two sets differ. Now G_b ∩ F_Z = B'' ∪ ({e} ∩ Z). As B'' is a witness of F_Z, e ∈ Z. So there are at most s n^{s-2} such Z.
Removing O(n^{s-2}) sets Z leaves at least c_2 n^{s-1}. ∎

**Lemma 8.** Let F_Z be as in Lemma 7 and B'' = B_{F_Z} its fixed witness. Then B'' is contained in at least c_3 n^{s-1} members of Ex.
*Proof.* Pick z ∈ B'' ∩ Z ⊂ W. By Lemma 4 there are at least η' n^{s-1} star sets T ∋ z with centre o; all but O(n^{s-2}) satisfy T ∩ F_Z = {z}. For such T put E = B'' ∪ T. Then |E| = 2s-1 = d, distinct T give distinct E, E ∩ F_Z = B'', and o ∉ E because o ∉ F_Z and o ∉ T. Suppose E ∪ {w'} ∈ F. It contains T, so it contains o, and w' = o. But then (E ∪ {o}) ∩ F_Z = B'' (as o ∉ F_Z), contradicting that B'' is a witness of F_Z. So E is uncovered and o ∉ E, hence E ∈ Ex. ∎

**Lemma 9.** The number of bad F is at most C|Ex|/n.
*Proof.* Let N be the number of s-sets contained in at least c_3 n^{s-1} members of Ex. Then N c_3 n^{s-1} <= binom(d,s)|Ex|. Count pairs (F, F_Z), F bad, Z as in Lemma 7.
 - Each bad F is in at least c_2 n^{s-1} pairs, since Z = F_Z \ F is determined by F_Z and F.
 - By Lemma 8, the fixed witness of each F_Z is one of the N sets. Each s-set is a witness of at most s² n^{s-1} members of F: for a star set they all contain x_B, giving at most n^{s-1}; otherwise use Lemma 1. So there are at most s² N n^{s-1} different sets F_Z.
 - Each F_Z is in O(n^{s-2}) pairs: B_F is one of the binom(2s,s) s-subsets of F_Z, is not a star set, and is a witness of at most s² n^{s-2} members F.
So (#bad) c_2 n^{s-1} <= C' N n^{2s-3}, and #bad <= C'' N n^{s-2} <= C |Ex| / n. ∎

**End of proof.** By Lemmas 6 and 9, |F_0'| <= (1/2 + C/n)|Ex| <= |Ex| for n large, and (1) gives |F| <= binom(n-1,d). ∎

## Remarks
1. For n large the proof gives |F| <= binom(n-1,d) - |Ex|/3 (whenever |F| >= binom(n-1,d)), so equality forces Ex = F_0' = ∅. This is consistent with the known non-star extremal families (2602.17459v2, Theorem "two-star"), where F_0 consists of sets with private d-subsets.
2. Where d = 2s-1 is used: |T ∪ T'| and |B'' ∪ T| are 2s-1, which must be at most d. For 2s-1 > d the argument breaks, as it must, since 2606.24776 has counterexamples there. For d > 2s-1 the theorem is already known (2602.17459v2).
3. No explicit bound on n is computed. For s=2 the inequality fails at n=7 (22 > 20), so some lower bound on n is needed. An explicit 2-witness family of 22 four-element subsets of {1,...,7} (each checked by computer to have a witness): 1234 1235 1236 1237 1245 1256 1257 1345 1356 1357 2345 2346 2347 2356 2357 2367 2456 2457 2567 3456 3457 3567.
4. HEURISTIC origin: |F| - binom(n-1,d) = β̃_d - β̃_{d-1} (reduced Betti numbers over a fixed field; by Euler characteristic) for the complex with full (d-1)-skeleton and facets F, so cycles must be paid for by uncovered d-sets. The proof does not use this.
