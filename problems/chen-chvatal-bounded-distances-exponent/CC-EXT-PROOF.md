# Candidate proof: more than n lines when the number of distances is bounded

Status: written proof and Lean 4 formalisation by Claude Opus 5.6 (AI), 30 Dec 2026. AI reviews only: Claude Opus 5.6 and GPT Sol on the written proof; GPT Sol (gpt-6.2-sol) release review of the Lean statement and proof: PASS WITH FIXES (documentation). No human peer review. No novelty claimed.

Credit: Pierre Aboulker, Xiaomin Chen, Guangda Huzhang, Rohan Kapadia and Cathryn Supko, *Lines, Betweenness and Metric Spaces*, [arXiv:1412.8283v1](https://arxiv.org/abs/1412.8283v1), [doi:10.1007/s00454-016-9806-2](https://doi.org/10.1007/s00454-016-9806-2). Numbering follows arXiv v1: Definition 4.1 introduces the generator graphs; Lemma 4.2 is the long-edge disjointness used in Corollary 5; Lemmas 7.2 and 7.3 are graph-metric antecedents of the matching argument.

**Theorem.** Let k ≥ 1 and γ = 1/(20·9^k). There is n_k such that every metric space on n ≥ n_k points with at most k distinct non-zero distances has at least n^(1+γ) distinct lines.

So for fixed k and all large n there are more than n lines, whether or not a universal line exists. Distances are arbitrary positive reals.

## 0. Conventions
Write xy for the distance of x and y. [x y z] means xy + yz = xz for distinct points. Three points are collinear iff their largest distance is the sum of the other two. line(ab) is a, b and all points collinear with them. A *generator* of a line L is a pair ab with line(ab) = L; every pair generates exactly one line.

**Subspaces.** If X ⊂ V and a,b ∈ X, then the line of ab in X is line(ab) ∩ X. So X has at most as many lines as V, and at most k distances. From here "line of X" means a line inside X.

For k = 1 no three points are collinear and there are C(n,2) lines. Let k ≥ 2.

## 1. Two generators of the same length
**Lemma 1.** Let X have diameter at most 2ℓ, and let ab, cd be disjoint generators of the same line L, both of length ℓ. After possibly exchanging names inside the pairs, exactly one holds:
- *purple*: ac = bd = x, ad = bc = ℓ−x, 0 < x < ℓ;
- *red*: ac = bd = y, ad = bc = ℓ+y, 0 < y ≤ ℓ;
- *green*: ac = bd = y, bc = ℓ−y, ad = ℓ+y, 0 < y < ℓ.

Proof. All four triples are collinear, since c,d ∈ line(ab) and a,b ∈ line(cd). If ℓ is the largest of the six distances, then c and d are between a and b, and a and b are between c and d. So ac+cb = ad+db = ac+ad = ℓ (and cb+bd = ℓ). Hence cb = ad and ac = bd: purple. Otherwise the largest distance is a cross pair; name it ad, ad = ℓ+y with y > 0. Then b and c are between a and d, so bd = y and ac = y. Diameter ≤ 2ℓ gives y ≤ ℓ. The triple abc has distances ℓ, y, bc, so bc = ℓ+y (red) or bc = ℓ−y, y < ℓ (green). The three types differ in how many cross pairs exceed ℓ: none, two, one. ∎

**Lemma 2 (types do not mix).** Let F be a family of pairwise disjoint generators of L, all of length ℓ, in a space of diameter at most 2ℓ, with |F| = Q ≥ 2k+2. Then all pairs in F are pairwise red, or all are pairwise purple.
Proof.
(i) *A red generator ab has no point of L strictly between a and b.* Let cd be red to it, as in Lemma 1, and suppose v ∈ L, [a v b]. v is not c or d (those have a distance ℓ+y to one end). From [c a b] and [a v b] we get cv = y+av. From [a b d] we get dv = vb+y. So cv+dv = ℓ+2y > ℓ = cd and |cv−dv| = |av−vb| < ℓ. So v ∉ line(cd) = L, a contradiction.
(ii) *If ab is purple to cd, every v ∈ L other than a,b is between a and b.* Otherwise say [a b v]. Neither c nor d is such a v. From [a c b], [a d b] we get cv = (ℓ−x)+bv and dv = x+bv. Then cv+dv = ℓ+2bv > ℓ and |cv−dv| = |ℓ−2x| < ℓ, so v ∉ line(cd), a contradiction.
(iii) If ab is green to cd, then [a c b] and [a b d]. By (i) and (ii) ab is neither red nor purple to anything. So if any green relation occurs in F, some ab ∈ F is green to all other members. For each other member, name its ends c_j, d_j and use the symmetry of a and b: either [a c_j b d_j], or the same with a and b exchanged. By pigeonhole, if |F|−1 > 2k, two members i, j have the same choice and the same value y = ac_i = ac_j = bd_i = bd_j. (There are at most k values of y.) Then c_i d_j ≥ ad_j − ac_i = (ℓ+y) − y = ℓ and c_i d_j ≤ c_i b + bd_j = (ℓ−y)+y = ℓ. So c_i d_j = ℓ. But members i and j are generators of L of green type, so they are green to each other, and by Lemma 1 no cross distance of a green relation equals ℓ. Contradiction. So |F| ≤ 2k+1, against the hypothesis.
(iv) With no green relations, by (i) and (ii) no member is red to one and purple to another (a purple one has c between a and b). As every two members are related, all relations have one type. ∎

## 2. The matching lemma
**Lemma 3.** Let X have diameter at most 2ℓ and at most k distances. If some line of X has Q ≥ 2k+2 pairwise disjoint generators of length ℓ, then X has at least C(Q,2) lines.

Call the generators {a_i, b_i}, i = 1..Q ("index i"). A *cross pair* of indices i ≠ j is one of the four pairs with one end in i and one in j. For a cross pair e and an index r, r is *full* for e if both a_r,b_r ∈ line(e), and *single* if exactly one is. Let F(e), S(e) be the sets of full and single indices. They depend only on the point set line(e). For e a cross pair of i,j, we have i,j ∈ F(e), as any three of the four points a_i,b_i,a_j,b_j are collinear.

For each {i,j} we will name two cross pairs λ, μ with
 (A) F(μ) = {i,j} ∪ S(λ), and
 (B) if line(λ) is also generated by a cross pair of another index pair {i',j'} ≠ {i,j}, then S(λ) = ∅.
**This suffices:** if line(λ) is generated by no cross pair of another index pair, it is a private line of {i,j}. Otherwise F(μ) = {i,j}. If a cross pair of {i',j'} generated line(μ), then i',j' ∈ F(μ) = {i,j}, so {i',j'} = {i,j}. So line(μ) is private. Every one of the C(Q,2) index pairs has a private line, and private lines of different index pairs differ.

### 2a. All purple
For p ∈ {a_i,b_i} write p̄ for the other end. For points p, q of different indices, pq < ℓ and pq + qp̄ = ℓ. Also any three points have perimeter at most 2ℓ, as pr ≤ pq̄+q̄r = 2ℓ−pq−qr.
Let p, q have indices i, j, x = pq, and let r have a third index, u = pr, v = qr. The distances from r̄ are ℓ−u, ℓ−v. So, checking the three possible equalities for r and for r̄:
- r's index is full for pq iff |u−v| = x;
- it is single iff u+v = x or u+v = 2ℓ−x (exactly one of r, r̄ is then between p and q);
- otherwise neither point is on the line. (Both conditions together would force one of u, v to be 0 or ℓ.)

Take λ = pq, μ = pq̄. Replacing q by q̄ changes v to ℓ−v and x to ℓ−x, so "full for μ" reads |u+v−ℓ| = ℓ−x, i.e. u+v ∈ {x, 2ℓ−x}. This is (A).

(B): let line(p'q') = line(pq), with p',q' of indices {i',j'} ≠ {i,j}, i' ∉ {i,j}. Suppose r is single for pq. We only use the sets F and S, and these do not change when (p',q') is replaced by (p̄',q̄'), by the formulas above. As i' ∈ F(pq), |pp'−qp'| = x; replacing (p',q') by (p̄',q̄') if needed, qp' = pp'+x, i.e. [p' p q]. Replacing r by r̄ if needed, [p r q]. Put w = pp' > 0. So p'r = w+pr. The index of r is not full, so it is not i' or j'. It must be single for p'q', so p'r + q'r ∈ {p'q', 2ℓ−p'q'}. Also i, j are full for p'q'.
- *q' = q.* Fullness of i: |w−x| = p'q = w+x. Impossible.
- *q' = q̄.* p'q' = ℓ−w−x and q'r = ℓ−qr. If p'r+q'r = p'q': 2w+pr+x = qr < x, impossible. If it equals 2ℓ−p'q' = ℓ+w+x: pr−qr = x, impossible as pr < x.
- *q' = p.* p'q' = w. p'r+q'r = w+2pr ≠ w. If it is 2ℓ−w then p'r = w+pr = ℓ, impossible.
- *q' = p̄.* p'q' = ℓ−w. Fullness of j: |(w+x)−(ℓ−x)| = ℓ−w, so x = 0 or w+x = ℓ. The second says qp' = ℓ. Impossible.
- *j' ∉ {i,j}.* Then j' ∈ F(pq).
 - If qq' = pq'+x, then [q' p q] and q'r = pq'+pr. The sum p'r+q'r = w+pq'+2pr exceeds p'q', so it is 2ℓ−p'q'. But the perimeter of p',q',q is p'q'+w+pq'+2x ≤ 2ℓ, so 2x ≤ 2pr. Impossible.
 - If pq' = qq'+x, then [p q q'] and q'r = qq'+qr. The sum is w+x+qq' = p'p+pq'. As it lies in {p'q', 2ℓ−p'q'}, index i is single for p'q'. But i is full. Impossible.

So S(λ) = ∅, which is (B).

### 2b. All red
For indices i ≠ j let y_ij ∈ (0,ℓ] be the smaller cross distance, so two cross pairs ("near") have length y_ij and two ("far") have ℓ+y_ij. For three indices, exchange names so that a_i is near a_j and a_r. The triple is *positive* if then a_j is near a_r, and *negative* if a_j is near b_r. This does not depend on which index is used first (it is the parity of the number of far pairs among a_i a_j, a_i a_r, a_j a_r).
- (N) In a negative triple y_ij = y_ir = y_jr = ℓ. Indeed a_j a_r = ℓ+y_jr ≤ y_ij+y_ir. In the same way with the other indices first. Adding two of these gives 2ℓ ≤ 2y_ij, so each y equals ℓ.
- (Four) Among four indices the number of negative triples is even, as each pair is in two of the triples.

Let λ be a far pair of {i,j} and μ a near one. Write "r between i,j" for y_ij = y_ir+y_jr, and "r outside i,j" for |y_ir−y_jr| = y_ij.
- Positive triple, names with all a's near: for a_i b_j (length ℓ+y_ij), a_r has distances y_ir, ℓ+y_jr and b_r has ℓ+y_ir, y_jr. So both are on the line iff r is between i,j. If y_jr = y_ir+y_ij only a_r is, and if y_ir = y_jr+y_ij only b_r is. Otherwise neither is. For a_i a_j (length y_ij), a_r has y_ir, y_jr and b_r has ℓ+y_ir, ℓ+y_jr. Both are on the line iff r is outside i,j; only a_r iff r is between; otherwise neither.
- Negative triple: all near distances are ℓ, all far ones 2ℓ. For a_i a_j (length ℓ) both a_r (ℓ, 2ℓ) and b_r (2ℓ, ℓ) are on the line. For a_i b_j (length 2ℓ), a_r (ℓ, ℓ) is on it and b_r (2ℓ, 2ℓ) is not.

(The other near and far pairs give the same F and S by exchanging the names a,b everywhere.) So
 F(λ) = {i,j} ∪ {r positive, between i,j},
 S(λ) = {r positive, outside i,j} ∪ {r negative} = F(μ) \ {i,j}, which is (A),
 S(μ) = {r positive, between i,j}.

(B): let line(λ) = line(ν), ν a cross pair of {i',j'} ≠ {i,j}, with i' ∉ {i,j}. As i',j' ∈ F(λ), i' is positive and between i,j, and j' is the same or lies in {i,j}. So any distance y between a member of {i',j'} and a different member of {i,j} is at most y_ij, and y_ii', y_ji' < y_ij ≤ ℓ.
*No r is negative for i,j.* The triples (i,i',r), (j,i',r), (i,j,i') contain y_ii' or y_ji', which are < ℓ, so they are positive by (N). By (Four) (i,j,r) is positive.
*No u is positive and outside i,j.* Suppose there is one; exchanging i and j if needed, y_iu = y_ij+y_ju. Then y_ij, y_ju < ℓ. u is single for λ, so also for ν, and u ∉ {i',j'} since these are full.
For g ∈ {i',j'} \ {i,j}: y_iu ≤ y_ig+y_gu ≤ y_ig+y_gj+y_ju = y_iu, so y_gu = y_gj+y_ju. This also holds for g = i, and for g = j with y_jj = 0. Moreover y_gu < y_iu ≤ ℓ if g ≠ i. As i',j' are not both i, one of y_i'u, y_j'u is < ℓ and the triple (i',j',u) is positive. (The triples (i',j',i) and (i',j',j), when they have three different indices, are also positive, since y_ii', y_ji' < ℓ.)
- If ν is near, u is between i',j': y_i'j' = y_i'u+y_j'u = y_i'j+y_j'j+2y_ju > y_i'j' by the triangle inequality for y. Impossible. (The y's satisfy it on positive triples; for j' = j the claim is y_i'j ≥ y_i'j+2y_ju, also impossible.)
- If ν is far, u is outside i',j'. Exchanging i',j' if needed, y_i'u = y_i'j'+y_j'u, so y_i'j = y_i'j'+y_j'j, with y_gj read as 0 when g = j. (After this exchange we no longer know which of the two is outside {i,j}, only that {i',j'} ≠ {i,j}.) So i' ≠ j. If j' ≠ j, then j ∈ F(ν) is between i',j', so y_i'j' = y_i'j+y_jj', which contradicts the previous equation. If j' = j, then i' ∉ {i,j}, so i' is between i,j: y_ij = y_ii'+y_i'j. And i ∈ F(ν) is between i',j: y_i'j = y_ii'+y_ij. Together 2y_ii' = 0. Impossible.

So S(λ) = ∅, which is (B). ∎

**Corollary 4.** Let μ₀ be a number with √μ₀ ≥ 2k+1, and let X have diameter at most 2ℓ, at most k distances and fewer than μ₀ lines. Then no line of X has more than 3√μ₀ pairwise disjoint generators of length ℓ.
Proof. Q ≤ 2k+1 ≤ 3√μ₀, or C(Q,2) < μ₀, so Q < 1+√(2μ₀) ≤ 3√μ₀. ∎

**Corollary 5.** Let X be as in Corollary 4 with diameter at most 2δ. For each δ' > δ, fewer than 3μ₀^1.5 pairs of X have distance δ'.
Proof. Two generators ab, ac of one line, both of length δ', would need bc = 2δ' > 2δ. So the generators of length δ' of a line are pairwise disjoint, and Corollary 4 with ℓ = δ' gives at most 3√μ₀ for each of fewer than μ₀ lines. ∎

## 3. Endgame
**Lemma 6.** Let Y have N ≥ 4 points, diameter at most 2δ, at most k distances and fewer than μ₀ lines, √μ₀ ≥ 2k+1. Suppose each point has at most ζN other points at distance ≠ δ, with ζ ≤ 1/4. Put s = N²/(96 μ₀^1.5). If s ≥ 4 then 40 ζ^(1/4) μ₀ ≥ N.

Proof. At least N(N−1−ζN)/2 ≥ N²/4 pairs have distance δ. For a line L let h_L be the number of its generators of length δ, and H_L the graph they form. Lines with h_L < N²/(8μ₀) account for fewer than N²/8 pairs. So the other lines ("rich") have Σh_L ≥ N²/8.

*Large classes.* For a point b and a line L let P_b(L) = {a : ab = δ, line(ab) = L}. If a ≠ a' are in P_b(L), then b,a,a' are collinear with ab = a'b = δ, so aa' = 2δ and b is between them. Let L be rich. By Corollary 4 a maximal matching of H_L has at most 3√μ₀ edges, so its ends, at most 6√μ₀ points, meet every edge. Assign each edge to one of these ends that it contains. Ends b with |P_b(L)| < h_L/(12√μ₀) receive at most h_L/2 edges in all. The other ends receive at least h_L/2, and for them |P_b(L)| ≥ h_L/(12√μ₀) ≥ N²/(96 μ₀^1.5) = s. Hence, over all (b,L) with |P_b(L)| ≥ s ("large classes"), Σ|P_b(L)| ≥ N²/16.

*A line with many generators of length 2δ.* Let T be the number of triples (b,{a,a'}) with a ≠ a' in the same large class at b. T ≥ (N²/16)(s−1)/2 ≥ N²s/64. Sort them by (b, line(aa')). There are fewer than Nμ₀ such keys, so some b and some line M have t ≥ Ns/(64μ₀) pairs {c_j,c_j'}, j = 1..t, t ≥ 1, each inside a large class P_j at b, each generating M, with c_jc_j' = 2δ.
Any third point of P_j is at distance 2δ from both c_j and c_j', so it is not in M: M ∩ P_j = {c_j,c_j'}. So different pairs lie in different classes at b, and those are disjoint. Let U be the union of the sets P_j \ {c_j,c_j'}. Then |U| ≥ t(s−2) ≥ ts/2 and U ∩ M = ∅.

*Contradiction with density.* Let v ∈ U and 1 ≤ i ≤ t. If vc_i = vc_i' = δ then v ∈ line(c_ic_i') = M, false. So v is at a distance ≠ δ from c_i or c_i' (and differs from both). Summing over v and i, the 2t points c_i,c_i' have in total at least t|U| incidences with other points at distance ≠ δ. (The c_i,c_i' are distinct points, as the classes are disjoint.) So 2t·ζN ≥ t|U| ≥ t·ts/2, i.e. 4ζN ≥ ts ≥ Ns²/(64μ₀), so s² ≤ 256ζμ₀. Inserting s gives N⁴ ≤ 96²·256·ζμ₀⁴, and (96²·256)^(1/4) < 40. ∎

## 4. Descent and conclusion
Suppose a space V on n points with at most k ≥ 2 distances has fewer than μ₀ := n^(1+γ) lines, γ = 1/(20·9^k). "Large n" depends on k only. For i = 1..k put γ_i = 8γ·9^(i−1) and ε_i = n^(−γ_i). Then
 Σ_{j<i} γ_j = γ(9^(i−1)−1) < 1/20 and γ_i < 1/20.

*Descent.* Some distance δ_0 occurs on at least C(n,2)/k pairs, so some b has at least (n−1)/k points at distance δ_0. Let X_1 be the set of these points. It has diameter at most 2δ_0. For i ≥ 1, given X_i of diameter at most 2δ_(i−1): if some distance δ < δ_(i−1) occurs on at least ε_i C(|X_i|,2) pairs of X_i, call it δ_i, take b ∈ X_i with at least ε_i(|X_i|−1) points of X_i at distance δ_i, and let X_(i+1) be the set of these; its diameter is at most 2δ_i. Otherwise stop. Since δ_0 > δ_1 > ... are among k values, this stops at some X = X_i with 1 ≤ i ≤ k. Put δ = δ_(i−1). For large n, with c = 1/(k2^k),
 |X| ≥ c·n^(1−γ(9^(i−1)−1)) ≥ c·n^0.95.

*Almost all distances in X are δ.* Each distance below δ occurs on fewer than ε_i|X|²/2 pairs, and each one above δ on fewer than 3μ₀^1.5 (Corollary 5). Now μ₀^1.5 ≤ n^1.51 while ε_i|X|² ≥ c²n^(1.9−0.05) = c²n^1.85. So for large n fewer than kε_i|X|² pairs of X have distance ≠ δ. Fewer than |X|/4 points have more than 8kε_i|X| others at distance ≠ δ. Delete those points. The rest, Y, has N ≥ 3|X|/4 points, each with at most ζN others at distance ≠ δ, where ζ = 11kε_i. For large n, ζ ≤ 1/4, √μ₀ ≥ 2k+1, and s = N²/(96μ₀^1.5) ≥ 4 because N² is of order at least n^1.9.

*Conclusion.* Lemma 6 gives, with c' > 0 depending only on k,
 n^(1+γ) = μ₀ ≥ N/(40ζ^(1/4)) ≥ c'·n^(1−γ(9^(i−1)−1)+γ_i/4) = c'·n^(1−γ(9^(i−1)−1)+2γ·9^(i−1)) = c'·n^(1+γ(9^(i−1)+1)) ≥ c'·n^(1+2γ),
which is false for large n. ∎

## 5. What is computed
Nothing in the proof relies on a computer. [matching_check.py](matching_check.py) tests Lemma 3 and the "private line" statement on the all-red and all-purple families (other types are enumerated in exhaustive mode but their line counts are skipped): all families with 3 pairs for ℓ ≤ 5 and 4 pairs for ℓ ≤ 3 (integer distances), and several thousand random families with 5 to 8 pairs ([output](records/matching_check.txt)). No failure. This is evidence, not proof.
