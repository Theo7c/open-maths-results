# Equivalence of cylindrical networks with the same universal response

Target: Lam-Pylyavskyy, arXiv:1104.4998v1, Conjecture 6.3, parts (2') and (1'). Candidate, self-checked. Reviewed by Gemini (a different model family) in two rounds: holds after four minor fixes. GPT Sol did not check this note end to end. No Lean.
"NOTE1" = the companion note on Conjecture 6.3(3') ([published separately](../cylindrical-networks-conductance-recovery/proof.md)) (itself still under review when this was written).
Pointer (added later, not part of the reviewed text): the open items (i)-(iv) at the end of Section 4 are taken up in NOTE2.md.

## 0. Results and what "critical" means

The source calls G critical if "the universal cover of G satisfies this condition; namely, the medial graph has wires which cross as few times as possible". Two readings:
- (A) **lensless**: in the medial graph of the universal cover no wire crosses itself and two wires cross at most once. This is what the disk definition says of the cover, it is what NOTE1 uses, and it forces closed wires to be simple.
- (B) **minimal on the cylinder**: crossings are as few as the homotopy classes on the cylinder allow. Then a closed wire winding k times, with k-1 self-crossings, is allowed.
Conductances are positive, as in Section 2.1 of the source.

| Statement | (A) | (B) | Rests on |
|---|---|---|---|
| (2'), first sentence: same response implies connected by local equivalences | FALSE | FALSE | Theorem 1, self-contained |
| (2'), second sentence: critical and same response implies connected by Y-Delta and R-matrix | true (Theorem 3) | FALSE (Theorem 1) | Theorem 3: Theorem 2 below, NOTE1 Theorem 1 and Prop. 2 |
| (1'): every network can be moved to a critical one | FALSE | not decided here | Theorem 1 and NOTE1 Prop. 2 |

So (2') as a whole fails under either reading, and its critical part holds under (A). The failure has one source, a closed wire winding twice; one extra move removes it in the basic case (Section 4).

**Virtual conductances.** The refutations concern moves between networks with positive conductances. The source derives the R-matrix from "virtual" networks: insert parallel edges p, -p and push p round the cylinder. If signed intermediate networks counted as local moves, the R-matrix would not need separate listing, as it is in (1') and (2'); so I read the conjecture as positive. With signed intermediates the example below IS connected (Section 4).

## 1. The counterexample

Boundary vertices a (left circle), b (right circle), one each. z marks one turn round the cylinder.
- **N(2), n = 1**: one interior vertex w; edges w-a (C1), w-b (D1), and, going round the other way, w-a (C2), w-b (D2). Medial graph: two I wires crossed by two disjoint simple loops.
- **G5**: split w into w', w'' joined by an edge x; w' has edges to a (c1), b (d1); w'' has edges, on the other side of the cylinder, to a (c2), b (d2). Medial graph: the same picture with one more crossing x, of the two loops, which joins them into a single closed wire winding twice.

Eliminating the interior vertices, with S = C1+C2+D1+D2, D = (c1+d1+x)(c2+d2+x) - x^2, p = c1d1, q = c2d2:

| entry | N(2) | G5 |
|---|---|---|
| a to its next translate | C1C2/S | x c1c2/D |
| b to its next translate | D1D2/S | x d1d2/D |
| a to b, powers z, z^-1 (A+, A-) | C2D1/S, C1D2/S | x c2d1/D, x c1d2/D |
| a to b, power 0 (A0) | (C1D1+C2D2)/S | (p(c2+d2)+q(c1+d1)+x(p+q))/D |

All other off-diagonal entries are 0 and rows sum to 0. Put disc = A0^2 - 4 A+ A-. Then
- N(2): disc = ((C1D1 - C2D2)/S)^2, which is 0 when C1D1 = C2D2 (equal radii);
- G5: A0 D > x(p+q) >= 2x sqrt(pq), and A+A- D^2 = x^2 pq, so **disc > 0 always**.

**Example.** G5 with c1=c2=d1=d2=1, x=8 and N(2) with C1=D1=4/3, C2=D2=2/3 have the same universal response: 2/9 for every entry with z or z^-1, A0 = 5/9, diagonal -13/9.

**Theorem 1.** These two positive networks have the same universal response but are not connected by any finite sequence of the source's local transformations (series-parallel, loop removal, removal of interior degree-1 vertices, Y-Delta, each in both directions, and the electrical R-matrix) through positive networks.

Proof. Each move is a move of graphs with this property: for *every* choice of positive conductances on the graph before the move there are positive conductances on the graph after it with the same universal response. Indeed merging and removals are defined for all conductances; for the inverses split a = a/2 + a/2 in parallel, or a into 2a, 2a in series, or add a loop or pendant with any conductance; Y-Delta is a bijection of positive triples; the R-matrix keeps the graph and maps positive conductances to positive ones for all radii, because the formulas of the source's Theorem 4.3 are ratios of polynomials with positive coefficients. (At equal radii Q = 0, so p = 0 and it is the identity. That remark alone would not be enough here, since a sequence may apply the R-matrix to other N(2) parts with unequal radii.) Suppose a sequence led from the example N(2) to the example G5. Run the same sequence of graph moves from the graph N(2) with all conductances 1. It ends with positive conductances on the graph G5 whose response has disc = 0. That contradicts disc > 0. QED

The proof covers any further move with the stated property. It refutes the first sentence of (2'). Under reading (B) both networks are critical: a closed curve winding twice has at least one self-crossing and meets each I wire at least twice, and G5 attains this. So the second sentence fails under (B).

**Corollary ((1') fails under (A)).** G5 (any positive conductances) cannot be moved to a lensless network.
Proof. Let H be a lensless network reached from G5. Start the same sequence from the example conductances: then H, with some positive conductances, has the response of the example N(2), which is lensless. By NOTE1 Prop. 2, H has the matching of N(2) and m = 2. So H has two I wires, not interlaced with each other or with any translates, hence uncrossed; no II wires; and two disjoint simple loops, each crossing each I wire once. That is the medial graph of N(2) (up to uncrossed contractible circles, i.e. isolated interior vertices, which carry nothing). Now H and G5 are connected, contradicting the argument of Theorem 1. QED

Remark. Kenyon's survey (arXiv:1203.1256, Section 6.4.1) says without proof that, if there is a I wire, "we can 'untwist' the river strands so that they are all parallel and noncrossing". Theorem 1 shows that positive Y-Delta, series-parallel and R moves cannot do this; Section 4 gives a move that does it in the basic case.

## 2. The topological statement (T)

*Diagram*: finitely many wires in the closed annulus M, each an arc with two distinct ends on the boundary circles or a closed curve, in general position (transverse double points in the interior only, all ends distinct). *Lensless*: as in (A), and no closed wire is contractible. Then an arc wire joins opposite sides (I) or the same side (II), and closed wires (III) are simple, since a wire winding k > 1 times crosses its translate or itself in the cover, and pairwise disjoint: two crossing closed wires would have lifts that cross infinitely often. A II wire and a III wire are disjoint: the lifts would cross an even number of times. A *flip* is a triangle move on a triangular face whose three crossings are distinct points of M.

**Theorem 2 (T).** Two lensless diagrams with the same ends, the same matching of ends in the universal cover, and the same number m of III wires are connected by isotopies fixing the boundary and flips.

The method (Ringel's theorem in small disks plus shortening) is that of de Graaf-Schrijver, JCTB 70 (1997) 134-156, whose theorem is for closed curves on a surface and so does not cover arcs. External input (CITED, there Theorem 2): **Ringel's theorem**: two systems of simple arcs in a closed disk, in general position, with the same pairs of ends, any two arcs crossing at most once, are connected by isotopies fixing the boundary and triangle moves inside the disk.

*Metric.* Give M the hyperbolic metric of the set of points at distance <= R from the closed geodesic K of a hyperbolic cylinder. Its boundary is strictly convex, so in the cover any two points are joined by a unique geodesic, whose interior avoids the boundary. For p in M, also on or near the boundary, B(p, r) means the hyperbolic ball of the ambient cylinder intersected with M. Let r_0 be so small that for r <= r_0 the ambient ball is embedded and B(p, r) is a disk; it is convex as an intersection of convex sets, and its boundary contains no geodesic segment, so chords between its boundary points have their interior inside. Two distinct geodesics of the cover meet at most once, and transversely.

*Step 1: chord replacement.* Let D be lensless and piecewise smooth, B a ball as above, its boundary transverse to D and free of crossings, and its circular part free of wire ends. B lifts to the cover, so the pieces of D in B are simple arcs, two of which cross at most once; no closed wire lies in B. Replace each piece by the geodesic chord with the same ends, then perturb slightly to remove multiple points. Two chords cross at most once. By Ringel's theorem the new diagram is obtained from D by isotopy and triangle moves inside B. Their crossings are distinct in M because B is embedded: these are flips. Flips do not change how often two wires cross in the cover, so the new diagram is lensless. No wire gets longer, apart from an arbitrarily small perturbation.

*Step 2: shortening.* Let [D] be the class of D under isotopy and flips and Lambda the infimum of total length over piecewise smooth members. Take D_i in [D] with total lengths tending to Lambda, each wire parametrised at constant speed. By Arzela-Ascoli, after passing to a subsequence, each wire w_i converges uniformly to a curve w. The lengths are bounded below, since the wires are not contractible and arcs have distinct ends. **Claim: w is a geodesic.** Fix t_0, p = w(t_0), and r in (r_0/2, r_0) such that Step 1 applies to B = B(p, r) and every D_i (each D_i excludes a set of radii of measure 0, including those where the circle meets a crossing or a wire end, so r exists). Let J_i be the component of w_i^{-1}(B) containing t_0. Since speeds are bounded, J_i contains a fixed neighbourhood of t_0 (one-sided if t_0 is an end). Step 1 gives a member of [D] shorter than D_i by at least length(w_i|J_i) minus its chord, up to an error 1/i. As no member is shorter than Lambda, this gain tends to 0. So w_i|J_i, at constant speed, gets uniformly close to its chord, and w is a geodesic of constant speed near t_0. This proves the claim.
 Uniform limits keep ends and homotopy classes. So each arc wire tends to the geodesic of the cover with its ends, which depends only on the matching; each III wire tends to K.

*Step 3: comparison.* Let D, D' be as in the theorem and D_i, D'_i the sequences of Step 2. Both converge to the same model: the geodesics of the arc wires, and K taken m times. Different arc wires (and different lifts) have different geodesics; none is K. Let V_1, ..., V_l be small disjoint disks round the points of M where the model crosses itself (including the points on K, if m >= 1). On each segment of the model between consecutive points of this kind choose a short geodesic transversal s in a ball B_s; take these balls disjoint from each other and from the V_j. Let N be a thin neighbourhood of the model, cut across by each s. If K is not met by an arc wire (or m = 0), treat K separately: near it there are only m disjoint simple essential loops, unique up to isotopy.
 For i large apply Step 1 in each B_s. Because w_i is uniformly close to its limit w, for each passage of w through B_s exactly one piece of w_i in B_s goes from near the entry point to near the exit point; all other pieces have both ends close together. After replacement the first kind crosses s exactly once and the second kind does not cross s. Everything stays in N: N, the V_j and the B_s are fixed first, and then i is taken so large that every w_i is within epsilon of its limit, epsilon much smaller than the width of N. The ends of each piece in B_s are then within epsilon of the model, so its chord is close either to the model's chord or to a point of the model.
 Now cut N along all the s. The components are embedded disks, each with at most one V_j. In each disk U, D_i is a system of simple arcs, one for each passage of a wire, pairwise crossing at most once: U lifts to the cover, where two arcs in the lift of U are parts of two different wires of the cover (lifts of different wires, or two different lifts of one wire), or of the same one, and D_i is lensless. Which points on the cuts and on the boundary are joined is read off from the model, the only choice being the order of the m III strands on the cuts of K. They are disjoint essential simple loops, so their order from left to right is the same on all cuts; label them by it. The same holds for D'_i. After an isotopy along the cuts both have the same end pairs in each disk, and Ringel's theorem in each disk connects them by isotopy and flips. QED

(The subtle point about triangles whose crossings coincide on the cylinder disappears: every move takes place in an embedded disk.)

## 3. The critical part of (2')

**Theorem 3.** Let G, G' be lensless cylindrical networks with positive conductances, every component meeting the boundary, with the same universal response. Then they are connected by star-triangle transformations and the electrical R-matrix. (Uses NOTE1 Theorem 1 and Prop. 2.)

Proof. Isolated boundary vertices are those with zero rows; they agree, and we drop them. By NOTE1 Prop. 2 the medial graphs have the same matching and the same m.
 *A canonical diagram with these data.* Cut M by an essential circle c into a left and a right annulus. Call the parts M_L and M_R, and give each its own hyperbolic metric with strictly convex boundary, as in Section 2; they are glued only topologically. Give c one point for each I wire, in the order of the right ends of the I wires. Lift to the cover and label the lifts of these points by the lifted right ends e, in the same order and compatibly with translation: c_e. On M_R take the geodesic arcs from c_e to e (no relative winding) and the right II wires. On M_L, for each lifted I wire from a left end u to a right end e, take the geodesic arc from u to c_e, so that all the winding prescribed by the matching in the cover takes place on M_L, and the left II wires. Perturb. On the right the I wires are pairwise uncrossed, because the points c_e have the order of the ends e. Insert m parallel loops along c. Two I wires cross at most once, on the left; a I wire crosses a II wire at most once; left and right II wires are disjoint; loops miss the II wires and cross each I wire once. So the diagram is lensless and canonical in the source's sense.
 By Theorem 2 both medial graphs are carried to this diagram by isotopies and flips. A flip is a star-triangle transformation: a triangular face has no boundary interval, so if it is black it is an interior vertex with three distinct edges, and if white it is a triangle of three distinct edges bounding a face. These preserve the universal response (apply them to whole orbits in the cover). So G and G' become networks on one canonical graph with conductances c, c' and the same response. By NOTE1 Theorem 1, c and c' agree at all crossings without a III wire, and differ at the I-III crossings by the action of S_m through the electrical R-matrix. QED

**Corollary (topological form).** Two lensless networks have medial graphs with the same matching and the same m if and only if their graphs are connected by star-triangle moves. ("Only if" is Theorem 2; flips change neither matching nor m.)

## 4. A move that repairs the example

**Lemma 4 (absorption).** Let N(2)+x be the network N(2), any n >= 1, sitting inside any positive network, with one more edge x > 0 placed as in the source's Figure 5: it joins M_1(0) to M_1(2) next to M_1(1), so that the two loops of N(2) cross once. Then there are positive conductances on N(2) alone giving the same universal response of the whole network.

Proof. For s > 0 let M(s) be the conductance with which an extra edge s returns to its place after being pushed once round the cylinder by 2n star-triangle moves (source, Section 4.1). All intermediate conductances are positive and depend continuously on s; M(s) > 0; M is bounded, because the last triangle-producing step gives bd/(q+b+d) < bd/(b+d) with b, d original conductances. So s - M(s) < x at s = x, and s - M(s) tends to infinity; hence s - M(s) = x for some s > x. Write x as parallel edges s and x - s < 0. Push s once round: N(2) gets new positive conductances and the edge returns as M(s), parallel to x - s, with sum 0. Every step is an identity of Schur complements with nonzero pivots (the star centres have positive total conductance), so the response is unchanged. QED

G5 is N(2)+x after one Y-Delta move (at w'). So with absorption added to the list of moves, G5 becomes N(2), and the solution s plays the role of the parameter p of the R-matrix.

**Open.** (i) Repaired (1'): every cylindrical network can be moved to a lensless one by the source's moves and absorption (or an analogue for closed wires winding k >= 3 times, where Lemma 4 does not apply directly, because the push of one crossing is blocked by the next one). GAP, not claimed. A natural first step is the analogue of Theorem 2 for reduction, which would leave I and II wires, simple loops and multiply wound closed wires. (ii) The repaired first sentence of (2') would follow from (i) and Theorem 3. (iii) (1') under reading (B). (iv) (5') is not touched.

## 5. Checks (COMPUTED), `python check.py`
- Exact rational arithmetic: the example's two responses agree, also with the other N(2) solution (2/3, 4/3, 2/3, 4/3).
- 3000 random rational choices: disc(G5) > 0 and equals the formula; disc(N(2)) = ((C1D1-C2D2)/S)^2; 0 when C1D1 = C2D2.
- Lemma 4: 300 random cases, n = 1..5, 4 values of z: positive solution found each time, responses agree to 5.4e-13 (floating point).
- Theorem 2 was not tested by computer.
- Likeliest places for an error: Step 3 (behaviour of D_i near the cuts), Step 2 at wire ends, and the dependence on NOTE1.
