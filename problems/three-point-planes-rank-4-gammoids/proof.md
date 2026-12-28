# Conjecture 3.2 of arXiv:2611.20960v2 is true: three-point planes in rank-4 gammoids (candidate proof)

Work in progress, 28 December 2026. AI-written, reviewed by AI only (Claude, an earlier Gemini Neon review, then GPT Sol). Not peer reviewed. The theorem also has a [Lean proof](lean/README.md), by a partly different route. Novelty not established. See [provenance](PROVENANCE.md).

Source: Geelen, Gerards, Whittle, "Triples in matroid circuits", arXiv:2611.20960v2, Section 3.

**Theorem.** Let M be a rank-4 gammoid. Then M has a plane with exactly three points, or the points of M are the
union of two skew long lines. (Long: at least 3 points. Skew: union of rank 4.)

Points are rank-1 flats, so we delete loops and all but one element of each parallel class; the result is a gammoid with
the same lattice of flats. **From now on matroids called simple have elements = points.**

## Inputs (CITED)
- (C1) Gammoids are closed under minors, and are representable over the reals (Oxley, *Matroid Theory*, 2nd ed.,
  Section 3.2 and Cor. 11.2.18, both as quoted in the source paper).
- (C2) Menger's theorem. (C3) de Bruijn-Erdős: A >= 3 noncollinear points of a simple rank-3 matroid
  (any linear space) span at least A lines.

## Lemma 1 (PROVED). A simple gammoid M of rank r >= 2 on n elements satisfies  sum_L (|L|-2) <= n - r,  over its long lines L.

*Set-up.* Let G be a digraph on a finite set V, X ⊆ V, E ⊆ V, with M the gammoid on E. For any W ⊆ V let r(W) be the
maximum number of disjoint W-X paths; this is a gammoid M0 on V with M = M0|E.

(a) *|X| = r.* By Menger choose an r-vertex set S meeting all E-X paths. There are r disjoint E-X paths, so there are r disjoint
S-X paths, one from each vertex of S. Let V' be the set of vertices all of whose paths to X meet S (S included). Replace V by V',
X by S, and delete arcs leaving S. The matroid on E is unchanged. Delete vertices with no path to X. So |X| = r and M0 has no loops.

(b) *M0 simple.* For R ⊆ V put ∂R = (R∩X) ∪ {v ∈ R : v has an out-neighbour outside R}. Every path from R to X meets ∂R, so
r(R) <= |∂R|. Let C be a parallel class of M0. By Menger there is p with every C-X path meeting p; the set of
vertices all of whose paths to X meet p (p included) has rank 1 and contains C, so equals C, and ∂C = {p}, p ∈ C.
Redirect to p every arc entering C from outside, delete C\p, and, if E meets C (in one element e, as M is simple), rename e as p.
Each linkage uses at most one path that meets C, since every such path passes through p. Compress its segment inside C to p. Conversely, lift a redirected arc to its original head in C, or start at e if the renamed ground element is used as a start, then follow a path inside C to p. This preserves the rank of every subset of the retained vertices, with e identified with p when E meets C. Repeat until M0 is simple. X keeps size r.

(c) *Regions.* Let L be a long line of M. By Menger there is a 2-set S meeting all L-X paths. Let R_L be the set of vertices
all of whose paths to X meet S (S included). Then ∂R_L ⊆ S: a vertex of R_L \ S is not in X, and its out-neighbours are in R_L. So
2 = r(L) <= r(R_L) <= |∂R_L| <= 2, giving |∂R_L| = 2 and R_L ∩ E = L. Put I_L = R_L \ ∂R_L, so |I_L| = |R_L| - 2, I_L ∩ X = ∅ and
out-neighbours of I_L lie in R_L.

(d) *|∂| is submodular:* |∂(R∩R')| + |∂(R∪R')| <= |∂R| + |∂R'|. A vertex in ∂(R∩R') lies in both sets and is in X or has an arc leaving R or R',
so is in ∂R ∪ ∂R'. A vertex in ∂(R∪R') is in ∂R or ∂R' (whichever set contains it). A vertex in both ∂(R∩R') and ∂(R∪R') lies in R∩R' and
is in X or has an arc leaving R∪R', so is in ∂R ∩ ∂R'.

(e) *The I_L are disjoint.* Let L ≠ L' be long lines. R_L ∪ R_L' contains L ∪ L', of rank >= 3, so |∂(R_L∪R_L')| >= 3 and by (d)
|∂(R_L∩R_L')| <= 1. Hence R_L∩R_L' has rank <= 1, so at most one vertex, as M0 is simple and loopless; if there is one, it has rank 1, so it
is in ∂(R_L∩R_L'). A vertex of I_L ∩ I_L' would be in R_L∩R_L' but not in ∂(R_L∩R_L'). So I_L ∩ I_L' = ∅.

(f) *Matching.* Let B ⊆ E be a basis of M and take r disjoint B-X paths; they start at all of B and end at all of X. For v ∈ V\X let φ(v) be the
successor of v if v is on one of the paths, and φ(v) = v otherwise. φ is injective, with image V\B, and φ(v) is v or an out-neighbour
of v. So φ(I_L) ⊆ R_L \ B.

(g) *Count.* Let D = V\E, let D0 be the members of D in no R_L, and J = ∪ I_L. φ maps J injectively into V \ (D0 ∪ B), a set of size
|V| - |D0| - r, as B ⊆ E. By (e), |J| = sum_L (|R_L| - 2) = sum_L (|L| - 2) + sum_L |R_L ∩ D|, and the last sum is at least |D| - |D0|. So
sum_L (|L| - 2) <= |V| - |D0| - r - |D| + |D0| = n - r. ∎

## Lemma 2 (PROVED). Let T be a finite noncollinear set in the real projective plane and f a point not in T. Some line contains exactly two points of T and misses f.

*Proof.* Apply a projective map taking f to the vertical direction at infinity and T into the affine plane (choose the line sent to infinity through f
and missing T). Suppose every nonvertical line spanned by T has at least 3 points of T. T is not collinear, so there are pairs (p, ℓ), with p ∈ T and ℓ a nonvertical line spanned by T, p ∉ ℓ
(two points with different x-coordinates span such an ℓ). Choose one with the least vertical distance d > 0 from p to ℓ. Let p' be the point of ℓ
vertically above or below p. If ℓ had two T-points a, b strictly on the same side of p', a nearer, then the line pb is spanned, nonvertical, misses a, and
its vertical distance from a is d·|x_b - x_a| / |x_b - x_p| < d, a contradiction. So ℓ has at most one T-point strictly on each side and, having at least 3, exactly one on each
side, and p' ∈ T.
Let q ∈ {p, p'}, q* the other one, and let m be a line through q and a T-point off the vertical line pp'. The pair (q*, m) also has distance d, so m also has exactly
three T-points: q and one strictly on each side. (*)
Use coordinates (affine map, reflecting if needed) with p' = (0,0), p = (0,1). For a T-point (x,y) with x ≠ 0 put u = 1/x, s = y/x. The line to p' has slope s and the line to p has slope s - u.
Start with a T-point with u0 > 0 and slope s0 (one exists on ℓ). By (*) for p' there is a T-point with the same s0 and u1 < 0; by (*) for p there is then a T-point with u2 > 0
and s2 - u2 = s0 - u1, so s2 = s0 + u2 - u1 > s0. Repeating gives T-points with strictly increasing s, contradicting finiteness. ∎

(The case without f is the Sylvester-Gallai theorem.)

Lemma 2 follows by projective duality from Corollary 6 of Jonathan Lenchner and Hervé Brönnimann, *On the Number of Euclidean Ordinary Points for Lines in the Plane*, Geombinatorics 16(1), 2006.

## Proof of the Theorem
Let M be simple of rank 4 on n elements, and suppose M has **no three-point plane**. Fix a real representation of M (C1); span and intersections below are of
the projective subspaces, and a flat of M is the set of elements in a subspace spanned by elements.

**Step 1: choosing v.** By Lemma 1, sum_L |L| <= 3 sum_L (|L| - 2) <= 3(n-4) < 3n, so some element v lies on h <= 2 long lines. Call an element x ≠ v *light* if the line
vx has only the points v, x. T is the set of light elements, A = |T|. So M consists of v, T and the h long lines through v.

**Step 2: T ∪ {v} has rank <= 3.** Let N be the simplification of M/v, a simple rank-3 gammoid. Its points are the A light elements and h *heavy* points, one for each long line through v.
Lines of N are planes of M through v. A line of N with exactly two points, both light (a, b), would be the three-point plane {v,a,b}; there is none.
Suppose T is not collinear in N. Then T spans at least A lines of N (C3), and each has at least 3 points of N, so the sum in Lemma 1 for N is at least A. But by Lemma 1 it is at most
A + h - 3 <= A - 1, a contradiction. So T lies in a line of N (or has at most one point).

As M has rank 4, h >= 1.

**Step 3: h = 1.** Let F be the long line through v. M = F ∪ T has rank 4 and T ∪ v has rank <= 3, so T ∪ v spans a plane Q, F ⊄ Q, and F ∩ Q = v. Hence A >= 2. The plane Q has exactly the elements T ∪ v.
If A = 2, Q is a three-point plane, a contradiction. So A >= 3.
If T is not collinear, by Sylvester-Gallai some line o has exactly two elements a, b of T, and v ∉ o as a is light. Take w ∈ F \ v. The plane spanned by w and o meets Q in o and meets F in w only
(otherwise it contains F, so v, so v ∈ o). So it is {w,a,b}, a contradiction. So T is collinear, a long line, and M = F ∪ T has rank 4: M is the union of two skew long lines.

**Step 4: h = 2 is impossible.** Let F1, F2 be the long lines through v and P the plane they span; Fi' = Fi \ v, of size >= 2. Some t ∈ T is outside P. For a ∈ F1', b ∈ F2', a plane through a, b other than P meets
P in the line ab, F1 in a only and F2 in b only.

*4.1: T has rank <= 2.* If A = 1, then for any a ∈ F1' and b ∈ F2' the plane spanned by a, b, t has exactly those three elements. Thus assume A >= 2. The line K spanned by T misses v because the elements of T are light. Since t ∉ P, it meets P in a point k ≠ v. There are a ∈ F1', b ∈ F2' with k ∉ ab:
if k ∈ F1, choose a ≠ k (then ab meets F1 in a only); similarly if k ∈ F2; if k is on neither, fix a, and at most one b ∈ F2' is on the line ak. Choose t ∈ T \ P. The plane abt
meets K only in t (it meets K in t, and if it contained K it would contain k, giving k ∈ ab). So the plane is {a,b,t}, a contradiction.

*4.2: T has rank 3.* By Step 2, T spans a plane Q containing v. Q ≠ P since t ∉ P. Let g = Q ∩ P, a line through v.

*4.2(i): g is F1 or F2,* say F1. Then F2 ∩ Q = v and the elements in Q are F1 ∪ T; the others are F2'. The set (F1 ∪ T) \ v is not collinear: it contains F1', which spans F1, and an element t ∉ F1.
By Lemma 2 in Q with f = v, some line o misses v and has exactly two elements a, b of (F1 ∪ T) \ v. For w ∈ F2', the plane spanned by w and o meets Q in o, and F2 only in w (else it contains v ∈ Q, so v ∈ o). So it is {w,a,b}, a contradiction.

*4.2(ii): g ≠ F1, F2.* Then F1, F2 meet Q only in v. Let o be a line with exactly two elements of T (an *ordinary line of T*). v ∉ o, since T is light. Put q_o = o ∩ g, so q_o ≠ v (o ≠ g as v ∈ g).
For a ∈ F1', the plane spanned by a and o meets Q in o, F1 only in a (else v ∈ o), and P in the line a q_o. It is not a three-point plane, so it has an element of F2, not v; that is, the line a q_o meets F2 in an element of F2'.
The same holds with F1, F2 exchanged. So projection from q_o is a bijection F1' → F2'. Take the affine chart of P with g at infinity. F1 and F2 become parallel lines, v their common
point at infinity, and projection from q_o becomes translation by a nonzero vector τ in the direction q_o. It maps the finite set F1' onto F2', so τ is the difference of their centroids and does not depend on o. So **all ordinary lines of T pass through one
point q ∈ g**, q ≠ v (there is an ordinary line by Sylvester-Gallai).
- If q ∉ T, this contradicts Lemma 2 for T and f = q.
- If q ∈ T and T \ q is not collinear, Lemma 2 for T \ q and f = q gives a line missing q with exactly two elements of T \ q, an ordinary line of T missing q, a contradiction.
- If q ∈ T and T \ q lies on a line K, then q ∉ K as T has rank 3. Also v ∉ K, as T is light and |T \ q| >= 2. K ⊄ P: otherwise T ⊂ P. Let k = K ∩ P ∈ g. So k ≠ v and k ≠ q.
  Take a1 ≠ a2 in F1' and bi = ai + τ ∈ F2'. In the chart the lines a1b2, a2b1 have directions τ + (a2 - a1) and τ - (a2 - a1), which are not parallel to τ nor to each other, as a2 - a1 ≠ 0 is not
  parallel to τ. So neither contains q, and at most one contains k. Let ab be one missing k. Take t ∈ (T \ q) \ P. The plane abt meets P in ab, so contains neither q nor k; so it does not contain K, and meets K only in t.
  Its elements are a, b, t: a three-point plane, a contradiction.

So M is the union of two skew long lines. ∎

## Remarks
- The two outcomes exclude each other (a plane meeting two skew long lines in 3 points contains 2 points of one, so all of it); the theorem does not need this.
- Reality is used in Lemma 2 and in the centroid argument (characteristic 0); the gammoid hypothesis only through Lemma 1, for M and M/v.
- So the proof gives more (PROVED by the same argument): a simple rank-4 real-representable matroid with an element v on h <= 2 long lines, for which si(M/v) satisfies the
  inequality of Lemma 1, has a three-point plane or is the union of two skew long lines.

## Credit
The inequality of Lemma 1 is already published: Zhen Chen and Zhuo Li, "Excluding a line from gammoids", arXiv:2609.21315, Proposition 1.3 (statement read by the first reviewer; their proof not compared). It is not claimed as new here.
