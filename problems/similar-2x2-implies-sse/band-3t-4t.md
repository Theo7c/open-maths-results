# Similar implies strong shift equivalent for 2x2 matrices with 3t < −det ≤ 4t

*Work in progress, 26 December 2026. **Paper proof with exact computer checks, reviewed by AI only.** Not checked by a human mathematician and not peer reviewed. Since 28 December 2026 the theorem is also [verified in Lean](lean-band/README.md), with none of the cited inputs of section 2 assumed; that proof is AI-written and was [reviewed by GPT](reviews/review-gpt-sol-lean-band.md) on 30 December, with no human review. Novelty is not established and no priority is claimed; the prior-art search was bounded (see [BAND-3T-4T-PRIOR-ART.md](BAND-3T-4T-PRIOR-ART.md)). How the note was made and reviewed is in [BAND-3T-4T-PROVENANCE.md](BAND-3T-4T-PROVENANCE.md).*

This note does **not** solve the catalogue entry `similar-2x2-implies-sse`. It overlaps the open registry node `similar-2x2-implies-sse.R1.H2.R1.H2` only for t < 128 (a finite set): that node's cubic clause forces −det > 4t once t ≥ 128. It has not been submitted to the catalogue.

An independent GPT 6.2 Sol (OpenAI) review of the two working notes combined here returned HOLDS WITH FIX. Its fixes are applied here and marked [fix a] to [fix d]. A second independent GPT 6.2 Sol review of the combined text returned READY AFTER LISTED FIXES; those fixes were applied verbatim, and the result has not been re-reviewed.

Labels: **[P]** proved on paper here. **[M]** machine-checked with exact integers. **[C]** cited, not re-proved here.

## Theorem

**Theorem.** For every t ≥ 1, any two similar nonnegative integer 2x2 matrices with trace t and 3t < −det ≤ 4t are strong shift equivalent over Z+.

"Similar" means similar over Z, that is by a matrix in GL2(Z).

**Proof outline.** For t ≥ 22 this is Theorem B (section 5) together with Theorem 1 (section 6). For t ≤ 21 it is an exact finite census (section 7). Section 8 assembles the two.

## 1. Conventions

- t is the trace, p = −det > 0, e = p − 3t. The band is 1 ≤ e ≤ t.
- Matrices are written row by row. "~" means strong shift equivalent (SSE) over Z+. A **move** goes from C = RS to C' = SR with R, S nonnegative integer matrices, possibly rectangular.
- P = [[0,1],[1,0]], U = [[1,1],[0,1]], L = [[1,0],[1,1]].
- A ~ PAP by one move (R = AP, S = P).
- Transposing a chain (and reversing the order of the factors) shows that A ~ B implies Aᵀ ~ Bᵀ. So any bridge proved between two matrices also holds for their P-images and their transposes.
- Since det < 0, a nonnegative matrix [[a,b],[c,d]] in our range has b, c > 0.
- If A = [[a,b],[c,d]] and EAE⁻¹ are both nonnegative with E = U or L, then A ~ EAE⁻¹ by one move [P]: take R = AE⁻¹, S = E. Only R ≥ 0 needs proof. For E = U, R = [[a,b−a],[c,d−c]]. Nonnegativity of UAU⁻¹ gives d ≥ c, and b < a would give ad ≥ ac > bc, contrary to det A < 0. For E = L, R = [[a−b,b],[c−d,d]]. Nonnegativity of LAL⁻¹ gives a ≥ b, and c < d would give ad ≥ bd > bc, again a contradiction.
- K0 = [[0,1],[p,t]]. When p+t−1 is even, r = (p+t−1)/2 and R0 = [[1,2],[r,t−1]].

## 2. Cited inputs

Nothing else outside this note is used.

1. **Jeandel, [arXiv:2609.03567](https://arxiv.org/abs/2609.03567), Theorem 3, case k = 3** [C]. For all nonnegative integers x, y, z, the matrices C = [[x+z, x+4z],[y+3z, y+z]] and D = [[x+z, (x+4z)(y+3z)],[1, y+z]] are SSE over Z+ (stated as 17 steps). Used at e = 5 (section 5) and for 14 small (t,p) in the census (section 7). The statement was checked against the paper; the chains were not replayed.
2. **River dictionary** (an earlier unpublished independent audit from this project, §3, resting on Conway, *The Sensual (Quadratic) Form*) [C]. Used: the description in section 3 below.
3. **One-negative three-move bridge** ("B1neg"; an earlier unpublished working note, §3, independently audited by AI). Used: its statement and factors, restated in 4.1.
4. **Four-state bridge** (an earlier unpublished working note, independently audited by AI). Used only inside the census; restated in 4.3.
5. **Repaired period lemma** ("Lemma F"; an earlier unpublished independent audit, §3). Used only at e = 5. In our words: take a nonsquare discriminant, so the river of A repeats periodically, and each matrix occurs exactly once per period (two edges with the same matrix differ by a determinant +1 element commuting with A, which acts on the river as a shift). Suppose every run of bad matrices on the rivers of A's GL2(Z) class is bridged except one particular run Γ and its image PΓP. Then all nonnegative matrices of the class are SSE. The reason: if A and PAP are not similar by determinant +1, each river loses one run per period, leaving one connected arc, and the swap joins the two rivers; if they are, a determinant −1 element shifts the single river by half a period and sends M to PMP, so the two remaining arcs are swap images of each other.

Parts of the construction in 4.2 come from an earlier unpublished working note; its factors are printed in full here, so it is not a black box.

## 3. The river [fix a]

Fix A nonnegative with det A = −p < 0 and trace t ≥ 1, and let Q(v) = det(v, Av), of discriminant t² + 4p.

- The SL2(Z)-conjugates of A with both off-diagonals positive are the images of the edges of the **strict-sign river** of Q (edges of Conway's topograph whose two face values have strictly opposite signs). The river is one connected path. The map from edges to matrices is onto (not necessarily one-to-one), and neighbouring edges differ by conjugation by U^±1 or L^±1.
- If the discriminant is **not a square**, the river is infinite in both directions and periodic.
- If the discriminant **is a square**, the river is **finite**, running from lake to lake. A step onto a zero face is not part of it.
- In the band with t ≥ 22 the only square case is **e = 9**: t² + 4p = t² + 12t + 4e is a square only if it equals (t+6)², since it is congruent to t² mod 4 and e ≤ t.

A matrix on the river with a negative diagonal entry is called **bad**. Consecutive nonnegative matrices on the river are joined by one move. So the SL2 class is SSE-connected once the two ends of every maximal run of bad matrices are joined. A run that reaches a finite end of the river (a lake) has nonnegative matrices on one side only and separates nothing. A GL2(Z) class consists of at most two SL2(Z) classes. If there are two, conjugation by P exchanges them and is one move.

## 4. Bridges

### 4.1 One negative diagonal entry (B1neg) [C]

Let W, T be integer matrices, with W = [[α,β],[γ,η]] ≥ 0 with det W = 1, T = [[−n,B],[Q,H]] with n ≥ 1, B, Q > 0, H ≥ 0, det T < 0, and suppose X = TW and Y = WT are nonnegative. Then X ~ Y in three moves. (If the negative entry is bottom right, apply P first.)

With j = ⌈nα/β⌉, E = I₃ + n·e₃₂, rows of X written (a,b), (c,d):

- R1 = [[0,0,1],[1,j,0]], S1 = [[c−jα, d−jβ],[α,β],[a,b]];
- C1 = S1R1, R2 = C1E⁻¹, S2 = E;
- R3 = E S1 W⁻¹, S3 = W R1 E⁻¹.

Then X = R1S1, S1R1 = R2S2, S2R2 = R3S3, S3R3 = Y, and all six factors are nonnegative.

### 4.2 The ten-step family and Theorem F

**Family** [P, M]. Let m, N ≥ 1 and (a_i, b_i), i = 1,2,3, integers. Put P_i = a_i + b_i and s_i = m·a_i + (m+1)·b_i (here P_i is a number, not the matrix P). Let M = [[a3,b3],[m·a1+(m+1)·a2, m·b1+(m+1)·b2]] and K = [[Nm,1],[N(m+1),1]]. Suppose

1. a2, b1, b2 ≥ 0;
2. N·a3+a1, N·a3+a2, N·b3+b1, N·b3+b2 ≥ 0;
3. P_i ≥ 0 and 0 ≤ s_i ≤ (2m+1)·P_i.

Then A = MK and B = KM satisfy A ~ B in ten moves.

*Proof.* By 3 choose integers U_i, V_i with U_i + V_i = s_i, 0 ≤ U_i ≤ m·P_i, 0 ≤ V_i ≤ (m+1)·P_i, and put x_i = m·P_i − U_i ≥ 0, y_i = (m+1)·P_i − V_i ≥ 0. The factor pairs are below (rows separated by "/"). A = R1 S1, S_i R_i = R_(i+1) S_(i+1), and S10 R10 = B. Each identity is polynomial, using a_i = (m+1)P_i − s_i and b_i = s_i − m·P_i; every entry is nonnegative under 1 to 3. QED

| i | R_i | S_i |
|---|---|---|
| 1 | 0, 0, 1 / 1, m, 0 | N·s2, P2 / N(s1+s2), P1+P2 / N·s3, P3 |
| 2 | 0,1,0 / 1,1,0 / 0,0,1 | P1, mP1, N·s1 / P2, mP2, N·s2 / P3, mP3, N·s3 |
| 3 | NU1, NV1, mP1, (m+1)P1 / NU2, NV2, mP2, (m+1)P2 / NU3, NV3, mP3, (m+1)P3 | 0,0,1 / 0,0,1 / 1,0,0 / 0,1,0 |
| 4 | y3, NU3, mP3, V3 / y3, NU3, mP3, V3 / y1, NU1, mP1, V1 / y2, NU2, mP2, V2 | 0,0,0,1 / 1,0,0,0 / 0,0,1,0 / 0,N,0,1 |
| 5 | x2, y2, U2, V2 / x3, y3, U3, V3 / x1, y1, U1, V1 / Nx3+x2, Ny3+y2, NU3+U2, NV3+V2 | 0,0,1,0 / 1,0,0,0 / 0,N,1,0 / 0,0,0,1 |
| 6 | y1, U1, b1, x1 / y2, U2, b2, x2 / Ny3+y1, NU3+U1, Nb3+b1, Nx3+x1 / Ny3+y2, NU3+U2, Nb3+b2, Nx3+x2 | 0,1,0,0 / 0,0,1,0 / 0,0,0,1 / 1,0,0,1 |
| 7 | a2, U2, b2, x2 / Na3+a1, NU3+U1, Nb3+b1, Nx3+x1 / Na3+a2, NU3+U2, Nb3+b2, Nx3+x2 / Na3+a1+a2, NU3+U1+U2, Nb3+b1+b2, Nx3+x1+x2 | 1,0,0,0 / 1,1,0,0 / 0,0,1,0 / 0,0,0,1 |
| 8 | 1,0,0 / 0,1,0 / 0,0,1 / 0,1,0 | a2, U2, b2, x2 / Na3+a1+a2, NU3+U1+U2, Nb3+b1+b2, Nx3+x1+x2 / Na3+a2, NU3+U2, Nb3+b2, Nx3+x2 |
| 9 | b2, mb2, a2 / Nb3+b1+b2, m(Nb3+b1+b2), Na3+a1+a2 / Nb3+b2, m(Nb3+b2), Na3+a2 | 0,0,1 / 0,1,0 / 1,m,0 |
| 10 | Na3+a2, Nb3+b2 / Na3+a1+a2, Nb3+b1+b2 / m(Na3+a1+a2)+a2, m(Nb3+b1+b2)+b2 | 0,0,1 / 1,m,0 |

**Theorem F** [P]. Let m, n, H, B, Q be positive integers and put W = [[1,m],[1,m+1]], T = [[−n,B],[Q,−H]]. Suppose mQ ≥ (m+1)H and there are integers h, b1, b2 ≥ 0 and q ≥ 1 with

- mq = n + (m+1)h and q ≤ Q,
- m·b1 + (m+1)·b2 = B, b2 ≥ H, b1 ≥ H, m·b1 ≥ (m+1)q.

Then X = TW and Y = WT are nonnegative and X ~ Y (one swap and ten moves).

*Proof.* Apply the family with N = 1, (a1,a2,a3) = (−q, h, Q), third coordinates (b1, b2, −H). Then M = PT, K = WP, so MK = PXP and KM = Y. Condition 1 is h, b1, b2 ≥ 0. Condition 2 is Q−q ≥ 0, Q+h ≥ 0, b1−H ≥ 0, b2−H ≥ 0. In condition 3: P = (b1−q, h+b2, Q−H) ≥ 0, and s = ((m+1)b1−mq, mh+(m+1)b2, mQ−(m+1)H) ≥ 0. The upper bounds s_i ≤ (2m+1)P_i say (a) m·b1 ≥ (m+1)q for i = 1, and hold automatically for i = 2, 3. QED

**Corollary F1** (m = 1) [P]. Let A = [[a,b],[c,d]] ≥ 0 have positive off-diagonals, **det A < 0**, 2a < b and d < c, and let A' = (LU)A(LU)⁻¹ be nonnegative. Then A ~ A' if either b−a ≥ 3(c−d) and 3a+2d ≥ b+2c, or 2d ≥ c and 4a+d ≥ 2b.

*Proof.* T = A(LU)⁻¹ = [[−n,B],[Q,−H]] with n = b−2a, B = b−a, H = c−d, Q = 2c−d. With h = 0, q = n, b2 = H, Theorem F reads B ≥ 2H + max(H, 2n), which is the first condition. The second is the same test for the transposed chain (B and Q exchanged). QED

**Aside on the other signs [fix c].** Suppose A and (LU)A(LU)⁻¹ are nonnegative, det A < 0, and either 2a ≥ b or d ≥ c. Write T = A(LU)⁻¹ as above. Its off-diagonal entries B and Q are positive. If B ≤ 0, then b ≤ a and the upper-right entry B−H of (LU)T forces d ≥ c. If Q ≤ 0, then d ≥ 2c and the upper-left entry 2a−b+Q of (LU)T forces b ≤ 2a. In either case bc ≤ ad, contrary to det A < 0. Thus T has at most one negative entry and 4.1 applies, or one move suffices when T ≥ 0. For A = [[2,1],[2,5]], det A > 0 and the (LU)-conjugate is [[2,2],[1,5]], while A(LU)⁻¹ = [[3,−1],[−1,3]] has two negative off-diagonals.

### 4.3 Four-state bridge (census only) [C]

Let W, T be integer matrices, with W = [[α,β],[γ,η]] ≥ 0, det W = 1, T = [[−n,B],[Q,−H]] with n, B, Q, H > 0, and X = TW, Y = WT nonnegative. Put V = Bγ − Hη − nα and Z = Qβ − nα − Hη. If there are positive integers u ≡ −Hη (mod γ) and v ≡ −nα (mod β) with u(V−u) ≥ nH and v(Z−v) ≥ nH, then X ~ Y in three moves through 4x4 matrices.

## 5. Theorem B: t ≥ 22 [P, using C]

**Theorem B.** Let t ≥ 22 and 3t < p ≤ 4t. If t is even and p = 3t+7, assume also K0 ~ R0. Then any two similar nonnegative 2x2 integer matrices with trace t and determinant −p are SSE.

(Theorem 1 supplies the assumption, so it can be dropped.)

### 5.1 All bad matrices [fix b]

A bad matrix is, up to P, G = [[−k,b],[c,t+k]] with k ≥ 1; up to transpose, b ≤ c. Then bc = p − k(t+k) > 0, and k ≤ 3 because 4(t+4) > p. Its two candidate neighbours on the river are

- X = L⁻¹GL = [[b−k, b],[t+2k+c−b, t+k−b]],
- Y = UGU⁻¹ = [[c−k, t+2k+b−c],[c, t+k−c]].

**Single gaps: k ≤ b ≤ c ≤ t+k.** X and Y are both nonnegative, so G is a run of length one. Y = WXW⁻¹ with W = [[2,1],[1,1]], and the middle matrix is XW⁻¹ = [[−k, b+k],[c+k, t−b−c]].

If b+c ≤ t, use B1neg. The bounds, using b+c ≤ μ + bc/μ when μ ≤ b, c:

| k | bc | cases | bridge |
|---|---|---|---|
| 3 | p−3t−9 ≤ t−9 | b+c ≤ t | B1neg |
| 2 | p−2t−4 ≤ 2t−4 | b = 2 gives c ≤ t−2; b ≥ 3 gives b+c ≤ (2t−4)/3+3 ≤ t | B1neg |
| 1 | p−t−1, in [2t, 3t−1] | b ≥ 4: b+c ≤ (3t−1)/4+4 ≤ t | B1neg |
| 1 | | b = 3, c ≤ t−3 | B1neg |
| 1 | | b = 3, c = t−2 or t−1 (2t ≥ 7+c) | F1 |
| 1 | | b = 2, c = t or t+1, so p = 3t+1 or 3t+3 (2t ≥ 5+c) | F1 |
| 1 | | b = 1: c ≥ 2t, so not a single gap | — |

The F1 test for a single gap, after applying P, reads c ≥ 2k and 2t ≥ k+2b+c (then PTP has the Theorem F sign pattern with m = 1, n = b+c−t, B = c+k, Q = b+k, H = k).

**Everything else lies on a run through K0 or R0.**

- If b ≥ k and the gap is not single, then c > t+k. The product bounds exclude this for k = 2, 3 and force b ≤ 2 for k = 1.
- The cases b < k are (k,b) = (2,1), (3,1), (3,2).
- For b = 1 (any k), conjugating by L⁻¹ lowers k by one and keeps b = 1. So the matrix lies on the river run through K0.
- For (k,b) = (3,2), L⁻¹ gives a (k,b) = (1,2) gap with c > t+1, and a further L⁻¹ step gives R0. The same holds for k = 1, b = 2, c ≥ t+2; here c = (p−t−1)/2, so e is odd and e ≥ 5.

### 5.2 Run words [fix b]

A letter E means M ↦ EME⁻¹. Words are read left to right from K0 or R0. A dash means that no separate run from R0 occurs. At the starting edge take the difference-side superbasis. For M = [[a,b],[c,d]], its third face has value δ = c − d + a − b. Take U for δ < 0 and L for δ > 0, and stop at a lake when δ = 0. In the oriented basis these steps replace v by v−u or u by u−v, respectively. After either replacement the edge just traversed is on the sum side of the new basis, so the same difference-side rule applies again. In particular, at a top-left-negative matrix δ = c − b − t − 2k.

| e = p−3t | from K0 | from R0 (odd e ≥ 5 only) |
|---|---|---|
| 1–6 | LLU to Y2 | e = 5: LUL to PR0ᵀP |
| 7 | LLUL to PR0ᵀP | LULL to PK0ᵀP |
| 8 | LLULL to PK0ᵀP | — |
| 9 | LL to a lake end | L to a lake end |
| 10 | LLLUUU to K0ᵀ | — |
| 11 | LLLUU to R0ᵀ | LLUUU to K0ᵀ |
| 13 | LLLU to Z_u | LLUU to R0ᵀ |
| other e ≥ 12 | LLLU to Z_u | odd e ≥ 15: LLU to Z'_v |

Here Y2 = [[p−2t−6, 3t+9−p],[p−2t−4, 3t+6−p]]; Z_u = [[u−3, t+7−u],[u, t+3−u]] with u = p−3t−9; Z'_v = [[v−3, t+8−v],[v, t+3−v]] with v = (p−3t−9)/2. Since b and c of each river matrix are positive and the words are forced by the sign rule, these are all the maximal runs, up to P and transpose. [M: the words were replayed for 22 ≤ t ≤ 60.]

### 5.3 Bridging every run

**e = 1, 2, 3, 4, 6** (K0 to Y2). Apply P: the middle matrix is [[−e, t+e],[3,−2]] for W = [[1,2],[1,3]]. Use Theorem F with m = 2, which needs 2q = e+3h and q ≤ 3: take q = 2, 1, 3, 2, 3 for e = 1, 2, 3, 4, 6, so h = (2q−e)/3 ≥ 0. Solve 2b1+3b2 = t+e with b2 = 2 or 3 according to the parity of t+e; then b1 ≥ 5, so b1, b2 ≥ 2 = H and 2b1 ≥ 3q.

**e = 5.** Theorem F with m = 2 would need q = 4 > 3. Instead:

- *The K0 run.* Here Y2 = [[t−1,4],[t+1,1]]. Take Jeandel's C, D at (x,y,z) = (0, t−2, 1): C = [[1,4],[t+1,t−1]], D = [[1,4t+4],[1,t−1]], with C ~ D, hence Cᵀ ~ Dᵀ. Now PY2P = Cᵀ, and Dᵀ = [[1,1],[4t+4,t−1]] = L⁻¹K0L, one move from K0. So Y2 ~ K0.
- *The R0 run* (r = 2t+2) joins R0 to PR0ᵀP. Its transpose is its P-image, so exactly one run type and its P-image remain, and every other run on these rivers is bridged. The discriminant (t+6)² − 16 is strictly between (t+5)² and (t+6)², so it is not a square, and the period lemma (input 5) applies.

**e = 7** (p = 3t+7). Up to P and transpose there is one run type, joining K0 to PR0ᵀP (the R0 row of the table is its image). One move gives K0 ~ K0ᵀ: R = [[0,1],[1,t]], S = [[p,0],[0,1]].

- *t odd* (p even): K0 ~ PR0P in one move, R = [[0,1],[2,1]], S = [[p/2,(t−1)/2],[0,1]]. Transposing, K0ᵀ ~ PR0ᵀP, so K0 ~ PR0ᵀP.
- *t even* **[fix b]**: Theorem 1 gives K0 ~ R0; its transpose gives K0ᵀ ~ R0ᵀ. So K0 ~ K0ᵀ ~ R0ᵀ ~ PR0ᵀP.

In both parities R0 ~ K0 ~ K0ᵀ ~ PK0ᵀP, which closes the other row. (Theorem 1 also holds for odd t, so it alone would do for every t.)

**e = 8, 10.** The ends are K0 or K0ᵀ up to P: use K0 ~ K0ᵀ and swaps.

**e = 9** (square discriminant, finite river). Each listed bad tail ends at a lake, so it separates no nonnegative matrices [fix a].

**e = 11.** For W = [[7,2],[3,1]] the K0 run has middle matrix [[−3,7],[11,t−22]]: B1neg. **Here t ≥ 22 is used.** The R0 row is its transpose.

**e = 13, from R0.** W = [[5,2],[2,1]], middle matrix [[−3,8],[8,t−17]]: B1neg.

**e ≥ 12, from K0.** u = e−9 ≥ 3. W = [[4,1],[3,1]], middle matrix [[−3,4],[p−3t, 4t−p]]: B1neg. **Here p ≤ 4t is used.**

**Odd e ≥ 15, from R0.** v ≥ 3. W = [[3,1],[2,1]], middle matrix [[−3,5],[r−2t+2, (5t−5−p)/2]], with r−2t+2 = (e+3)/2 > 0 and (5t−5−p)/2 ≥ (t−5)/2: B1neg.

All maximal runs are bridged, or (e = 5) all but one run type and its P-image. With section 3 and, at e = 5, the period lemma, every GL2(Z) class is SSE-connected. QED

## 6. Three explicit chains: Theorems 1–3

Each table lists factor pairs. C1 is the start matrix, C_i = R_i S_i, C_(i+1) = S_i R_i, and S_last R_last is the end matrix. Rows are separated by "/".

### Theorem 1 [P, M]

For every integer t ≥ 8 (even or odd), K0 = 0 1 / 3t+7 t ~ 1 2 / 2t+3 t−1 (that is, R0 at p = 3t+7), in 11 moves.

| i | R_i | S_i |
|---|---|---|
| 1 | 0 1 / 1 t | 3t+7 0 / 0 1 |
| 2 | 0 4 3t-9 / 1 1 t-4 | 1 0 / 0 4 / 0 1 |
| 3 | 1 0 0 / 1 1 0 / 0 0 1 | 0 4 3t-9 / 4 0 t-7 / 1 1 t-4 |
| 4 | 1 0 2 / 0 1 0 / 0 0 1 | 0 2 t-1 / 4 0 t-7 / 2 1 t-4 |
| 5 | 0 0 2 t-1 / 4 2 0 t-3 / 2 1 1 t-2 | 1 0 0 / 0 0 2 / 0 1 0 / 0 0 1 |
| 6 | 1 0 0 / 1 1 0 / 0 1 0 / 0 0 1 | 0 0 2 t-1 / 4 2 0 t-3 / 2 1 1 t-2 |
| 7 | 1 0 3 / 1 2 1 / 1 1 2 | 0 2 t-4 / 3 0 0 / 0 0 1 |
| 8 | 1 1 0 / 0 1 0 / 0 0 1 | t-5 t 2t-15 / 3 0 9 / 1 1 2 |
| 9 | 1 0 0 / 0 1 1 / 0 0 1 | t-5 2t-5 2t-15 / 2 1 7 / 1 2 2 |
| 10 | t-5 2t-5 / 2 1 / 1 2 | 1 0 4 / 0 1 0 |
| 11 | 0 1 / 1 0 | 2 1 / t-1 2t+3 |

*Proof.* Multiply out: the products agree as identities in t. Every entry is a constant or kt+c with k > 0; the binding one is 2t−15, so all entries are nonnegative exactly when t ≥ 8. QED

### Theorem 2 [P, M]

For every integer t ≥ 11, 0 1 / 3t+11 t ~ 1 2 / 2t+5 t−1, in 11 moves. (Theorem B does not need it; the census does.)

| i | R_i | S_i |
|---|---|---|
| 1 | 0 1 / 1 t | 3t+11 0 / 0 1 |
| 2 | 0 4 3t-5 / 1 1 t-4 | 1 0 / 0 4 / 0 1 |
| 3 | 1 0 0 / 1 1 0 / 0 0 1 | 0 4 3t-5 / 4 0 t-11 / 1 1 t-4 |
| 4 | 1 0 2 / 0 1 0 / 0 0 1 | 0 2 t+3 / 4 0 t-11 / 2 1 t-4 |
| 5 | 0 4 2 t-5 / 4 0 0 t-3 / 2 2 1 t-4 | 1 0 0 / 0 0 2 / 0 1 0 / 0 0 1 |
| 6 | 1 0 0 / 1 1 0 / 0 1 0 / 0 0 1 | 0 4 2 t-5 / 4 0 0 t-3 / 2 2 1 t-4 |
| 7 | 1 2 0 / 1 0 2 / 1 1 1 | 4 0 t-5 / 0 3 0 / 0 0 1 |
| 8 | 1 1 0 / 0 1 0 / 0 0 1 | t-4 t+3 t-11 / 3 0 6 / 1 1 1 |
| 9 | 1 0 0 / 0 1 1 / 0 0 1 | t-4 2t-1 t-11 / 2 1 5 / 1 2 1 |
| 10 | t-4 2t-1 / 2 1 / 1 2 | 1 0 3 / 0 1 0 |
| 11 | 0 1 / 1 0 | 2 1 / t-1 2t+5 |

*Proof.* As before; the binding entry is t−11. QED

### Theorem 3 [P, M]

1 2 / 8 3 ~ 1 4 / 4 3, that is (t,p) = (4,13), in 14 moves.

| i | R_i | S_i |
|---|---|---|
| 1 | 0 0 1 / 1 1 0 | 2 1 / 6 2 / 1 2 |
| 2 | 1 0 0 / 0 2 0 / 0 0 1 | 1 1 2 / 1 1 3 / 2 2 1 |
| 3 | 1 1 1 2 / 2 1 1 2 / 0 1 2 4 | 0 0 1 / 0 0 1 / 1 0 0 / 0 1 0 |
| 4 | 4 2 1 0 / 4 2 1 0 / 1 1 1 1 / 0 1 1 2 | 0 0 0 1 / 0 0 1 0 / 0 1 0 0 / 1 0 0 1 |
| 5 | 0 0 1 2 / 1 0 1 1 / 4 1 1 0 / 4 1 2 2 | 1 0 0 0 / 0 1 0 0 / 0 1 1 0 / 0 0 0 1 |
| 6 | 0 0 1 2 / 1 0 1 1 / 5 1 2 0 / 4 1 2 1 | 1 0 0 0 / 0 1 0 1 / 0 0 1 0 / 0 0 0 1 |
| 7 | 0 1 0 0 / 1 0 1 0 / 0 0 1 0 / 0 0 0 1 | 0 0 1 2 / 0 0 1 2 / 5 1 2 0 / 4 1 2 1 |
| 8 | 1 0 0 / 1 0 0 / 0 1 0 / 0 0 1 | 0 0 1 2 / 1 5 3 0 / 1 4 3 1 |
| 9 | 1 0 0 / 0 0 3 / 0 1 0 | 0 1 2 / 5 3 1 / 2 1 0 |
| 10 | 3 2 0 / 4 1 5 / 1 0 2 | 0 0 1 / 0 1 0 / 1 0 1 |
| 11 | 1 0 0 / 0 1 0 / 0 0 2 | 1 0 2 / 4 1 5 / 2 1 1 |
| 12 | 0 1 0 / 1 0 1 / 0 0 1 | 2 0 8 / 1 0 4 / 2 1 2 |
| 13 | 1 1 0 / 0 1 0 / 0 0 1 | 0 1 4 / 0 1 4 / 1 2 3 |
| 14 | 1 0 / 1 0 / 0 1 | 0 1 4 / 1 3 3 |

*Proof.* Multiply out. QED

## 7. The census for t ≤ 21 [M]

**What is computed.** For each t ≤ 21 and each 3t < p ≤ 4t:

1. *Vertices:* all nonnegative (a,b,c,d) with a+d = t and bc = ad+p. This is a finite list and it is complete.
2. *Similarity classes:* the components under the swap M ↦ PMP and the forward river steps. By section 3 these are the GL2(Z) classes.
3. *Proved joins* (a second union-find on the same vertices): swaps; along up to six nonnegative points of each river walk, a join when the middle matrix is nonnegative, has one negative entry (4.1), passes the four-state test (4.3) or fits Theorem F (4.2), and single shears; then K0 ~ K0ᵀ and Theorems 1–3.
4. Only if a class is still split: the family of 4.2 (any m ≥ 1, N ≥ 1 up to the program's bound) and all 2x2 factorizations A = RS with SR nonnegative.
5. Only if still split: Jeandel's C_k ~ D_k and their transposes. The program offers k = 2, 3, 4.
6. A class is *split* if it contains two or more join-components.

Run without Theorems 1–3, over 2t < p ≤ 4t for t ≤ 21 (and p = 3t+5, 3t+7 for 22 ≤ t ≤ 40), the census reports exactly ten split values in the band: (4,13), (8,31), (10,37), (12,43), (12,47), (14,53), (16,59), (18,61), (20,67), (20,71). It was then run with Theorems 1–3.

**Result.** With them, no class with t ≤ 21 and 3t < p ≤ 4t is split.

**The 13 flagged cases** (the final column gives the bridge from section 6):

| (t,p) | joined by |
|---|---|
| (8,31), (10,37), (12,43), (18,61), (20,67), (22,73), (24,79), (26,85) | Theorem 1 |
| (12,47), (14,53), (16,59), (20,71) | Theorem 2 |
| (4,13) | Theorem 3 |

Ten of these have t ≤ 21. The three with t ≥ 22 are also covered by Theorem B with Theorem 1. For (26,85) the first review also confirmed closure through river bridges and nonnegative 2x2 factorizations.

**Dependence on Jeandel.** Without input 1 the census leaves split classes at exactly 14 values: (5,17), (5,19), (6,19), (6,23), (7,23), (8,29), (9,29), (9,31), (10,31), (12,37), (12,41), (14,47), (16,53), (18,59). Re-run for this note: allowing **only k = 3** closes all 14 (k = 2 alone or k = 4 alone closes none). So the theorem needs no other case of Jeandel's result.

**Independent reproduction.** The review's own enumeration, using all four strict-sign shears and swaps, matched the census class partition for all 231 values with t ≤ 21 (20,103 matrices in 596 classes) and three further listed values. It also re-ran the chain replay and the census.

**A qualification on an earlier working summary [fix d].** One of the working notes says that with Theorem F switched off, the values e = 1, 2, 3, 4, 6, t−5, t−2 are left as well as 5 and 7. The script's printed comparison omits e = t−5 at t = 24 (it prints [1,2,3,4,5,6,7,22]). That comparison is illustration only; no step of the proof depends on it.

## 8. Proof of the Theorem

- **t ≥ 22.** Theorem B. Its single assumption (t even, p = 3t+7: K0 ~ R0) is Theorem 1.
- **t ≤ 21.** The census of section 7: every class with 3t < p ≤ 4t is connected, using inputs 1, 3, 4 and Theorems 1–3.

Primality of p is not assumed anywhere. QED

## 9. Scope

- The statement concerns only 3t < −det ≤ 4t. It says nothing about p > 4t.
- With the earlier notes and the literature for smaller p, this is a step on the general 2x2 question, not a solution of it.
- A (4,19) chain from the same working notes lies outside the band and is not part of this theorem.

## 10. Checks

The factor tables of sections 4.1, 4.2 and 6 are complete and can be checked by hand or with any exact matrix multiplier. Standalone scripts for the machine checks are in the folder [`band-3t-4t-checks`](band-3t-4t-checks/README.md) (Python 3, standard library only, run from that folder):

- `verify_band_census.py` checks the census of section 7 for t ≤ 21 (231 values, 20,103 matrices, 596 classes). It decides similarity by reduced binary quadratic forms, not by the river, and multiplies out every chain in the certificate `band_census_cert.json.gz`.
- `verify_band_runs.py` checks, for 22 ≤ t ≤ 60, the runs and words of section 5.2, the single gaps of 5.1 and the bridges of 5.3 with explicit factors. It also checks the chain of Theorem 1 for 8 ≤ t ≤ 200 and a bounded grid of Theorem F chains.

Both printed PASS when re-run on 26 December 2026. Jeandel's chain (input 1) is not included and stays cited. Of the 14 census values that need it, four now have explicit chains found by a bounded search: (5,19), (6,19), (6,23) and (7,23). The other ten use the cited theorem: (5,17), (8,29), (9,29), (9,31), (10,31), (12,37), (12,41), (14,47), (16,53) and (18,59). The e = 5 bridge for t ≥ 22 also uses it. So PASS means the checks hold given that theorem at those places.

The scripts do not cover:

- traces t > 60, where the written proof alone carries the claim;
- the period lemma (input 5) for large t;
- the identities in t, m and n, which are multiplied out only for particular numbers;
- section 4.3 and the aside on other signs in 4.2;
- the river description of section 3. The run check assumes it when it reduces the question to runs; the census check does not.

The first review also reproduced the census class partition with its own enumeration (section 7).

## Review fixes

| First-review fix | Where |
|---|---|
| [a] strict-sign river, periodic or finite; the square case is e = 9 | §3; §5.3 (e = 9) |
| [b] exhaustive gap classification | §5.1 |
| [b] run-word table by e | §5.2 |
| [b] per-e bridges, including even t at e = 7 | §5.3 |
| [c] det A < 0 in the aside on the other signs | §4.2 |
| [d] qualified script summary | §7 |

The second review's replacement texts were applied verbatim in §1, §3, §4.1, §4.2, §4.3, §5, §5.2 and §7, and in the prior-art note. They were not re-reviewed.

Other places where this text differs from the working notes (no result changes):

- The first review lists the first slot of s_i as m·b1−(m+1)q. By the definition of s_i it is (m+1)b1−mq; the printed expression is the slack (2m+1)P1−s1. Section 4.2 uses the correct form. The conditions are the same.
- The first review gives the sign test in the top-left-negative case. Section 5.2 identifies the direction and states the rule at every step in that direction.
- Sections 2 and 7 record a check made for this note: Jeandel's theorem is needed only with k = 3, although the census program also offers k = 2 and 4.
- The factor matrices of the ten-step family (§4.2) are written out from the working program that built them; the working notes only reference it.

## References

- E. Jeandel, *Combinatorial Search for Strong Shift Equivalence*, [arXiv:2609.03567](https://arxiv.org/abs/2609.03567) (2026). Theorem 3, case k = 3, is input 1.
- J. H. Conway, *The Sensual (Quadratic) Form*, Carus Mathematical Monographs 26, Mathematical Association of America, 1997. The topograph and river used in section 3.
