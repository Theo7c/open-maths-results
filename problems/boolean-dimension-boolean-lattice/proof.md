# A linear lower bound for the Boolean dimension of the Boolean lattice

Status: AI-written proof, checked by one AI reviewer of the author's model family and by a cross-family AI final review (GPT 6.2 Sol, OpenAI), which found it holds; see PROVENANCE.md. Not peer reviewed. [Lean](lean/README.md) verifies the general bound of Theorem 7.1, that at α = 13/25 the coefficient lies strictly between 0.0126 and 0.01261 (so 0.0126 n ≤ bdim(B_n)), and that bdim(B_n) = Θ(n), using n orders for the upper bound. Novelty and priority are not established.

Labels: PROVED / CITED (source and number) / COMPUTED (script and range) / HEURISTIC / GAP. No GAP is known in the proof of Theorem 7.1. Section numbers (3, 6, 7, 8) are those of the reviewed notes; the sections left out are not used in the proof.

Notation as in arXiv 2307.16671v2: a Boolean realizer of $B_n$ of size $d$ is $((L_1,\dots,L_d),\phi)$ with $A\subseteq B \iff \phi([A\le_{L_i}B]_{i})=1$ for all $A,B$.

## 3. Reduction to oracle communication complexity (PROVED)
**Lemma 3.1.** Suppose $B_n$ has a Boolean realizer of size $d$. Then set disjointness $\mathrm{DISJ}_n(A,C)=[A\cap C=\emptyset]$ has a deterministic protocol that asks $d$ non-adaptive Greater-Than queries on numbers in $[2^n]$ and then applies a fixed function. Hence $\mathrm{bdim}(B_n)\ge D^{\mathrm{GT}}_{\mathrm{na}}(\mathrm{DISJ}_n)\ge D^{\mathrm{GT}}(\mathrm{DISJ}_n)$, where cost means the number of GT queries.
*Proof.* Alice holds $A$ and Bob holds $C$; put $B=[n]\setminus C$. Query $i$ compares Alice's number $\mathrm{pos}_{L_i}(A)$ with Bob's $\mathrm{pos}_{L_i}(B)$. Concretely, query $i$ asks the strict GT bit $[\mathrm{pos}_{L_i}(A)>\mathrm{pos}_{L_i}(B)]$ on numbers in $[2^n]$, and the protocol complements the answer, which gives the non-strict comparison $[\mathrm{pos}_{L_i}(A)\le\mathrm{pos}_{L_i}(B)]$ of the definition, ties included; this is one query per order. The output is $\phi$ of the $d$ complemented answers. This equals $[A\subseteq B]=\mathrm{DISJ}_n(A,C)$. ∎

## 6. Literature found (CITED)
- **Chattopadhyay, Lovett, Vinyals, "Equality alone does not simulate randomness", CCC 2019, LIPIcs 137, paper 14** (PDF from drops.dagstuhl.de, LIPIcs.CCC.2019.14, read 2026-12-28T14:07Z).
  - §2: P^A protocols; cost = number of oracle answers; oracle input length unbounded ("we omit the additional term"). P^GT is named explicitly.
  - Def. 3.2: for α∈(1/2,1) the α-area of a set of rectangles is Σ|R_i|^α; relative α-area q_α(M)=p_α(M)/|M|^α.
  - Lemma 3.4: if f has a P^A protocol of cost c, then q_α(M_f) ≤ q_α(M_A)^c.
  - Lemma 3.5: β-dense 1s and 1-rectangles of size ≤ δ|M| give cost Ω(log(β δ^{α-1})) (we re-derive this below).
  - Lemma 3.6/3.7: monotone (GT-type) matrices have bounded relative α-area for every α∈(1/2,1). The text says: "It follows that Lemma 3.5 holds for both EQ and GT with 1/2<α<1."
  - Lemma 4.9: P^EQ(DISJ_n)=Ω(n), via Lemma 3.5 with α=1/2+1/100, β=(3/4)^n, δ=2^{-n}. **Since Lemma 3.5 holds for GT with the same α, the same proof gives P^GT(DISJ_n)=Ω(n).** CLV state the theorem only for EQ, so this corollary is implicit there. We re-prove it in full in §7, so we do not rely on that.

## 7. Theorem: bdim(B_n) ≥ c·n with c ≈ 0.0126 (PROVED, self-contained; method CITED from CLV)

**Credit and scope.** This theorem is a short corollary of Chattopadhyay, Lovett and Vinyals (CCC 2019, LIPIcs 137:14): their Lemma 3.5 holds for GT oracles (stated after their Lemma 3.7), and the proof of their Lemma 4.9 then gives P^GT(DISJ_n) = Ω(n) at once. The linear lower bound is theirs in substance; what is added here is only the translation to Boolean dimension (§3) and a self-contained write-up. Earlier work on the same query model: according to a December 2026 note by T. Werby (Zenodo, doi 10.5281/zenodo.25293439), Gröger and Turán ("On linear decision trees computing Boolean functions", ICALP 1991, LNCS 510, 707-718) already had the four-rectangle split behind Lemma 7.2 and linear lower bounds for inner product; Werby cites it from the 1990 preliminary report (University of Illinois at Chicago, Research Report in Computer Science No. 44). A September 1990 report version is hosted by G. Turán (https://homepages.math.uic.edu/~gyt/papers/GrogerTuranICALP.pdf); the cross-family final reviewer read it and reports that its Lemma 1 has the equal-side split and its §5 extends the inner-product bounds to arbitrary separable tests, and found no disjointness or Boolean-dimension result in it. We have not read it ourselves, nor the 1991 proceedings text. The Stabbing Planes paper (arXiv 1710.03219v3, Theorem 20; statement and surrounding text read, proof not checked) gives a real-communication lower bound for disjointness of about n^(1/5) rounds, which it says CLV improved to Ω(n/log² n); both are weaker than linear. Related, not read: the literature on real communication complexity (Krajíček 1998; Hrubeš-Pudlák), where comparisons of real numbers are the basic step. The first reviewer found a rounding slip in CLV's printed proof of their Lemma 3.6 (at a = 5, b = 3); we do not rely on it and use our own Lemma 7.2. Not checked: whether the bound also follows directly from those real-communication results; Nešetřil-Pudlák 1989 and Gambosi-Nešetřil-Talamo were not read.
**Theorem 7.1.** For every n ≥ 1 and every α∈(1/2, log2(3)−1),
  bdim(B_n) ≥ n·(log2 3 − 1 − α) / log2 κ_α,  where κ_α = 2/(4^α − 2).
With α = 13/25 = 0.52 the coefficient lies strictly between 0.0126 and 0.01261, so 0.0126·n ≤ bdim(B_n) (Lean). The explicit coefficient is a specialisation of CLV's method; Lemma 7.2 is the independent proof of the split used here. Lean obtains Θ(n) from the upper bound n. Together with ⌈5n/6⌉ (CITED 2307.16671v2), **bdim(B_n)=Θ(n)**. This answers q:bdim_lat for order of magnitude, against the authors' stated belief of o(n).

Setup. Take a realizer ((L_1..L_d),φ). Let I be the 2^n×2^n inclusion matrix, I(A,B)=[A⊆B], and M_i(A,B)=[A ≤_{L_i} B]. Then I = φ(M_1,…,M_d) entrywise.

**Def.** A 0/1 matrix is *monotone* if, after permuting rows and columns, entries do not decrease along rows or down columns. Each M_i is monotone: order rows by decreasing L_i-position and columns by increasing L_i-position. Every submatrix of a monotone matrix is monotone.

**Lemma 7.2 (split; cf. CLV Lemma 3.6, own proof).** An a×b monotone matrix M with a ≥ 2 splits into rows {1..a1}∪{a1+1..a} and columns {1..b1}∪{b1+1..b}, with 1 ≤ a1 ≤ a−1. R1 = top-left is all 0, R2 = bottom-right is all 1, and (2a1−a)(2b1−b) ≥ 0. Hence |R1|+|R2| ≥ |R3|+|R4|, where R3, R4 are the off-diagonal blocks.
*Proof.* Let z(i) be the number of 0s in row i, a prefix of the row. z is non-increasing in i; set z(0)=b and z(a+1)=0. For any a1 and any b1∈[z(a1+1), z(a1)]: rows ≤ a1 have ≥ b1 leading zeros, so R1=0, and rows > a1 have ≤ b1 zeros, so R2=1.
- a even: take a1=a/2, any admissible b1. The product is 0.
- a odd: let c=z((a+1)/2). If c ≥ b/2, take a1=(a+1)/2 and b1=c (admissible, since c=z(a1)); both factors are ≥ 0. If c < b/2, take a1=(a−1)/2 and b1=c (c=z(a1+1)); both factors are < 0.
- In every case 1 ≤ a1 ≤ a−1 when a ≥ 2. Finally, with a2=a−a1 and b2=b−b1, |R1|+|R2|−|R3|−|R4| = a1b1+a2b2−a1b2−a2b1 = (a1−a2)(b1−b2) = (2a1−a)(2b1−b) ≥ 0. ∎

**Lemma 7.3 (cf. CLV Lemma 3.7).** Every monotone M has a partition into monochromatic rectangles with Σ|R|^α ≤ κ_α|M|^α.
*Proof.* Induction on the number of rows.
- One row: it is a 0-block followed by a 1-block, so the sum is r1^α+r2^α ≤ 2^{1−α}|M|^α ≤ κ_α|M|^α. For α<log2(3)−1 we have 4^α<2.25, so κ_α>8>2^{1−α}. Empty blocks contribute 0.
- a ≥ 2: split by 7.2; R3 and R4 have fewer rows. Let s=|R1|+|R2| ≥ t=|R3|+|R4|. By concavity, Σ ≤ 2^{1−α}(s^α+κ t^α). Normalise s+t=1. Then f(s)=2^{1−α}(s^α+κ(1−s)^α) is decreasing on [1/2,1] when κ>1, since f'(s) ∝ s^{α−1}−κ(1−s)^{α−1} < 0. So f ≤ f(1/2)=(1+κ)2^{1−2α}, and this equals κ exactly when κ=2/(4^α−2). ∎

**Lemma 7.4 (cf. CLV Lemma 3.4).** I has a partition 𝓡 into rectangles, each monochromatic for all M_i at once (hence for I), with Σ_{R∈𝓡}|R|^α ≤ κ_α^d·4^{nα}.
*Proof.* Refine d times. At step i, replace each current rectangle R by the Lemma 7.3 partition of the monotone submatrix M_i|_R. This multiplies Σ|R|^α by at most κ_α. ∎

**Proof of 7.1.** The rectangles of 𝓡 inside I^{-1}(1) partition the 3^n ones of I.
- Each 1-rectangle U×V has |U||V| ≤ 2^n. With S=∪U ⊆ T=∩V we get |U| ≤ 2^{|S|} and |V| ≤ 2^{n−|T|}.
- So Σ_{R⊆I^{-1}(1)}|R|^α ≥ Σ|R|·(2^n)^{α−1} = 3^n 2^{n(α−1)}.
- Combined with 7.4: κ_α^d ≥ 3^n 2^{n(α−1)} 4^{−nα} = 2^{n(log2 3 −1 −α)}. ∎

Remarks.
- (a) The argument never uses that the row order and the column order of M_i coincide. So it bounds the stronger two-sided model: any deterministic protocol with d adaptive GT queries on unbounded integers that computes inclusion or disjointness needs d ≥ c·n. This is the P^GT(DISJ_n)=Ω(n) corollary of CLV. Adaptivity is no obstacle: each current rectangle has a fixed transcript, so its next query is fixed, and the same refinement applies to it.
- (b) It does not contradict bdim(1,B_n)=Θ(n/log n) (Zenodo note). There the matrix is n×2^n with 1-density 1/2 and 1-rectangles of relative size ≥ 1/(2n), so the same bound gives only Ω(log n).
- (c) Constant: maximising (log2 3−1−α)/log2 κ_α over α gives about 0.0126 near α=0.52 (hand computation; see §8 for the scripted value). No attempt to optimise further. The gap to 5/6 remains.

## 8. Computation check on n=6 (COMPUTED, area_check.py, 2026-12-28T14:11Z, about 10 s)
On the published B_6 realizer (5 orders), area_check.py builds the Lemma 7.4 partition using the Lemma 7.2 split rule, for α∈{0.51,0.52,0.55,0.58}. It checks:
- every split step satisfies the Lemma 7.2 assertions;
- every Lemma 7.3 step satisfies Σ|R|^α ≤ κ_α|M|^α;
- the 2283 final rectangles are monochromatic for all 5 orders and for inclusion;
- the 1-rectangles cover exactly 3^6 entries, each of size ≤ 2^6;
- 1-area ≥ 3^n2^{n(α−1)}, and total ≤ κ_α^5 4^{nα}.

All checks pass. Negative control: with only the first 4 orders, the inclusion-monochromatic assertion fails, as it should. The best value found by the script is c = 0.01262 at α = 0.5184.

At n=6 the bound itself is vacuous (it gives d ≥ 0.08), so this tests the logic of the lemmas on real data, not the strength of the bound.

**Release rerun of this check:** all assertions pass (Lemma 7.2 splits, Lemma 7.3 bound, 2283 monochromatic final rectangles, 3^6 entries covered by 1-rectangles, sizes at most 2^6); best constant 0.01262 at α = 0.5184. Run 28 December 2026, 19:04 UTC, under 1 s, on a second machine, unchanged script, input identical to `orders.in`. Same figures as above.
