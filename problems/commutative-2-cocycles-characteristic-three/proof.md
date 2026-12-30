# Commutative 2-cocycles on Lie algebras of classical type in characteristic 3

Target: Dzhumadil'daev-Zusmanovich, arXiv:0907.4780v7, Conjecture 3.3.
Elementary and self-contained. The only outside input is standard facts on root systems and Chevalley
bases (Humphreys, *Introduction to Lie Algebras*, sections 9.4 and 25.1-25.2).

## Setting

K is any field of characteristic 3. Φ is an irreducible root system of rank ≥ 2. L = L_Z ⊗ K, where L_Z
is the Z-span of a Chevalley basis, so L = H ⊕ ⊕_{α∈Φ} K e_α, H is spanned by the h_α, and

- (R1) [h, e_α] = α(h) e_α, with α(h_β) = <α, β^∨> mod 3; [H,H] = 0; [e_α, e_{-α}] = h_α.
- (R2) if α, β, α+β ∈ Φ then [e_α, e_β] = N_{αβ} e_{α+β}, N_{αβ} = ±(r+1), with r ≥ 0 the largest
  integer such that β − rα ∈ Φ. If α+β ∉ Φ ∪ {0} then [e_α, e_β] = 0.
- (R3) α(h_α) = 2 ≠ 0 in K.

"Classical type" (paper, after Conj. 3.2): these algebras, simple or not, and their central simple
quotients. sl(2) = A1 = B1 = C1 is the excluded rank-1 case.
Z(L) = commutative 2-cocycles; B(L) = symmetric φ with φ([x,y],z) = φ(x,[y,z]).
Write d(x,y,z) := φ([x,y],z) + φ([z,x],y) + φ([y,z],x).

**Theorem 1.** Z(L) = B(L), and Z(L/I) = B(L/I) for every ideal I of L.
**Theorem 2.** dim B(L) = 1; dim B(L/I) = 1 for I central and, in type G2, for I the ideal of short roots.

Together these give Conjecture 3.3, including its "hence 1-dimensional" clause, for the split algebras;
the last section treats forms.

## Three facts about roots

**(F1)** For every α ∈ Φ there are β, γ ∈ Φ with β+γ = α and N_{βγ} ≠ 0 in K.
Proof. Φ is irreducible of rank ≥ 2, so some δ ∈ Φ, not proportional to α, has (α,δ) ≠ 0. Replace δ by −δ
to get (α,δ) > 0; then α−δ ∈ Φ. Put β = δ, γ = α−δ. N = ±(r+1) vanishes mod 3 only if r = 2 (r+1 ≤ 3,
because γ+β ∈ Φ and root strings have at most 4 members). Then α−3δ, ..., α is a string of length 4, so
Φ = G2 and α, an end of the string, is long. In G2 with α long, choose δ long at 60° to α: then α−δ is
long and the δ-string through it is that of A2, so r = 0. ∎

**(F2)** Let β ≠ γ in Φ, β+γ ≠ 0, with β = γ as functions on H. Then <β,γ^∨> = <γ,β^∨> = −1; so
β+γ ∈ Φ. Moreover β−γ ∉ Φ, β+2γ ∉ Φ, and N_{−γ, β+γ} = ±1.
Proof. 0 = (β−γ)(h_β) = 2 − <γ,β^∨> mod 3, so <γ,β^∨> ∈ {2,−1}, and likewise <β,γ^∨>. The two numbers
have the same sign and product ≤ 3 (β, γ are not proportional), so both are −1, and β+γ ∈ Φ. If β−γ were
a root, (β−γ)(h_{β−γ}) = 2 ≠ 0 would contradict β = γ on H. So the γ-string through β starts at β, and
r − q = <β,γ^∨> = −1 with r = 0 gives q = 1: β+2γ ∉ Φ. As (β+γ)+γ ∉ Φ, the r-number of the pair
(−γ, β+γ) is 0. ∎

**(F3)** If β+γ = α in Φ, then α and β−γ are not proportional on H unless β−γ = 0 on H.
Proof. Suppose β−γ = cα on H with c ≠ 0 in K. Evaluating at h_α, (β−γ)(h_α) ∈ F_3 and α(h_α) = 2, so
c ∈ F_3, i.e. c = ±1. For c = 1, 2γ = 0 on H; for c = −1, 2β = 0 on H, both against (R3). ∎

## Proof of Theorem 1

**Ideals.** Let π: L → L/I. If φ ∈ Z(L/I), its pullback lies in Z(L) = B(L), and since π is onto φ is
invariant. So it is enough to treat L. Also B(L) ⊆ Z(L): for invariant symmetric φ all three terms of d
equal φ([x,y],z), and 3 = 0.

**Grading.** L is graded by the root lattice Q (H in degree 0, e_α in degree α; true degrees, not mod 3).
For φ ∈ Z(L) and λ ∈ Q let φ_λ agree with φ on L_μ × L_ν when μ+ν = λ and vanish on the other pairs. For
homogeneous x, y, z of total degree λ, d for φ involves only φ_λ. So each φ_λ ∈ Z(L), and φ = Σ φ_λ, a
finite sum. We show φ_λ = 0 for λ ≠ 0. Fix λ ≠ 0 and write φ for φ_λ.

For h ∈ H and roots μ+ν = λ, d(h, e_μ, e_ν) = 0 reads

  (1)  φ([e_μ,e_ν], h) + (μ−ν)(h) φ(e_μ,e_ν) = 0.

*Case A: λ ∉ Φ.* Then φ(H, L) = 0, since a pair of degree λ with one member in H needs λ ∈ Φ. Also
[e_μ,e_ν] = 0, because λ ∉ Φ ∪ {0}. By (1), φ(e_μ,e_ν) = 0 unless μ = ν on H. If moreover μ ≠ ν, (F2)
gives λ = μ+ν ∈ Φ, a contradiction. So the only value left is φ(e_α,e_α), when λ = 2α. By (F1) write
e_α = N^{-1}[e_β,e_γ] with N = N_{βγ}, β+γ = α. Then d(e_β,e_γ,e_α) = 0 gives

  N φ(e_α,e_α) = −φ([e_α,e_β],e_γ) − φ([e_γ,e_α],e_β).

The right side involves values on degree pairs (α+β, γ) and (α+γ, β). Here α+β ≠ 0 (else γ = 2α), so
[e_α,e_β] is 0 or a multiple of e_{α+β}; and α+β ≠ γ (else 2β = 0). Such values were just shown to be 0.
The other term is the same with β, γ exchanged. So φ(e_α,e_α) = 0 and φ = 0.

*Case B: λ = α ∈ Φ.* Let f(h) = φ(h, e_α). d(h,h',e_α) = 0 gives α(h') f(h) = α(h) f(h'). With
h' = h_α and (R3), f = tα for some t ∈ K. For β+γ = α put c = φ(e_β,e_γ). Then (1) reads

  (2)  N_{βγ} t α + c (β−γ) = 0 on H.

Take the pair of (F1), N ≠ 0. If t ≠ 0, then c ≠ 0 since α ≠ 0 on H, so β−γ is a nonzero multiple of α
on H, against (F3). Hence t = 0, that is φ(H, e_α) = 0. Now (2) for an arbitrary pair says
c (β−γ) = 0 on H, so c = 0 unless β = γ on H. In that case use d(e_{−γ}, e_α, e_γ) = 0:

  φ([e_{−γ},e_α],e_γ) + φ([e_γ,e_{−γ}],e_α) + φ([e_α,e_γ],e_{−γ}) = 0.

The third term is 0 since α+γ = β+2γ is neither a root (F2) nor 0 (β = −2γ is impossible). The second is φ(h_γ, e_α) = 0.
The first is N_{−γ,α} φ(e_β,e_γ) = ±c. So c = 0, and φ = 0.

**Degree 0.** So Z(L) is concentrated in degree 0. For D = ad u the form
(D•φ)(x,y) = −φ([u,x],y) − φ(x,[u,y]) is again in Z(L) (paper, Lemma 3.1: d(D•φ)(x,y,z) =
−d(Dx,y,z) − d(x,Dy,z) − d(x,y,Dz)). For φ ∈ Z(L), of degree 0, and u = e_α, e_α•φ pairs L_μ with L_ν
only when μ+ν = −α, so it is a cocycle of degree −α ≠ 0 and vanishes. For u = h ∈ H,
(h•φ)(x,y) = −(μ+ν)(h)φ(x,y) = 0 on L_μ × L_ν, as only μ+ν = 0 contributes. So φ([u,x],y) + φ(x,[u,y]) = 0
for all u: φ ∈ B(L). ∎

**Where rank 1 fails.** Only (F1) uses rank ≥ 2. For sl(2) the degrees ±2α, ±α and 0 give one free
parameter each, dimension 5, matching the known value.

## Proof of Theorem 2

Let φ ∈ B(L), c_α = φ(e_α,e_{−α}), so c_{−α} = c_α. Degree: φ has degree 0 by Theorem 1. Invariance on
(h, e_α, e_{−α}) gives

  (3)  φ(h, h_α) = α(h) c_α,

so φ is determined by the c_α. For α+β+γ = 0 in Φ, φ([e_α,e_β],e_γ) = φ(e_α,[e_β,e_γ]) gives
  (4)  N_{αβ} c_γ = N_{βγ} c_α
(the left side is φ(N_{αβ} e_{−γ}, e_γ), the right side φ(e_α, N_{βγ} e_{−α})).

*Not G2.* All N in (4) are ±1 or ±2, so units. If α, β are non-proportional and not orthogonal then α+β
or α−β is a root, so c_α and c_β determine each other. Φ is irreducible, so one c_α determines φ:
dim B(L) ≤ 1.

*G2.* For long α, β at 120° and −α−β, N = ±1, and the long roots form an A2, so the long c's are determined
by one of them. Take a long, b short, a+b short (angle 150°), g = −a−b. N_{ab} = ±1, while b+g = −a is long with b, g
short at 60°, so N_{bg} = ±3 = 0. By (4), c_g = 0. The Weyl group moves this triple so that g is any short
root; so all short c's are 0 and dim B(L) ≤ 1.

*Existence.* On L_Z take the invariant form with (e_α,e_{−α}) = 2/(α,α), long roots normalised to
(α,α) = 2. Its values are 1 on long roots and 1, 2 or 3 on short ones, and (h_α,h_β) = 4(α,β)/((α,α)(β,β))
= α(h_β)·2/(α,α) is an integer. So it is integral, reduces mod 3 to an invariant form on L, and is nonzero
on long roots. Hence dim B(L) = 1.

*Quotients.* Pullback embeds B(L/I) in B(L), so dim ≤ 1, with equality iff I lies in the radical of the
form. If I is central, I ⊆ H (a central element has no e_α component, by bracketing with h_α and e_{−α}),
and α(I) = 0 for all α; by (3) I is orthogonal to all h_α, and it is orthogonal to every e_α by degree.
In G2 let I be the ideal of short roots, identified as the radical of the reduced form: the short root spaces
and the line spanned by the short coroots lie in the radical (c_α = 0 on short roots, and (3) gives φ(h, h_α) = 0),
while opposite long root spaces pair nontrivially and a long coroot has nonzero self-pairing. So I is in the radical. ∎

So Theorem 2 covers every proper quotient of L, by the following lemma. (Theorem 1 does not use it.)

**Lemma.** Let L be as above (rank ≥ 2, char K = 3) and I an ideal not contained in the centre of L.
If Φ ≠ G2 then I = L. If Φ = G2 then I = L or I = S, the short-root ideal.

*Proof.* H acts diagonalisably with weights in F_3, so I is the sum of its weight components. Roots have
nonzero weight by (R3), so the zero weight space is H.
(i) If h ∈ I ∩ H and α(h) ≠ 0, then [h,e_α] shows e_α ∈ I.
(ii) Let x = Σ a_i e_{β_i} ∈ I with the β_i distinct, equal on H, a_1 ≠ 0. By F2 no β_i − β_1 (i > 1) is a
root (β_i = −β_1 is impossible, as it would give 2β_1 = 0 on H). So
[x, e_{−β_1}] = a_1 h_{β_1} ∈ I, and (i) gives e_{β_1} ∈ I.
A non-central I contains an element as in (i) or (ii), so it contains some e_α.
*Not G2:* all N are units. If α+β is a root then e_{α+β} ∈ I; bracketing with e_{−α} gives e_β, and h_α ∈ I
gives e_{±α} ∈ I. By connectedness I contains every e_β, so I = L.
*G2:* if I contains a long e_a, take b short at 150°: N_{ab} = ±1, so e_{a+b} ∈ I is short. Hence all long
root vectors (an A2 with unit constants) and a short one lie in I. From one short root vector all short
ones follow. Let b, c be adjacent short roots (at 60°). Then c−b is short and at 120° to b; the b-string
through c−b is c−2b (long), c−b, c, so r = 1 and [e_b, e_{c−b}] = ±2 e_c, a unit multiple. Hence e_b ∈ I gives
e_c ∈ I, and going round the six short roots gives them all. (The 60° pair itself does not work: b+c is long,
r = 2 and N_{bc} = ±3 = 0.) So I = L. If I contains no long e_a, then by (ii) it has no component with a long root (long and
short roots never agree on H: long ones vanish on short h_b, where b takes the value 2), and by (i) every
h ∈ I ∩ H is killed by all long roots, so h ∈ K h_b, as dim H = 2 and a(h_a) = 2. So I ⊆ S, and I contains
a short e_b, so I = S. ∎

## Forms over non-closed fields

If L' is a K-form, with L' ⊗ K̄ one of the algebras above (that is, L' becomes isomorphic to one of these algebras
after extending scalars to an algebraic closure.
"Absolutely irreducible" would be the wrong condition: it would exclude sl_3, which has a centre in
characteristic 3), then Z and B are solution spaces of linear systems over K, so
Z(L') ⊗ K̄ = Z(L' ⊗ K̄), and the same for B. Theorems 1 and 2 pass to L'.

## Remark: other isogeny types

The proof of Theorem 1 uses only (R1)-(R3) and that H contains elements h_α acting as stated. So Z = B
also for Lie algebras of any isogeny type (such as pgl_3), where the h_α may fail to span H.
Theorem 2 is not claimed in general there, and its dimension clause can fail:
- Adjoint forms (pgl_{3k}, adjoint E6): dim B = 1 still, for a different reason. Some Σ x_i h_i = 0 with x ≠ 0
  while the simple roots are independent on H, so (3) forces all c_α = 0, and only the square of the
  character L → L/[L,L] ≅ K remains (for pgl3, tr(x)tr(y), well defined as tr(1) = 3 = 0).
- Intermediate types: for Lie(SL_9/μ_3) in characteristic 3 both the reduced normalised form (integral on
  this lattice, since (3ω_1, 3ω_1) = 8) and the square of the character L → L/[L,L] ≅ K are invariant and
  independent. Conversely, (4) leaves at most one free parameter for the root coefficients c_α, and (3) then
  leaves at most one further pairing, on the one-dimensional quotient L/[L,L]. So dim B = 2. This is not a Chevalley-basis
  algebra in the paper's sense, so it is not a counterexample to Conjecture 3.3 as defined there.
  In detail for SL_9/μ_3: the cocharacter lattice is Q^∨ + Z(3ω_1^∨); the added generator pairs integrally with Q^∨
  and its square is 8. The coroot lattice has index 3, so its image in H has codimension one after reduction. The
  difference of two forms with the same root coefficients factors through that one-dimensional quotient in both arguments.
- A Weil restriction such as R_{E/K}(sl3), for E/K finite separable with [E:K] > 1, does not become one of the algebras above over K̄: Z = B still holds, but dim B = [E:K]. (The inseparable case is not treated here.)
