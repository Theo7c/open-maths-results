# Symmetric commutative bishuffle algebras are Noetherian (Khoroshkin's Conjecture 3.10)

*Work in progress, 28 December 2026. AI-written. Reviewed by AI only: Claude (same family), then GPT Sol. Not peer reviewed or Lean-verified; novelty not established. Research coordinated by Theo7c. See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0.*

No proof or disproof of the conjecture by others was seen in a limited search on 28 December 2026 (see [prior art](PRIOR-ART.md)).

## The published conjecture

A. Khoroshkin, *Commutative bishuffle algebras and Pattern Avoidance*, arXiv 2611.29782v1, Conjecture 3.10:

> For all $k,l\ge0$ the algebra $\mathscr A_{k,l}=\mathscr S/\mathscr J_{k,l}$ is Noetherian. Equivalently, by Lemma 3.9, every $\mathbb S$-symmetric commutative bishuffle algebra other than $\mathscr S$ itself is Noetherian.

The same, exactly as written in the arXiv source:

```latex
\begin{conjecture}\label{conj:noeth-hooks}
For all $k,l\ge0$ the algebra $\cA_{k,l}=\cS/\cJ_{k,l}$ is Noetherian. Equivalently, by Lemma~\ref{lem:sym-in-hook}, every $\bS$-symmetric commutative bishuffle algebra other than $\cS$ itself is Noetherian.
\end{conjecture}
```

Here 𝒮(n) is the group algebra of the symmetric group S_n, with products given by placing two permutations side by side in all shuffled positions and values. 𝒥_{k,l} is the ideal of all blocks whose partition contains the rectangle with k+1 rows and l+1 columns. "Noetherian" means that every ideal is finitely generated, including ideals that are not stable under permuting positions or values. The source works over a field of characteristic zero throughout. It proves the cases k=0 and l=0 (Theorem 3.4) and names A_{1,1} as the first open case.

## What is claimed (candidate full resolution)

In characteristic 0 the conjecture is true for all k, l >= 0 ([proof.md](proof.md), Theorem 1). Theorem 2 there is more general: it allows several ordered groups of positions and values, and finitely generated modules with bounded partitions.

The idea: an ideal containing a nonzero element of arity m also contains everything whose outputs and inputs project, in m ordered, disjoint groups, with every slot of one group preceding every slot of the next, to one special partition. What is left splits at finitely many cuts into pieces with stricter bounds on the partitions, so an induction finishes.

## Lean target (not compiled)

No Lean proof exists. The statement below was written by hand and has **not been compiled or type-checked**.

```lean
import Mathlib

open scoped Classical
open Equiv

variable (k : Type*) [Field k] [CharZero k]

/-- The arity n part of S: the group algebra of S_n, as a vector space. -/
abbrev Sn (n : ℕ) := Perm (Fin n) →₀ k

/-- One subspace in each arity. -/
abbrev Family := ∀ n : ℕ, Submodule k (Sn k n)

/-- The direct sum of two permutations. -/
def dsum {m n : ℕ} (u : Perm (Fin m)) (v : Perm (Fin n)) : Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr u v)

/-- An (m,n)-shuffle: increasing on the first m and on the last n points. -/
def IsShuffle (m n : ℕ) (s : Perm (Fin (m + n))) : Prop :=
  StrictMono (fun i : Fin m => s (Fin.castAdd n i)) ∧
  StrictMono (fun j : Fin n => s (Fin.natAdd m j))

/-- Closed under all bishuffle products u ⋆ v = s (u ⊕ v) t⁻¹ (S is commutative,
so one side is enough). -/
def IsIdeal (I : Family k) : Prop :=
  ∀ (m n : ℕ) (s t : Perm (Fin (m + n))), IsShuffle m n s → IsShuffle m n t →
    ∀ v : Perm (Fin n), ∀ x ∈ I m,
      Finsupp.mapDomain (fun u => s * dsum u v * t⁻¹) x ∈ I (m + n)

/-- Each arity is stable under permuting values and positions. -/
def IsSymmetric (I : Family k) : Prop :=
  ∀ (n : ℕ) (a b : Perm (Fin n)), ∀ x ∈ I n,
    Finsupp.mapDomain (fun u => a * u * b) x ∈ I n

/-- Young symmetriser of the rectangle with p+1 rows and q+1 columns. -/
noncomputable def young (p q : ℕ) : Sn k ((p + 1) * (q + 1)) :=
  let cell : Fin ((p + 1) * (q + 1)) ≃ Fin (p + 1) × Fin (q + 1) := finProdFinEquiv.symm
  ∑ r ∈ Finset.univ.filter
      (fun r : Perm (Fin ((p + 1) * (q + 1))) => ∀ i, (cell (r i)).1 = (cell i).1),
    ∑ c ∈ Finset.univ.filter
        (fun c : Perm (Fin ((p + 1) * (q + 1))) => ∀ i, (cell (c i)).2 = (cell i).2),
      Finsupp.single (r * c) (((Perm.sign c : ℤˣ) : ℤ) : k)

/-- J_{p,q}: the smallest symmetric ideal containing that symmetriser. -/
noncomputable def J (p q : ℕ) : Family k :=
  sInf {I | IsIdeal k I ∧ IsSymmetric k I ∧ young k p q ∈ I ((p + 1) * (q + 1))}

/-- Conjecture 3.10: every ideal of S / J_{p,q} is finitely generated.
Ideals of the quotient are written as ideals I of S containing J. -/
theorem bishuffle_noetherian (p q : ℕ) (I : Family k)
    (hI : IsIdeal k I) (hJ : J k p q ≤ I) :
    ∃ G : Finset (Σ n : ℕ, Sn k n), (∀ g ∈ G, g.2 ∈ I g.1) ∧
      ∀ I' : Family k, IsIdeal k I' → J k p q ≤ I' →
        (∀ g ∈ G, g.2 ∈ I' g.1) → I ≤ I' := by
  sorry
```

How it matches the source (checked by hand against the definitions of arXiv 2611.29782v1):

- A product in 𝒮 is u ⋆ v = σ(u ⊕ v)τ⁻¹ for shuffles σ of the values and τ of the positions (the source, Proposition 1.5).
- 𝒥_{k,l} is the symmetric ideal generated by the block of the rectangle ((l+1)^{k+1}). In characteristic 0 the Young symmetriser of a shape generates its block as a two-sided ideal (a standard fact, not proved here). Here p, q stand for the source's k, l, and k is the field.
- "Finitely generated" is stated for ideals of 𝒮 containing 𝒥: I is the smallest ideal containing 𝒥 and the finite set G.

Why it is not vacuous (by hand):

- The hypotheses can be met: I = everything, or I = 𝒥, is an ideal containing 𝒥.
- 𝒥 is not everything. The family that is zero below arity N = (p+1)(q+1) and everything from N on is a symmetric ideal containing the symmetriser, so 𝒥 is zero below arity N.
- Small cases: p = q = 0 gives the symmetriser 1 in arity 1, so the quotient is the field. p = 1, q = 0 gives 1 − (12), the source's 𝒮/(e₂).

## What is not claimed

- Anything in positive characteristic.
- A bound on the number or size of generators.
- That 𝒮 itself is Noetherian. It is not (the source, Proposition 3.2).
- That the result is new.

## Files

- [proof.md](proof.md): statement and proof
- [checks/](checks/README.md): a note only; no script here tests this proof
- [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md)

## Background and credit

- The conjecture, the algebras and the proof of the case kl = 0 (Theorem 3.4) are Khoroshkin's. The source also shows that every symmetric ideal of 𝒮 is finitely generated (Proposition 3.8).
- The description of A_{k,l} as gl(k|l)-invariants is Theorem 2.8 of the source, from the theorem of Sergeev and of Berele and Regev.
- T. Correia's public note (Zenodo [10.5281/zenodo.24988850](https://doi.org/10.5281/zenodo.24988850), 8 December 2026) has an earlier partial result on A_{1,1} only: quotients by ideals with an element of nonzero trivial or sign augmentation. It says that A_{1,1} remains open.
- R. Nagpal, S. Sam and A. Snowden, arXiv 1501.06925v2, Proposition 2.4 and Corollary 4.2: finiteness for *symmetric* submodules was already known, and step (E3) of the proof is essentially their argument. The claim here is about all ideals, symmetric or not.
- The main tools are theorems of Sergeev and of Berele and Regev on tensor powers of a super vector space.

## Sources not read

The final reviewer (GPT Sol) reports opening the relevant portions of the original Berele-Regev and Sergeev papers. The notes below on those two papers describe the author's own attempts.

- A. Berele and A. Regev, *Hook Young diagrams with applications to combinatorics and to representations of Lie superalgebras*, Adv. Math. 64 (1987), [10.1016/0001-8708(87)90007-7](https://doi.org/10.1016/0001-8708(87)90007-7). Indexes list it as free to read at the publisher, but our automated request was rejected, and one web search showed no author copy. It was not read.
- A. N. Sergeev, Mat. Sb. 123 (1984), the other original source of the duality. Not tried.
- The results used from these two are cited through later accounts: Cheng and Wang, arXiv:1001.0074, and Molev, arXiv:q-alg/9606008 (see [provenance](PROVENANCE.md)).
- MathSciNet, zbMATH, Google Scholar and the source author's website were not searched. [Prior art](PRIOR-ART.md) lists the other gaps.
