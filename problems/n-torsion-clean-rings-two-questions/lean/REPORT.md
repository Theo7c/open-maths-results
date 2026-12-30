# Lean report: two questions of Danchev and Matczuk on n-torsion clean rings

Questions 2 and 3 of arXiv:1801.04182v1. Question 2: yes. Question 3: no. Everything claimed in `../README.md` under "What is claimed" is now proved in Lean 4 with Mathlib. AI-written; not peer reviewed; no novelty claim. Code: Apache 2.0.

## Definitions (`TorClean/Defs.lean`)

`IsTorsionClean R n`: `n` is the least `m >= 1` such that every `r` is `e + v` with `e * e = e` and `v ^ m = 1`. `IsStronglyTorsionClean R n`: the same with `Commute e v`. `v ^ m = 1` with `m >= 1` makes `v` a unit. `Monoid.exponent G = 0` means that no finite exponent exists.

## Theorems (namespace `TorClean`)

```lean
-- Question 2 (Theorem A)
theorem question_two (R : Type*) [Ring R] (n : ℕ) (h : IsStronglyTorsionClean R n) :
    Monoid.exponent Rˣ = n

-- Theorem 2
theorem units_pow_eq_one_of_identity {R : Type*} [Ring R] (n : ℕ) (hn : 0 < n)
    (h : ∀ a : R, (a ^ n - 1) * ((a - 1) ^ n - 1) = 0) (w : Rˣ) : w ^ n = 1

-- Corollary 3
theorem isStronglyTorsionClean_iff {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) :
    IsStronglyTorsionClean R n ↔ IsStronglyClean R ∧ Monoid.exponent Rˣ = n

-- Proposition 5 (F a finite field; Splits N T means T = E + U, E * E = E, U ^ N = 1)
theorem splits_end {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : Module.End F V) : Splits (bigN F) T
theorem splits_matrix {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m F) :
    Splits (bigN F) A

-- Question 3 (Theorem B); ProdRing F = the product of M_k(F) over all k >= 1
theorem prodRing_torsionClean :
    ∃ n, IsTorsionClean (ProdRing F) n ∧ n ≤ bigN F ∧ (∃ u : (ProdRing F)ˣ, orderOf u = 0) ∧
      Monoid.exponent (ProdRing F)ˣ = 0
theorem question_three :
    ¬ ∀ (R : Type) [Ring R] (n : ℕ), IsTorsionClean R n → Monoid.exponent Rˣ ≠ 0

-- Corollary 6; tailRing F = the sequences that are eventually one constant scalar
theorem tailRing_torsionClean :
    ∃ n, IsTorsionClean (tailRing F) n ∧ n ≤ bigN F ∧ (∀ u : (tailRing F)ˣ, IsOfFinOrder u) ∧
      Monoid.exponent (tailRing F)ˣ = 0
theorem not_strongly_prod_tail (m : ℕ) :
    ¬ IsStronglyTorsionClean (ProdRing F) m ∧ ¬ IsStronglyTorsionClean (tailRing F) m
```

`bigN F = (q - 1) p^t`, where `q = |F|`, `p` is the characteristic, `t = 2` if `p <= 3` and `1` otherwise.

Non-vacuity: `zmod_two_strongly` (F_2 is strongly 1-torsion clean) and `zmod_three_strongly` (F_3 is strongly 2-torsion clean, an even case). Theorem B and Corollary 6 construct their rings.

## Differences from the written proof

- Theorem 2: the finite commutative ring is handled one maximal ideal at a time by localisation, not by splitting it into a product of local rings. The subring is generated over the integers rather than over Z/c.
- Proposition 5: the rational canonical form is replaced by Mathlib's structure theorem for torsion modules over F[X]. Lemma 4 is not needed: in the basis used here the first k − 1 columns of E + U are lower bidiagonal and only the last column carries a remainder, so the basis vectors are the products (X - d_1)...(X - d_j) and only the trace has to be matched.

No error or gap was found in the written proof.

## Not proved in Lean

- The exact value n = 4 over F_2 (its lower bound is a cited computation).
- The "second route" by citation, and everything said about earlier work.

## Check it

    MATHLIB_PACKAGES=<built Lake packages with mathlib d13f23b7> ./build.sh

Lean 4.34.1. It builds the library, prints the axioms of the main theorems (`propext`, `Classical.choice`, `Quot.sound` only) and replays every module with `leanchecker`. The log of the run is `replay-log.txt`. The warnings in it are style and deprecation notices.
