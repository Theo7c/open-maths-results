import Mathlib

/-! # SYMB47A: Theorem A of `paper-proof.md` (Question 4.7 of arXiv:2612.31989v1, uniform constant)
`symbolicPower`, `alpha` and `IsGraded` are copied word for word from the reviewed package `SYMB47`. -/
open MvPolynomial

namespace SYMB47A
universe u

/-- The source's symbolic power: `I^(n) = ⋂_{P ∈ Ass(S/I)} (I^n S_P ∩ S)`, embedded primes included. -/
noncomputable def symbolicPower {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ) : Ideal S :=
  ⨅ (P : Ideal S) (hP : P ∈ associatedPrimes S (S ⧸ I)),
    haveI : P.IsPrime := hP.isPrime
    ((I ^ n).map (algebraMap S (Localization.AtPrime P))).comap
      (algebraMap S (Localization.AtPrime P))

/-- `α(I)`: the least degree of a nonzero form in `I`. -/
noncomputable def alpha {σ k : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) : ℕ :=
  sInf {d | ∃ F ∈ I, F ≠ 0 ∧ F.IsHomogeneous d}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Graded ideal for the standard grading. -/
def IsGraded {σ k : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) : Prop :=
  I.IsHomogeneous (homogeneousSubmodule σ k)

/-- Theorem A: `k` perfect, `S = k[x_0, ..., x_N]`, `A = max(1, N - 1)`. For every graded proper nonzero
ideal `I` and every `n ≥ 1`, `α(I^(n-A)) < α(I^(n))`.
Natural subtraction: `N - 1` is `0` for `N = 0`, which `max` absorbs; `n - A` stops at `0`, and
`I^(0) = S` agrees with the paper's `I^(m) = S` for `m ≤ 0`. -/
def TheoremA : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) k)),
    IsGraded I → I ≠ ⊥ → I ≠ ⊤ → ∀ n : ℕ, 1 ≤ n →
      alpha (symbolicPower I (n - max 1 (N - 1))) < alpha (symbolicPower I n)

/-- `α` is a true minimum: every symbolic power contains a nonzero form (so `sInf` is not taken over `∅`). -/
def AlphaAttained : Prop :=
  ∀ (k : Type u) [Field k] (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) k)),
    IsGraded I → I ≠ ⊥ → ∀ n : ℕ,
      ∃ F ∈ symbolicPower I n, F ≠ 0 ∧ F.IsHomogeneous (alpha (symbolicPower I n))

/-- The stated special case: Question 4.6 has the answer yes when `N ≤ 2`. -/
def Question46Small : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) k)),
    N ≤ 2 → IsGraded I → I ≠ ⊥ → I ≠ ⊤ → ∀ n : ℕ, 1 ≤ n →
      alpha (symbolicPower I (n - 1)) < alpha (symbolicPower I n)

/-- The full target of this package. -/
def FullStatement : Prop := TheoremA.{u} ∧ AlphaAttained.{u} ∧ Question46Small.{u}

/-- The special case follows from Theorem A by arithmetic. -/
theorem question46Small_of (h : TheoremA.{u}) : Question46Small.{u} := by
  intro k _ _ N I hN hI h0 h1 n hn
  have := h k N I hI h0 h1 n hn
  rwa [show max 1 (N - 1) = 1 by omega] at this

end SYMB47A
