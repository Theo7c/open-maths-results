import Mathlib

/-! # SYMB47X: Question 4.7 of arXiv:2612.31989v1
`symbolicPower`, `alpha` and `IsGraded` are copied word for word from the reviewed package `SYMB47`. -/
open MvPolynomial

namespace SYMB47X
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

/-- Question 4.7, answer yes, over every perfect field: for each graded proper nonzero ideal `I` there is
a constant `A > 0`, independent of `n`, with `α(I^(n-A)) < α(I^(n))` for all large `n`.
(`n - A` is truncated at `0`; it does not matter for large `n`.) -/
def Question47 : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) k)),
    IsGraded I → I ≠ ⊥ → I ≠ ⊤ →
      ∃ A : ℕ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        alpha (symbolicPower I (n - A)) < alpha (symbolicPower I n)

end SYMB47X
