import DENSQ2.Integers
import DENSQ2.Interval
import DENSQ2.Dedekind
import DENSQ2.SMain

/-! # DENSQ2: what is proved -/

namespace DENSQ2
open IsDedekindDomain NumberField

/-- Theorem 1 for `Z` in every dimension, and Theorem 2. -/
theorem main_Z : (∀ n, 1 ≤ n → Theorem1a Zp ℤ n ∧ Theorem1bZ n) ∧ Theorem2 :=
  ⟨fun n hn => ⟨theorem1aZ n hn, theorem1bZ n hn⟩, theorem2⟩

/-- Theorem 1(a) for every Dedekind domain in the paper's setting. -/
theorem main_a (D : Type*) [CommRing D] [IsDedekindDomain D] (K : Type*) [Field K]
    [Algebra D K] [IsFractionRing D K] [Countable D] [Ring.HasFiniteQuotients D]
    [Infinite (HeightOneSpectrum D)] (n : ℕ) (hn : 1 ≤ n) : Theorem1a (Dp D K) D n :=
  theorem1a_dedekind D K n hn

/-- Theorem 1(b) for rings of `S`-integers of number fields. -/
theorem main_b (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) (hn : 1 ≤ n) : Theorem1bS K S n := theorem1bS K S n hn

end DENSQ2

#print axioms DENSQ2.main_Z
#print axioms DENSQ2.answer_Z
#print axioms DENSQ2.main_a
#print axioms DENSQ2.main_b
