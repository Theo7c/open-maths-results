import DENSQ2.Integers
import DENSQ2.Interval
import DENSQ2.Dedekind
import DENSQ2.SMain
import DENSQ2.FLine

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

open scoped RatFunc in
/-- Theorem 1(b) for rings of `S`-integers of global function fields: `F` is a finite extension of
`k(X)`, `k` a finite field, `S` any finite nonempty set of places. The ring is a countable Dedekind
domain with fraction field `F`, finite quotients and infinitely many primes; this is part of the
conclusion, not a hypothesis. -/
theorem main_b_ff (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F] [Algebra k⟮X⟯ F]
    [IsScalarTower k k⟮X⟯ F] [FunctionField k F] (S : Finset (Place F)) (hS : S.Nonempty)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ (_ : IsDedekindDomain (OF S)) (_ : IsFractionRing (OF S) F)
      (_ : Ring.HasFiniteQuotients (OF S)),
      Countable (OF S) ∧ Infinite (HeightOneSpectrum (OF S)) ∧ Theorem1bF S n := by
  have := isFF_of_functionField k F
  obtain ⟨h1, h2, h3⟩ := OF_facts k S hS
  have : Countable F := F_countable k
  exact ⟨h3, h1, h2, Subtype.val_injective.countable, OF_infinite k S hS,
    theorem1bF_aux k hS hn⟩

open scoped RatFunc in
/-- The places are all of them: every valuation ring of `F` other than `F` is one. -/
theorem places_complete (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [Algebra k⟮X⟯ F] [IsScalarTower k k⟮X⟯ F] [FunctionField k F] (v : ValuationSubring F) :
    v ≠ ⊤ ↔ ∃ p : Place F, p.ring = v := by
  have := isFF_of_functionField k F
  exact ⟨fun h => ⟨place_of_ne_top k h, rfl⟩, by rintro ⟨p, rfl⟩; exact p.ne_top⟩

open scoped RatFunc ENNReal in
/-- Non-vacuity: over the polynomial ring `k[X]` (the `{∞}`-integers of `k(X)`) there is a closed,
openly Eulerian set of density 0 with respect to the unit ball, whose closure has measure at least
`1 - ε`. The unit ball satisfies (B1), and the limit is along a proper filter. -/
theorem answer_line (k : Type*) [Field k] [Finite k] (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (_ : IsDedekindDomain (OF (Sinf k))) (_ : IsFractionRing (OF (Sinf k)) k⟮X⟯)
      (_ : Ring.HasFiniteQuotients (OF (Sinf k))), ∃ X : Set (Fin 1 → OF (Sinf k)),
      IsClosedIn (Dp (OF (Sinf k)) k⟮X⟯) X ∧ OpenlyEulerian (Dp (OF (Sinf k)) k⟮X⟯) X ∧
      ENNReal.ofReal (1 - ε) ≤ haar (Dp (OF (Sinf k)) k⟮X⟯) (hat (Dp (OF (Sinf k)) k⟮X⟯) X) ∧
      B1F (ball k) ∧ (rInfF (Sinf k)).NeBot ∧ HasDensityF X (ball k) 0 := by
  have hS : (Sinf k).Nonempty := Finset.singleton_nonempty _
  obtain ⟨h1', h2, h3⟩ := OF_facts k (Sinf k) hS
  obtain ⟨X, a, b, c, d⟩ := theorem1bF_aux k hS le_rfl ε h0 h1
  exact ⟨h3, h1', h2, X, a, b, c, b1_ball k, rInfF_neBot k,
    (d _ Metric.isBounded_closedBall).2 (b1_ball k)⟩

end DENSQ2

#print axioms DENSQ2.main_Z
#print axioms DENSQ2.answer_Z
#print axioms DENSQ2.main_a
#print axioms DENSQ2.main_b
#print axioms DENSQ2.main_b_ff
#print axioms DENSQ2.places_complete
#print axioms DENSQ2.answer_line
