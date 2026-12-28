import Mathlib

/-! Definitions and the statement for Theorem A (see `SOURCE-MAP.md`). -/

universe u

namespace KRULLGP

/-- `r / s` with `s ∉ p`: membership in the localization `R_p`, seen inside `Frac R`. -/
def InLocalizationAt (R : Type u) [CommRing R] [IsDomain R] (p : Ideal R) (z : FractionRing R) : Prop :=
  ∃ r s : R, s ∉ p ∧ z * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) r

/-- Krull domain: `R_p` is a discrete valuation ring for every prime `p` of height one, `R` is the
intersection of these `R_p`, and every nonzero element lies in only finitely many of these `p`. -/
class IsKrullDomain (R : Type u) [CommRing R] [IsDomain R] : Prop where
  dvr : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → IsDiscreteValuationRing (Localization.AtPrime p)
  inter : ∀ z : FractionRing R,
    (∀ (p : Ideal R) [p.IsPrime], p.height = 1 → InLocalizationAt R p z) →
      z ∈ Set.range (algebraMap R (FractionRing R))
  finite : ∀ r : R, r ≠ 0 → {p : Ideal R | p.IsPrime ∧ p.height = 1 ∧ r ∈ p}.Finite

/-- Prime divisors: prime ideals of height one. -/
abbrev PrimeDivisor (R : Type u) [CommRing R] : Type u :=
  {p : PrimeSpectrum R // p.asIdeal.height = 1}

section Cl
variable (R : Type u) [CommRing R] [IsDomain R] [IsKrullDomain R]

instance (p : PrimeDivisor R) : IsDiscreteValuationRing (Localization.AtPrime p.1.asIdeal) :=
  IsKrullDomain.dvr p.1.asIdeal p.2

/-- The order of `r` at `p`: its (normalized) valuation in the discrete valuation ring `R_p`.
Only used for `r ≠ 0`. -/
noncomputable def ordAt (p : PrimeDivisor R) (r : R) : ℤ :=
  ((IsDiscreteValuationRing.addVal (Localization.AtPrime p.1.asIdeal)
    (algebraMap R (Localization.AtPrime p.1.asIdeal) r)).toNat : ℤ)

variable {R} in
theorem ordAt_mul (p : PrimeDivisor R) {r s : R} (hr : r ≠ 0) (hs : s ≠ 0) :
    ordAt R p (r * s) = ordAt R p r + ordAt R p s := by
  have inj := IsLocalization.injective (Localization.AtPrime p.1.asIdeal)
    p.1.asIdeal.primeCompl_le_nonZeroDivisors
  have h : ∀ x : R, x ≠ 0 → IsDiscreteValuationRing.addVal (Localization.AtPrime p.1.asIdeal)
      (algebraMap R (Localization.AtPrime p.1.asIdeal) x) ≠ ⊤ := by
    intro x hx h
    rw [IsDiscreteValuationRing.addVal_eq_top_iff] at h
    exact hx (inj (by simpa using h))
  unfold ordAt
  rw [map_mul, AddValuation.map_mul, ENat.toNat_add (h r hr) (h s hs)]
  push_cast; rfl

/-- Divisors of nonzero elements `r / s` of the fraction field. -/
def principalDivisors : AddSubgroup (PrimeDivisor R →₀ ℤ) where
  carrier := {D | ∃ r s : R, r ≠ 0 ∧ s ≠ 0 ∧ ∀ p, D p = ordAt R p r - ordAt R p s}
  zero_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  add_mem' := by
    rintro D E ⟨r, s, hr, hs, h⟩ ⟨r', s', hr', hs', h'⟩
    refine ⟨r * r', s * s', mul_ne_zero hr hr', mul_ne_zero hs hs', fun p => ?_⟩
    rw [ordAt_mul p hr hr', ordAt_mul p hs hs', Finsupp.add_apply, h, h']; ring
  neg_mem' := by
    rintro D ⟨r, s, hr, hs, h⟩
    exact ⟨s, r, hs, hr, fun p => by rw [Finsupp.neg_apply, h]; ring⟩

/-- The divisor class group `Cl(R) = Div(R) / Prin(R)`. -/
abbrev DivisorClassGroup : Type u := (PrimeDivisor R →₀ ℤ) ⧸ principalDivisors R

end Cl

/-- Epstein-Shapiro: every overring `S` of `R` (ring between `R` and `Frac R`) for which `R ⊆ S`
satisfies going-down is a localization of `R` at a multiplicative set. -/
def GloballyPerinormal (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ S : Subalgebra R (FractionRing R), Algebra.HasGoingDown R S →
    ∃ W : Submonoid R, IsLocalization W S

/-- Theorem A: over every field there is a globally perinormal Krull domain with class group `ℤ`. -/
def Statement : Prop :=
  ∀ (k : Type u) [Field k], ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
    (_ : IsKrullDomain R), GloballyPerinormal R ∧ Nonempty (DivisorClassGroup R ≃+ ℤ)

/-- The converse of Epstein-Shapiro's theorem `thm:class` (1): if a Krull domain is globally
perinormal then its class group is torsion. Theorem A refutes it. -/
def ConverseOfClassTheorem : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsKrullDomain R], GloballyPerinormal R →
    IsAddTorsion (DivisorClassGroup R)

end KRULLGP
