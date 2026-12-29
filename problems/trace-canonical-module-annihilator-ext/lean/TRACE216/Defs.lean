import Mathlib

/-! Question 2.16 of Dao, Kobayashi and Takahashi, arXiv:2005.02263v2. Definitions and target; see SOURCE-MAP.md. -/

open CategoryTheory

universe u

namespace TRACE216

section
variable (R : Type u) [CommRing R]

/-- `Ext^i_R(M, N)`, an `R`-module. -/
abbrev ExtM (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (i : ℕ) : Type u :=
  Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R N) i

/-- The annihilator of `Ext^i_R(M, N)`. -/
noncomputable def annExt (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (i : ℕ) : Ideal R := Module.annihilator R (ExtM R M N i)

/-- The trace ideal: the sum of the images of all linear maps `M → R`. -/
def traceIdeal (M : Type u) [AddCommGroup M] [Module R M] : Ideal R :=
  ⨆ f : M →ₗ[R] R, LinearMap.range f

/-- Cohen-Macaulay local ring: some regular sequence in the maximal ideal has length `dim R`. -/
def IsCM [IsLocalRing R] : Prop :=
  ∃ rs : List R, (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
    RingTheory.Sequence.IsRegular R rs ∧ ((rs.length : ℕ∞) : WithBot ℕ∞) = ringKrullDim R

/-- `W` is a canonical module of the local ring `R` of dimension `d`: finitely generated, and
`Ext^i(k, W)` is `k` for `i = d` and zero for every other `i`, where `k` is the residue field. -/
def IsCanonical [IsLocalRing R] (d : ℕ) (W : Type u) [AddCommGroup W] [Module R W] : Prop :=
  Module.Finite R W ∧
  Nonempty (ExtM R (IsLocalRing.ResidueField R) W d ≃ₗ[R] IsLocalRing.ResidueField R) ∧
  ∀ i, i ≠ d → Subsingleton (ExtM R (IsLocalRing.ResidueField R) W i)

/-- Gorenstein (used for local noetherian rings): finite injective dimension over itself. -/
def IsGor : Prop := ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of R R) n

/-- The codimension of the non-Gorenstein locus: least height of a prime `p` with `R_p` not
Gorenstein (`⊤` if there is none). -/
noncomputable def codimNG : ℕ∞ :=
  ⨅ (p : PrimeSpectrum R) (_ : ¬ IsGor (Localization.AtPrime p.asIdeal)), p.asIdeal.height

/-- `T` is an Auslander transpose of `M`: the cokernel of the dual of `φ`, for some presentation
`P₁ --φ--> P₀ → M → 0` by finitely generated projective modules. -/
def IsTranspose (M T : Type u) [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] : Prop :=
  ∃ (P₁ P₀ : Type u) (_ : AddCommGroup P₁) (_ : AddCommGroup P₀) (_ : Module R P₁) (_ : Module R P₀)
    (φ : P₁ →ₗ[R] P₀) (π : P₀ →ₗ[R] M),
    Module.Finite R P₁ ∧ Module.Projective R P₁ ∧ Module.Finite R P₀ ∧ Module.Projective R P₀ ∧
    Function.Exact φ π ∧ Function.Surjective π ∧
    Nonempty (T ≃ₗ[R] (Module.Dual R P₁ ⧸ LinearMap.range (Module.Dual.transpose (R := R) φ)))
end

/-- Question 2.16 (1), answered yes for all rings: some finitely generated `M` has
`tr ω = ann Ext^{d+1}(M, R)`. -/
def Yes1 : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (d : ℕ)
    (W : Type u) [AddCommGroup W] [Module R W],
    ringKrullDim R = d → IsCM R → IsCanonical R d W →
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ traceIdeal R W = annExt R M R (d + 1)

/-- Question 2.16 (2), answered yes for all rings: `tr ω = ann Ext^{h+1}(Tr ω, R)`,
`h = codim NG(R)`. Asked only when `h` is finite, and only for one transpose. -/
def Yes2 : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (d h : ℕ)
    (W : Type u) [AddCommGroup W] [Module R W],
    ringKrullDim R = d → IsCM R → IsCanonical R d W → codimNG R = h →
    ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module R T),
      IsTranspose R W T ∧ traceIdeal R W = annExt R T R (h + 1)

/-- Both parts of the question have the answer no. -/
def FullStatement : Prop := ¬ Yes1.{0} ∧ ¬ Yes2.{0}

end TRACE216
