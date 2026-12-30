/-
Commutative 2-cocycles on Lie algebras of classical type in characteristic 3: definitions.
AI-written. Licence: Apache 2.0.
-/
import Mathlib

open Module Set

namespace Coc33

/-! ### Forms -/

section Forms

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- A commutative 2-cocycle: a symmetric bilinear form with
`φ([x,y],z) + φ([z,x],y) + φ([y,z],x) = 0`. -/
def IsCommTwoCocycle (φ : LinearMap.BilinForm K L) : Prop :=
  (∀ x y, φ x y = φ y x) ∧ ∀ x y z, φ ⁅x, y⁆ z + φ ⁅z, x⁆ y + φ ⁅y, z⁆ x = 0

/-- A symmetric invariant form: `φ([x,y],z) = φ(x,[y,z])`. -/
def IsSymmInvariant (φ : LinearMap.BilinForm K L) : Prop :=
  (∀ x y, φ x y = φ y x) ∧ ∀ x y z, φ ⁅x, y⁆ z = φ x ⁅y, z⁆

variable (K L)

/-- The space of commutative 2-cocycles. -/
def commTwoCocycles : Submodule K (LinearMap.BilinForm K L) where
  carrier := {φ | IsCommTwoCocycle φ}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x y => by simp [h1 x y, h3 x y], fun x y z => ?_⟩
    have a := h2 x y z
    have b := h4 x y z
    simp only [LinearMap.add_apply]
    linear_combination a + b
  smul_mem' := by
    rintro c φ ⟨h1, h2⟩
    refine ⟨fun x y => by simp [h1 x y], fun x y z => ?_⟩
    have a := h2 x y z
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linear_combination c * a

/-- The space of symmetric invariant bilinear forms. -/
def symmInvariantForms : Submodule K (LinearMap.BilinForm K L) where
  carrier := {φ | IsSymmInvariant φ}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun x y => by simp [h1 x y, h3 x y], fun x y z => by simp [h2 x y z, h4 x y z]⟩
  smul_mem' := by
    rintro c φ ⟨h1, h2⟩
    exact ⟨fun x y => by simp [h1 x y], fun x y z => by simp [h2 x y z]⟩

variable {K L}

@[simp] lemma mem_commTwoCocycles {φ : LinearMap.BilinForm K L} :
    φ ∈ commTwoCocycles K L ↔ IsCommTwoCocycle φ := Iff.rfl

@[simp] lemma mem_symmInvariantForms {φ : LinearMap.BilinForm K L} :
    φ ∈ symmInvariantForms K L ↔ IsSymmInvariant φ := Iff.rfl

end Forms

/-! ### Chevalley bases -/

/-- A Chevalley basis, over a commutative ring `A`, of a Lie algebra `L` for the based root
system `(P, b)`: elements `h i` for the simple coroots and `e α` for all the roots, together
forming an `A`-basis of `L`, with Chevalley's relations. The map `h` is given on the whole coroot
lattice, so that `h (α^∨)` is the integral combination of the `h i` prescribed by `α^∨`.
`P.pairingIn ℤ α β` is the Cartan integer `⟨α, β^∨⟩`, and `P.chainBotCoeff α β` is the largest `r`
with `β - r α` a root. -/
structure ChevalleyBasis {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base)
    (A L : Type*) [CommRing A] [LieRing L] [LieAlgebra A L] where
  /-- The Cartan part, on the coroot lattice. -/
  h : P.corootSpan ℤ →+ L
  /-- The root vectors. -/
  e : ι → L
  /-- The basis. -/
  basis : Basis (b.support ⊕ ι) A L
  basis_inl (i : b.support) : basis (Sum.inl i) = h (P.corootSpanMem ℤ i)
  basis_inr (α : ι) : basis (Sum.inr α) = e α
  lie_h_h (x y : P.corootSpan ℤ) : ⁅h x, h y⁆ = 0
  lie_h_e (β α : ι) : ⁅h (P.corootSpanMem ℤ β), e α⁆ = P.pairingIn ℤ α β • e α
  lie_e_neg (α β : ι) (hβ : P.root β = -P.root α) : ⁅e α, e β⁆ = h (P.corootSpanMem ℤ α)
  lie_e_e (α β γ : ι) (hγ : P.root γ = P.root α + P.root β) :
    ⁅e α, e β⁆ = ((P.chainBotCoeff α β : ℤ) + 1) • e γ ∨
    ⁅e α, e β⁆ = (-((P.chainBotCoeff α β : ℤ) + 1)) • e γ
  lie_e_e_zero (α β : ι) (h0 : P.root α + P.root β ≠ 0)
    (hr : P.root α + P.root β ∉ range P.root) : ⁅e α, e β⁆ = 0

end Coc33
