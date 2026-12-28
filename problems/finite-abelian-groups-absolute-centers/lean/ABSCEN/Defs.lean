import Mathlib

/-!
# Definitions and final statement (ABSCEN)

Source: Fasola, Tarnauceanu, arXiv:2310.12372v1, Section 1. See SOURCE-MAP.md.
-/

namespace ABSCEN

/-- The absolute center `L(H) = {h ∈ H | α(h) = h for all α ∈ Aut(H)}`. -/
def absoluteCenter (H : Type*) [Group H] : Subgroup H where
  carrier := {h | ∀ α : H ≃* H, α h = h}
  one_mem' α := map_one α
  mul_mem' hx hy α := by rw [map_mul, hx α, hy α]
  inv_mem' hx α := by rw [map_inv, hx α]

/-- `G` is completely `L`-realisable, by a finite group `H`: the source's (i), (ii), (iii). -/
def IsCompletelyLRealisable (G : Type) [Group G] : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H),
    Nonempty (G ≃* absoluteCenter H) ∧
    (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* absoluteCenter H₁)) ∧
    (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (absoluteCenter H₁ ≃* G₁))

/-- The conjecture: all finite abelian groups are completely `L`-realisable. -/
def Statement : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G], IsCompletelyLRealisable G

end ABSCEN
