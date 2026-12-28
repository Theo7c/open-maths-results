import Mathlib

/-!
# BERG21: definitions and statements

G. M. Bergman, "Continuity of homomorphisms on pro-nilpotent algebras", Question 21:
is the image of a continuous bilinear map of linearly compact spaces closed?
The field `k` always carries the discrete topology.
-/

open Cardinal MvPolynomial Topology

universe u v

namespace BERG21

/-- Linearly compact `k`-space, in the intrinsic sense of Section 0 of the paper: Hausdorff,
linearly topologized (open subspaces form a base at `0`), and every family of cosets `x + W` of
closed subspaces `W` with the finite intersection property has a common point.
A family is a set of pairs `(W, x)`. (`LinCpt.lean` proves these are exactly the spaces `k^I`.) -/
structure IsLinearlyCompact (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]
    [TopologicalSpace V] : Prop where
  addGroup : IsTopologicalAddGroup V
  t2 : T2Space V
  linear : ∀ U ∈ 𝓝 (0 : V), ∃ W : Submodule k V, IsOpen (W : Set V) ∧ (W : Set V) ⊆ U
  fip : ∀ S : Set (Submodule k V × V), (∀ e ∈ S, IsClosed (e.1 : Set V)) →
    (∀ T : Finset (Submodule k V × V), ↑T ⊆ S → ∃ y, ∀ e ∈ T, y - e.2 ∈ e.1) →
    ∃ y, ∀ e ∈ S, y - e.2 ∈ e.1

/-- The weight: the dimension of the continuous dual. (`|J|` for `k^J`, see `weight_pi`.) -/
noncomputable def weight (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k]
    (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] : Cardinal :=
  Module.rank k (V →L[k] k)

/-- The image `{f(a,b)}` of a bilinear map. -/
def image {k : Type u} [Field k] {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (f : A →ₗ[k] B →ₗ[k] C) : Set C :=
  Set.range fun p : A × B => f p.1 p.2

/-- Joint continuity. -/
def JointlyCont {k : Type u} [Field k] {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] (f : A →ₗ[k] B →ₗ[k] C) : Prop :=
  Continuous fun p : A × B => f p.1 p.2

/-- Separate continuity. -/
def SeparatelyCont {k : Type u} [Field k] {A B C : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] (f : A →ₗ[k] B →ₗ[k] C) : Prop :=
  (∀ a, Continuous fun b => f a b) ∧ ∀ b, Continuous fun a => f a b

/-- Every jointly continuous bilinear `A × B → C`, with `A, B, C` linearly compact and `C` of
weight at most `κ`, has closed image. -/
def ClosedImages (κ : Cardinal.{u}) (k : Type u) [Field k] [TopologicalSpace k]
    [DiscreteTopology k] : Prop :=
  ∀ (A B C : Type u) [AddCommGroup A] [Module k A] [TopologicalSpace A]
    [AddCommGroup B] [Module k B] [TopologicalSpace B]
    [AddCommGroup C] [Module k C] [TopologicalSpace C],
    IsLinearlyCompact k A → IsLinearlyCompact k B → IsLinearlyCompact k C → weight k C ≤ κ →
    ∀ f : A →ₗ[k] B →ₗ[k] C, JointlyCont f → IsClosed (image f)

/-- The same for separately continuous maps. -/
def ClosedImagesSep (κ : Cardinal.{u}) (k : Type u) [Field k] [TopologicalSpace k]
    [DiscreteTopology k] : Prop :=
  ∀ (A B C : Type u) [AddCommGroup A] [Module k A] [TopologicalSpace A]
    [AddCommGroup B] [Module k B] [TopologicalSpace B]
    [AddCommGroup C] [Module k C] [TopologicalSpace C],
    IsLinearlyCompact k A → IsLinearlyCompact k B → IsLinearlyCompact k C → weight k C ≤ κ →
    ∀ f : A →ₗ[k] B →ₗ[k] C, SeparatelyCont f → IsClosed (image f)

/-- Question 21 for the field `k` (no restriction on the weight). -/
def Question21 (k : Type u) [Field k] : Prop :=
  ∀ (A B C : Type u) [AddCommGroup A] [Module k A] [TopologicalSpace A]
    [AddCommGroup B] [Module k B] [TopologicalSpace B]
    [AddCommGroup C] [Module k C] [TopologicalSpace C],
    IsLinearlyCompact k A → IsLinearlyCompact k B → IsLinearlyCompact k C →
    ∀ f : A →ₗ[k] B →ₗ[k] C, JointlyCont f → IsClosed (image f)

/-- Question 21 for separately continuous maps. -/
def Question21Sep (k : Type u) [Field k] : Prop :=
  ∀ (A B C : Type u) [AddCommGroup A] [Module k A] [TopologicalSpace A]
    [AddCommGroup B] [Module k B] [TopologicalSpace B]
    [AddCommGroup C] [Module k C] [TopologicalSpace C],
    IsLinearlyCompact k A → IsLinearlyCompact k B → IsLinearlyCompact k C →
    ∀ f : A →ₗ[k] B →ₗ[k] C, SeparatelyCont f → IsClosed (image f)

/-- `(C_κ)`: every set of at most `κ` polynomials, each finite subset of which has a common zero
in `k`, has a common zero in `k`. -/
def HasC (κ : Cardinal.{u}) (k : Type u) [Field k] : Prop :=
  ∀ (X : Type u) (S : Set (MvPolynomial X k)), #S ≤ κ →
    (∀ T : Finset (MvPolynomial X k), ↑T ⊆ S → ∃ x : X → k, ∀ p ∈ T, eval x p = 0) →
    ∃ x : X → k, ∀ p ∈ S, eval x p = 0

/-- The explicit map of Section 1. `k^2` is `Fin 2 → k` with `x = a 0`, `z = a 1`, and
`k × k^k` is `Option k → k` with first coordinate at `none`. -/
def explicitMap (k : Type u) [Field k] :
    (Fin 2 → k) →ₗ[k] (Option k → k) →ₗ[k] (Option k → k) :=
  LinearMap.mk₂ k
    (fun a b o => match o with
      | none => a 1 * b none
      | some t => (a 0 - t * a 1) * b (some t))
    (by intro a a' b; ext (_ | t) <;> simp <;> ring)
    (by intro c a b; ext (_ | t) <;> simp <;> ring)
    (by intro a b b'; ext (_ | t) <;> simp <;> ring)
    (by intro c a b; ext (_ | t) <;> simp <;> ring)

/-! ## Statements -/

/-- Theorem A, for joint and for separate continuity. -/
def TheoremA : Prop :=
  ∀ (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k] (κ : Cardinal.{u}), ℵ₀ ≤ κ →
    (ClosedImages κ k ↔ HasC κ k) ∧ (ClosedImagesSep κ k ↔ HasC κ k)

/-- Theorem B.1 -/
def TheoremB1 : Prop := ∀ (k : Type u) [Field k] [Finite k] (κ : Cardinal.{u}), HasC κ k

/-- Theorem B.2 -/
def TheoremB2 : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (κ : Cardinal.{u}), #k ≤ κ → ¬ HasC κ k

/-- Theorem B.3 (an algebraically closed field is infinite) -/
def TheoremB3 : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (κ : Cardinal.{u}), ℵ₀ ≤ κ → (HasC κ k ↔ κ < #k)

/-- Theorem B.4, the reals -/
def TheoremB4Real : Prop := ¬ HasC ℵ₀ ℝ

/-- Theorem B.4, fraction fields of henselian discrete valuation rings -/
def TheoremB4Henselian : Prop :=
  ∀ (O k : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Field k] [Algebra O k] [IsFractionRing O k], ¬ HasC ℵ₀ k

/-- The Corollary: yes for finite fields, no for infinite fields. -/
def Corollary21 : Prop :=
  ∀ (k : Type u) [Field k], (Question21 k ↔ Finite k) ∧ (Question21Sep k ↔ Finite k)

/-- Section 1: the explicit map is a continuous bilinear map of linearly compact spaces, and for
infinite `k` the all-ones vector is in the closure of the image but not in the image. -/
def ExplicitCounterexample : Prop :=
  ∀ (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k] [Infinite k],
    IsLinearlyCompact k (Fin 2 → k) ∧ IsLinearlyCompact k (Option k → k) ∧
    JointlyCont (explicitMap k) ∧
    (fun _ => 1) ∈ closure (image (explicitMap k)) ∧ (fun _ => 1) ∉ image (explicitMap k)

end BERG21
