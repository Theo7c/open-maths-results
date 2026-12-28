import Mathlib

/-! # Shared foundation (internal model)
Automorphisms act on the space `X d` of rays. A vertex is named by a ray `v` through it and its level `n`:
its subtree has the rays `y` with `Pref n v y`. No dependent types in the vertex. -/

namespace BIWB7

/-- Rays. -/
abbrev X (d : ℕ → ℕ) : Type := (i : ℕ) → Fin (d i)

variable {d : ℕ → ℕ}

/-- `x` and `y` agree on the first `n` coordinates, i.e. pass through the same vertex of level `n`. -/
def Pref (n : ℕ) (x y : X d) : Prop := ∀ i < n, x i = y i

namespace Pref
theorem refl (n : ℕ) (x : X d) : Pref n x x := fun _ _ => rfl
theorem symm {n : ℕ} {x y : X d} (h : Pref n x y) : Pref n y x := fun i hi => (h i hi).symm
theorem trans {n : ℕ} {x y z : X d} (h : Pref n x y) (h' : Pref n y z) : Pref n x z :=
  fun i hi => (h i hi).trans (h' i hi)
theorem mono {m n : ℕ} (hmn : m ≤ n) {x y : X d} (h : Pref n x y) : Pref m x y :=
  fun i hi => h i (hi.trans_le hmn)
theorem eq {x y : X d} (h : ∀ n, Pref n x y) : x = y := funext fun i => h (i + 1) i i.lt_succ_self
end Pref

/-- Tree automorphisms as bijections of rays preserving "same vertex of level `n`" for all `n`. -/
def A (d : ℕ → ℕ) : Subgroup (Equiv.Perm (X d)) where
  carrier := {g | ∀ n x y, Pref n (g x) (g y) ↔ Pref n x y}
  one_mem' := fun _ _ _ => Iff.rfl
  mul_mem' := fun {f g} hf hg n x y => by
    simp only [Equiv.Perm.mul_apply]; rw [hf, hg]
  inv_mem' := fun {f} hf n x y => by
    have := hf n (f⁻¹ x) (f⁻¹ y); simpa using this.symm

/-- Write `g x` for the action of `g : A d` on a ray. -/
instance : CoeFun (A d) (fun _ => X d → X d) := ⟨fun g => g.1⟩

@[ext] theorem A.ext {g h : A d} (H : ∀ x, g x = h x) : g = h := Subtype.ext (Equiv.ext H)
@[simp] theorem one_app (x : X d) : (1 : A d) x = x := rfl
@[simp] theorem mul_app (g h : A d) (x : X d) : (g * h) x = g (h x) := rfl
@[simp] theorem inv_app_self (g : A d) (x : X d) : g⁻¹ (g x) = x := g.1.symm_apply_apply x
@[simp] theorem app_inv_self (g : A d) (x : X d) : g (g⁻¹ x) = x := g.1.apply_symm_apply x
theorem inv_app_eq {g : A d} {x y : X d} : g⁻¹ x = y ↔ x = g y :=
  ⟨fun h => by rw [← h, app_inv_self], fun h => by rw [h, inv_app_self]⟩
theorem app_inj (g : A d) {x y : X d} : g x = g y ↔ x = y := g.1.injective.eq_iff
theorem app_pref (g : A d) {n : ℕ} {x y : X d} : Pref n (g x) (g y) ↔ Pref n x y := g.2 n x y

/-- `g` fixes the subtree at (`v`, `n`) pointwise. -/
def Fixes (g : A d) (n : ℕ) (v : X d) : Prop := ∀ x, Pref n v x → g x = x

/-- `g` is trivial outside the subtree at (`v`, `n`). -/
def Supp (g : A d) (n : ℕ) (v : X d) : Prop := ∀ x, ¬ Pref n v x → g x = x

/-- `g` fixes the vertex (`v`, `n`). -/
def Stab (g : A d) (n : ℕ) (v : X d) : Prop := Pref n v (g v)

/-- `a` and `b` act in the same way on the first `m` levels. -/
def AgreeTo (m : ℕ) (a b : A d) : Prop := ∀ x, Pref m (a x) (b x)

/-- The automorphisms supported on the subtree at (`v`, `n`); a copy of `Aut T_v`. -/
def H (n : ℕ) (v : X d) : Subgroup (A d) where
  carrier := {g | Supp g n v}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg x hx => by rw [mul_app, hg x hx, hf x hx]
  inv_mem' := fun {f} hf x hx => by rw [inv_app_eq, hf x hx]

/-- `P` (inside `Aut T_v`) is topologically free: only `1` fixes a subtree below (`v`, `n`). -/
def TF (P : Subgroup (A d)) (n : ℕ) (v : X d) : Prop :=
  ∀ p ∈ P, ∀ m z, n ≤ m → Pref n v z → Fixes p m z → p = 1

/-- Evaluation of a word of `P * ⟨x⟩` at `x = a`. -/
noncomputable def evalAt (P : Subgroup (A d)) (a : A d) :
    Monoid.Coprod P (Multiplicative ℤ) →* A d :=
  Monoid.Coprod.lift P.subtype (zpowersHom (A d) a)

/-- Positive cone of a (bi-)order on the subgroup `U`. -/
structure IsCone {G : Type*} [Group G] (U : Subgroup G) (C : Set G) : Prop where
  sub : C ⊆ U
  mul : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ C
  conj : ∀ u ∈ U, ∀ x ∈ C, u * x * u⁻¹ ∈ C
  one : (1 : G) ∉ C
  tri : ∀ u ∈ U, u ∈ C ∨ u = 1 ∨ u⁻¹ ∈ C

/-- Relative cone: `x J < y J ↔ x⁻¹ y ∈ Q` is a `U`-invariant total order on `U / J`. -/
structure IsRelCone {G : Type*} [Group G] (U J : Subgroup G) (Q : Set G) : Prop where
  sub : Q ⊆ U
  mul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q
  left : ∀ j ∈ J, ∀ x ∈ Q, j * x ∈ Q
  right : ∀ j ∈ J, ∀ x ∈ Q, x * j ∈ Q
  disj : ∀ x ∈ Q, x ∉ J
  tri : ∀ u ∈ U, u ∈ Q ∨ u ∈ J ∨ u⁻¹ ∈ Q

/-- The elements of `U` that fix the subtree at (`v`, `n`): the group `J_n`. -/
def fixer (U : Subgroup (A d)) (n : ℕ) (v : X d) : Subgroup (A d) where
  carrier := {g | g ∈ U ∧ Fixes g n v}
  one_mem' := ⟨U.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {f g} hf hg => ⟨U.mul_mem hf.1 hg.1, fun x hx => by
    rw [mul_app, hg.2 x hx, hf.2 x hx]⟩
  inv_mem' := fun {f} hf => ⟨U.inv_mem hf.1, fun x hx => by rw [inv_app_eq, hf.2 x hx]⟩

/-- One stage of the induction: `U = U_{n-1}` at the vertex (`v`, `n`). -/
structure Stage (v : X d) (n : ℕ) (U : Subgroup (A d)) (C Q : Set (A d)) : Prop where
  countable : Countable U
  trans : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x)
  tf : ∀ u ∈ U, Stab u n v → ∀ m z, n ≤ m → Pref n v z → Fixes u m z → Fixes u n v
  cone : IsCone U C
  rel : IsRelCone U (fixer U n v) Q

end BIWB7
