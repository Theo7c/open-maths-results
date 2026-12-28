import Mathlib

/-!
# H_2-algebras: definitions and final statements

`F` is a field with `[NeZero (2 : F)]`, i.e. characteristic different from 2.
Every algebra is an `F`-algebra. A Jordan algebra is a Mathlib `NonAssocCommRing`
with a compatible `F`-module structure satisfying `IsCommJordan`
(`(a b)(a a) = a (b (a a))`).
-/

namespace H2ALG

open Matrix

universe u v w

/-- An `F`-linear involution of an associative algebra. -/
structure Involution (F : Type u) (A : Type v) [Field F] [Ring A] [Algebra F A] where
  toFun : A →ₗ[F] A
  map_mul : ∀ a b, toFun (a * b) = toFun b * toFun a
  invol : ∀ a, toFun (toFun a) = a

/-- The identity involution of `F`. -/
def Involution.id (F : Type u) [Field F] : Involution F F where
  toFun := LinearMap.id
  map_mul a b := by simp [mul_comm]
  invol _ := rfl

section Herm
variable {F : Type u} {A : Type v} [Field F] [Ring A] [Algebra F A]

/-- The space of `2 × 2` matrices `X` with `X_ij = (X_ji)^*`. -/
def hermSub (σ : Involution F A) : Submodule F (Matrix (Fin 2) (Fin 2) A) where
  carrier := {X | ∀ i j, σ.toFun (X j i) = X i j}
  add_mem' hX hY i j := by simp [hX i j, hY i j]
  zero_mem' i j := by simp
  smul_mem' c X hX i j := by simp [hX i j]

/-- `H_2(A,*)`: hermitian `2 × 2` matrices with product `(XY+YX)/2`.
`Herm (Involution.id F)` is `H_2(F)`, the symmetric matrices. -/
def Herm (σ : Involution F A) : Type v := hermSub σ

namespace Herm
variable (σ : Involution F A)

instance : AddCommGroup (Herm σ) := inferInstanceAs (AddCommGroup (hermSub σ))
instance : Module F (Herm σ) := inferInstanceAs (Module F (hermSub σ))

variable {σ}

/-- The underlying matrix. -/
def val : Herm σ →ₗ[F] Matrix (Fin 2) (Fin 2) A := (hermSub σ).subtype

theorem val_injective : Function.Injective (val (σ := σ)) := Subtype.val_injective

theorem herm (X : Herm σ) (i j : Fin 2) : σ.toFun (X.val j i) = X.val i j := X.2 i j

theorem map_one' (σ : Involution F A) : σ.toFun 1 = 1 := by
  have h := σ.map_mul (σ.toFun 1) 1
  rw [mul_one, σ.invol, mul_one] at h
  exact h.symm

instance : One (Herm σ) := ⟨⟨1, fun i j => by
  fin_cases i <;> fin_cases j <;> simp [map_one' σ]⟩⟩

instance : Mul (Herm σ) := ⟨fun X Y =>
  ⟨(2 : F)⁻¹ • (X.val * Y.val + Y.val * X.val), fun i j => by
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      map_smul, map_add, σ.map_mul, X.herm, Y.herm]
    congr 1; abel⟩⟩

theorem val_one : (1 : Herm σ).val = 1 := rfl
theorem val_mul (X Y : Herm σ) :
    (X * Y).val = (2 : F)⁻¹ • (X.val * Y.val + Y.val * X.val) := rfl

variable [NeZero (2 : F)]

theorem half_add (M : Matrix (Fin 2) (Fin 2) A) : (2 : F)⁻¹ • (M + M) = M := by
  rw [← two_smul F M, smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

instance : NonAssocCommRing (Herm σ) where
  __ := (inferInstance : AddCommGroup (Herm σ))
  mul := (· * ·)
  one := 1
  zero_mul X := val_injective (by simp [val_mul])
  mul_zero X := val_injective (by simp [val_mul])
  one_mul X := val_injective (by
    rw [val_mul, val_one, Matrix.one_mul, Matrix.mul_one, half_add])
  mul_one X := val_injective (by
    rw [val_mul, val_one, Matrix.one_mul, Matrix.mul_one, half_add])
  left_distrib X Y Z := val_injective (by
    simp only [val_mul, map_add, ← smul_add]; congr 1; noncomm_ring)
  right_distrib X Y Z := val_injective (by
    simp only [val_mul, map_add, ← smul_add]; congr 1; noncomm_ring)
  mul_comm X Y := val_injective (by simp only [val_mul, add_comm])

instance : IsScalarTower F (Herm σ) (Herm σ) := ⟨fun c X Y => val_injective (by
  simp only [smul_eq_mul, val_mul, map_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
    smul_comm c])⟩
instance : SMulCommClass F (Herm σ) (Herm σ) := ⟨fun c X Y => val_injective (by
  simp only [smul_eq_mul, val_mul, map_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
    smul_comm c])⟩

instance : IsCommJordan (Herm σ) := ⟨fun X Y => val_injective (by
  simp only [val_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  congr 2
  simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_assoc]
  abel)⟩

end Herm
end Herm

section Bil
/-- The algebra `A ⊕ V` of a symmetric `A`-bilinear form `f : V × V → A`, with product
`(a + v)(b + w) = (ab + f(v,w)) + (aw + bv)`. -/
def BilAlg {A : Type v} {V : Type w} [CommRing A] [AddCommGroup V] [Module A V]
    (_f : LinearMap.BilinForm A V) : Type (max v w) := A × V

namespace BilAlg
variable {A : Type v} {V : Type w} [CommRing A] [AddCommGroup V] [Module A V]
  (f : LinearMap.BilinForm A V)

instance : AddCommGroup (BilAlg f) := inferInstanceAs (AddCommGroup (A × V))
instance : One (BilAlg f) := ⟨((1 : A), (0 : V))⟩
instance : Mul (BilAlg f) := ⟨fun x y => (x.1 * y.1 + f x.2 y.2, x.1 • y.2 + y.1 • x.2)⟩
instance {F : Type u} [Field F] [Algebra F A] [Module F V] : Module F (BilAlg f) :=
  inferInstanceAs (Module F (A × V))
end BilAlg
end Bil

section Notions
variable (F : Type u) [Field F] (J : Type v) [NonAssocCommRing J] [Module F J]

/-- `J` is a (linear) Jordan algebra over `F`. -/
def IsJordanAlgebra : Prop :=
  IsScalarTower F J J ∧ SMulCommClass F J J ∧ IsCommJordan J

/-- `J` is an `H_2`-algebra: a unital Jordan `F`-algebra containing `H_2(F)`
with the same identity element. -/
def IsH2Algebra [NeZero (2 : F)] : Prop :=
  IsJordanAlgebra F J ∧
    ∃ ι : Herm (Involution.id F) →ₗ[F] J, Function.Injective ι ∧ ι 1 = 1 ∧
      ∀ x y, ι (x * y) = ι x * ι y

/-- `J` is special: it embeds in `B^(+)` for an associative `F`-algebra `B`.
(The embedding is not required to preserve 1.) -/
def IsSpecial : Prop :=
  ∃ (B : Type w) (_ : Ring B) (_ : Algebra F B) (φ : J →ₗ[F] B), Function.Injective φ ∧
    ∀ x y, φ (x * y) = (2 : F)⁻¹ • (φ x * φ y + φ y * φ x)

/-- `J` is isomorphic to some `H_2(A,*)`. -/
def IsHermitianType : Prop :=
  ∃ (A : Type w) (_ : Ring A) (_ : Algebra F A) (σ : Involution F A) (φ : J ≃ₗ[F] Herm σ),
    ∀ x y, φ (x * y) = φ x * φ y

/-- `J` is isomorphic to the algebra of a symmetric bilinear form over a commutative
associative `F`-algebra `A`. -/
def IsBilinearFormType : Prop :=
  ∃ (A : Type w) (_ : CommRing A) (_ : Algebra F A) (V : Type w) (_ : AddCommGroup V)
    (_ : Module A V) (_ : Module F V) (_ : IsScalarTower F A V)
    (f : LinearMap.BilinForm A V) (_ : ∀ x y, f x y = f y x) (φ : J ≃ₗ[F] BilAlg f),
    ∀ x y, φ (x * y) = φ x * φ y

/-- A subspace that absorbs multiplication (one side suffices: `J` is commutative). -/
def IsIdealOf (K : Submodule F J) : Prop := ∀ x ∈ K, ∀ y : J, x * y ∈ K

/-- `J` is prime: the product of two nonzero ideals is nonzero. -/
def IsPrimeAlgebra : Prop :=
  ∀ K L : Submodule F J, IsIdealOf F J K → IsIdealOf F J L →
    (∀ x ∈ K, ∀ y ∈ L, x * y = 0) → K = ⊥ ∨ L = ⊥
end Notions

/-- **Theorem A.** Over every field `F` with `2 ≠ 0` there is a 15-dimensional
`H_2`-algebra `J` that is not special, and it is a homomorphic image of `H_2(A,*)` for a
16-dimensional associative algebra `A` with involution. -/
def TheoremA (F : Type u) [Field F] [NeZero (2 : F)] : Prop :=
  ∃ (J : Type u) (_ : NonAssocCommRing J) (_ : Module F J),
    IsH2Algebra F J ∧ Module.finrank F J = 15 ∧ ¬ IsSpecial.{u, u, w} F J ∧
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra F A) (σ : Involution F A),
      Module.finrank F A = 16 ∧
      ∃ π : Herm σ →ₗ[F] J, Function.Surjective π ∧ ∀ x y, π (x * y) = π x * π y

/-- **Theorem B.** There is a non-special `H_2`-algebra of dimension 15, and a special
prime `H_2`-algebra, each isomorphic neither to any `H_2(A,*)` nor to any algebra of
bilinear form. -/
def TheoremB (F : Type u) [Field F] [NeZero (2 : F)] : Prop :=
  (∃ (J : Type u) (_ : NonAssocCommRing J) (_ : Module F J),
    IsH2Algebra F J ∧ Module.finrank F J = 15 ∧ ¬ IsSpecial.{u, u, w} F J ∧
    ¬ IsHermitianType.{u, u, w} F J ∧ ¬ IsBilinearFormType.{u, u, w} F J) ∧
  (∃ (J : Type u) (_ : NonAssocCommRing J) (_ : Module F J),
    IsH2Algebra F J ∧ IsSpecial.{u, u, u} F J ∧ IsPrimeAlgebra F J ∧
    ¬ IsHermitianType.{u, u, w} F J ∧ ¬ IsBilinearFormType.{u, u, w} F J)

/-! ## Sanity checks -/

/-- `[NeZero (2 : F)]` is the paper's "characteristic different from 2". -/
example (F : Type u) [Field F] : NeZero (2 : F) ↔ ringChar F ≠ 2 := by
  refine ⟨fun h hc => h.out ?_, fun h => ⟨Ring.two_ne_zero h⟩⟩
  have := ringChar.Nat.cast_ringChar (R := F)
  rw [hc] at this; exact_mod_cast this

/-- `H_2(A,*)` is special. -/
theorem herm_isSpecial {F : Type u} {A : Type v} [Field F] [NeZero (2 : F)] [Ring A]
    [Algebra F A] (σ : Involution F A) : IsSpecial.{u, v, v} F (Herm σ) :=
  ⟨Matrix (Fin 2) (Fin 2) A, inferInstance, inferInstance, Herm.val, Herm.val_injective,
    Herm.val_mul⟩

/-- `H_2(F)` is itself an `H_2`-algebra. -/
example (F : Type u) [Field F] [NeZero (2 : F)] : IsH2Algebra F (Herm (Involution.id F)) :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩, LinearMap.id, fun _ _ h => h, rfl,
    fun _ _ => rfl⟩

end H2ALG
