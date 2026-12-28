import SHEST42.Defs

/-! General facts on relatively free algebras. -/
namespace SHEST42
universe u
open FreeNonUnitalNonAssocAlgebra

theorem IsProd.map {A B H : Type*} [Mul A] [Mul B] [FunLike H A B] [MulHomClass H A B] (φ : H) {k : ℕ} {x : A}
    (h : IsProd k x) : IsProd k (φ x) := by
  induction h with
  | one x => exact .one _
  | mul _ _ h1 h2 => rw [map_mul]; exact .mul h1 h2

theorem IsProd.lift_surj {A B H : Type*} [Mul A] [Mul B] [FunLike H A B] [MulHomClass H A B] (φ : H)
    (hφ : Function.Surjective φ) {k : ℕ} {y : B} (h : IsProd k y) : ∃ x, IsProd k x ∧ φ x = y := by
  induction h with
  | one y => obtain ⟨x, rfl⟩ := hφ y; exact ⟨x, .one x, rfl⟩
  | mul _ _ h1 h2 =>
    obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨b, hb, rfl⟩ := h2
    exact ⟨a * b, .mul ha hb, map_mul _ _ _⟩

section
variable {F : Type u} [Field F]

/-- Extend `n` values by zero. -/
def ext0 {A : Type u} [Zero A] {n : ℕ} (x : Fin n → A) (i : ℕ) : A := if h : i < n then x ⟨i, h⟩ else 0

variable {A : Type u} [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
variable {B : Type u} [NonUnitalNonAssocRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]

theorem hom_lift (φ : A →ₙₐ[F] B) (v : ℕ → A) (P : FreeNonUnitalNonAssocAlgebra F ℕ) :
    φ (lift F v P) = lift F (fun i => φ (v i)) P := by
  have : φ.comp (lift F v) = lift F (fun i => φ (v i)) := by
    apply FreeNonUnitalNonAssocAlgebra.hom_ext; intro i; simp
  exact DFunLike.congr_fun this P

/-- Set the variables from `n` on to zero. -/
noncomputable def cut (n : ℕ) : FreeNonUnitalNonAssocAlgebra F ℕ →ₙₐ[F] FreeNonUnitalNonAssocAlgebra F ℕ :=
  lift F fun i => if i < n then of F i else 0

theorem lift_cut (n : ℕ) (v : ℕ → A) (P : FreeNonUnitalNonAssocAlgebra F ℕ) :
    lift F v (cut n P) = lift F (ext0 fun i : Fin n => v i) P := by
  rw [cut, hom_lift]
  congr 2; funext i; unfold ext0; split_ifs <;> simp

theorem lift_ext0_cut {n : ℕ} (x : Fin n → A) (P : FreeNonUnitalNonAssocAlgebra F ℕ) :
    lift F (ext0 x) (cut n P) = lift F (ext0 x) P := by
  rw [lift_cut]; congr 2; funext i; unfold ext0; split_ifs <;> simp_all

theorem surj_of_adjoin {n : ℕ} (x : Fin n → A) (h : NonUnitalAlgebra.adjoin F (Set.range x) = ⊤) :
    Function.Surjective (lift F (ext0 x)) := by
  intro a
  have h1 : NonUnitalAlgebra.adjoin F (Set.range x) ≤ NonUnitalAlgHom.range (lift F (ext0 x)) := by
    apply NonUnitalAlgebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact (NonUnitalAlgHom.mem_range _).2 ⟨of F (i : ℕ), by simp [ext0]⟩
  rw [h] at h1
  exact (NonUnitalAlgHom.mem_range _).1 (h1 (NonUnitalAlgebra.mem_top))

/-- An identity in `n` variables that holds in `A` holds in every algebra of `Var(A)`. -/
theorem InVar.ext0 (h : InVar F A B) {n : ℕ} (P : FreeNonUnitalNonAssocAlgebra F ℕ)
    (hP : ∀ v : Fin n → A, lift F (ext0 v) P = 0) (y : Fin n → B) : lift F (SHEST42.ext0 y) P = 0 := by
  rw [← lift_ext0_cut]
  exact h _ (fun v => by rw [lift_cut]; exact hP _) _

theorem exists_factor {P : Type*} [NonUnitalNonAssocRing P] [Module F P]
    (π : P →ₙₐ[F] A) (ψ : P →ₙₐ[F] B) (hπ : Function.Surjective π) (hk : ∀ p, π p = 0 → ψ p = 0) :
    ∃ φ : A →ₙₐ[F] B, ∀ p, φ (π p) = ψ p := by
  have key : ∀ p q, π p = π q → ψ p = ψ q := fun p q h => by
    rw [← sub_eq_zero, ← map_sub]; exact hk _ (by rw [map_sub, h, sub_self])
  choose s hs using hπ
  refine ⟨{ toFun := fun a => ψ (s a), map_smul' := ?_, map_zero' := ?_, map_add' := ?_, map_mul' := ?_ },
    fun p => key _ _ (hs _)⟩
  · intro c a
    change ψ _ = c • ψ _
    rw [← map_smul]; apply key; rw [map_smul, hs, hs]
  · change ψ _ = 0
    exact hk _ (hs 0)
  · intro a b
    change ψ _ = ψ _ + ψ _
    rw [← map_add]; apply key; rw [map_add, hs, hs, hs]
  · intro a b
    change ψ _ = ψ _ * ψ _
    rw [← map_mul]; apply key; rw [map_mul, hs, hs, hs]

/-- The relatively free algebra exists. -/
theorem exists_relFree (F : Type u) [Field F] (A : Type u) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (n : ℕ) :
    ∃ (G : Type u) (_ : NonUnitalNonAssocRing G) (_ : Module F G) (_ : IsScalarTower F G G) (_ : SMulCommClass F G G)
      (x : Fin n → G), IsRelFree F A n G x := by
  let c : Fin n → ((Fin n → A) → A) := fun i p => p i
  let S := NonUnitalAlgebra.adjoin F (Set.range c)
  let x : Fin n → S := fun i => ⟨c i, NonUnitalAlgebra.subset_adjoin F ⟨i, rfl⟩⟩
  let ev : (Fin n → A) → (S →ₙₐ[F] A) := fun p =>
    { toFun := fun g => g.1 p, map_smul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  have hev : ∀ g : S, (∀ p, ev p g = 0) → g = 0 := fun g hg => Subtype.ext (funext hg)
  have hgen : NonUnitalAlgebra.adjoin F (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ -
    induction hg using NonUnitalAlgebra.adjoin_induction with
    | mem g hg => obtain ⟨i, rfl⟩ := hg; exact NonUnitalAlgebra.subset_adjoin F ⟨i, rfl⟩
    | zero => exact zero_mem (NonUnitalAlgebra.adjoin F (Set.range x))
    | add a b ha hb h1 h2 => exact add_mem h1 h2
    | mul a b ha hb h1 h2 => exact mul_mem h1 h2
    | smul r a ha h1 => exact SMulMemClass.smul_mem r h1
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, x, ?_, hgen, ?_⟩
  · intro P hP v
    exact hev _ fun p => by rw [hom_lift]; exact hP _
  · intro B _ _ _ _ hB y
    obtain ⟨φ, hφ⟩ := exists_factor (lift F (ext0 x)) (lift F (ext0 y)) (surj_of_adjoin x hgen) (by
      intro P hP
      refine hB.ext0 P (fun v => ?_) y
      have h := congrArg (ev v) hP
      rw [hom_lift, map_zero] at h
      rw [← h]; congr 2; funext i; unfold ext0; split_ifs
      · rfl
      · exact (map_zero _).symm)
    refine ⟨φ, fun i => ?_⟩
    have := hφ (of F (i : ℕ))
    simpa [ext0] using this

/-- If long products vanish under all evaluations at `n` elements of `A`, the free algebra is nilpotent. -/
theorem relFree_nilpotent {n k : ℕ} {x : Fin n → B} (h : IsRelFree F A n B x)
    (hk : ∀ (v : Fin n → A) (P : FreeNonUnitalNonAssocAlgebra F ℕ), IsProd k P → lift F (ext0 v) P = 0) :
    NilpotentOf k B := by
  intro g hg
  obtain ⟨P, hP, rfl⟩ := hg.lift_surj (lift F (ext0 x)) (surj_of_adjoin x h.2.1)
  exact h.1.ext0 P (fun v => hk v P hP) x
end
end SHEST42
