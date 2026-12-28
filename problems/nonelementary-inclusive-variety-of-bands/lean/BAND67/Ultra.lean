import BAND67.Defs

/-! The compactness step, through an ultraproduct: an elementary class of semigroups that contains
every member of an increasing chain also contains (a semigroup in which embeds) its union. -/

universe w

namespace BAND67

open FirstOrder Filter

theorem inVariety_of_injective {I : Set (Word × Set Word)} {S S' : Type*} [Mul S] [Mul S']
    (ι : S →ₙ* S') (hι : Function.Injective ι) (h : InVariety I S') : InVariety I S := by
  intro p hp ψ
  obtain ⟨v, hv, e⟩ := h p hp (ι.comp ψ)
  exact ⟨v, hv, hι e⟩

noncomputable section
variable (M : ℕ → Type w) [∀ n, Semigroup (M n)]

/-- The ultraproduct along a nonprincipal ultrafilter on `ℕ`. -/
def UP : Type w := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product M

/-- The class of a sequence. -/
def cls (x : ∀ n, M n) : UP M := Quotient.mk _ x

variable {M}

omit [∀ n, Semigroup (M n)] in
theorem cls_eq {x y : ∀ n, M n} : cls M x = cls M y ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n = y n :=
  Quotient.eq

instance : Mul (UP M) where
  mul := Quotient.map₂ (fun x y n => x n * y n) fun _ _ h _ _ h' => by
    filter_upwards [h, h'] with n h h'
    exact congrArg₂ (· * ·) h h'

theorem cls_mul (x y : ∀ n, M n) : cls M x * cls M y = cls M (fun n => x n * y n) := rfl

instance : Semigroup (UP M) where
  mul_assoc a b c := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact congrArg (cls M) (funext fun n => mul_assoc _ _ _)

/-- Łoś's theorem for `Models`. -/
theorem models_UP [∀ n, Nonempty (M n)] (Θ : Lmul.Theory) (h : ∀ n, Models (M n) Θ) :
    Models (UP M) Θ := by
  letI := fun n => mulStructure (M n)
  have hs : mulStructure (UP M) = (Language.Ultraproduct.structure :
      Lmul.Structure (((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product M)) := by
    refine Language.Structure.ext ?_ ?_
    · funext n f x
      cases f
      obtain ⟨y, rfl⟩ : ∃ y : Fin 2 → ∀ n, M n, x = fun i => cls M (y i) :=
        ⟨fun i => (x i).out, funext fun i => (Quotient.out_eq (x i)).symm⟩
      exact (Language.Ultraproduct.funMap_cast (L := Lmul) (M := M) (u := hyperfilter ℕ)
        MulFunc.mul y).symm
    · funext n r
      exact nomatch r
  have key : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product M ⊨ Θ := by
    refine ⟨fun φ hφ => ?_⟩
    refine (Language.Ultraproduct.sentence_realize (M := M) (u := hyperfilter ℕ) φ).2 ?_
    exact Eventually.of_forall fun n => (h n).realize_of_mem φ hφ
  unfold Models
  rw [hs]
  exact key

end

/-- If `A` is the union of an increasing chain of nonempty subsemigroups `B n`, and copies of all
the `B n` lie in the elementary inclusive variety defined by `I`, then so does `A`. -/
theorem mem_of_chain {I : Set (Word × Set Word)} (hI : IsElementary.{w} I) {A : Type} [Semigroup A]
    (B : ℕ → Subsemigroup A) (mono : Monotone B) (cover : ∀ a, ∃ n, a ∈ B n)
    (ne : ∀ n, Nonempty (B n)) (h : ∀ n, InVariety I (B n)) : InVariety I A := by
  classical
  obtain ⟨Θ, hΘ⟩ := hI
  let M : ℕ → Type w := fun n => ULift.{w} (B n)
  have : ∀ n, Nonempty (M n) := fun n => ⟨⟨(ne n).some⟩⟩
  have hM : ∀ n, Models (M n) Θ := fun n =>
    (hΘ (M n)).1 (inVariety_of_injective (S' := B n)
      ⟨ULift.down, fun _ _ => rfl⟩ ULift.down_injective (h n))
  have : Nonempty (UP M) := ⟨cls M fun n => (Classical.arbitrary (M n))⟩
  have hU : InVariety I (UP M) := (hΘ (UP M)).2 (models_UP Θ hM)
  let s : A → ∀ n, M n := fun a n => if h : a ∈ B n then ⟨⟨a, h⟩⟩ else Classical.arbitrary (M n)
  have ev : ∀ a, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a ∈ B n := by
    intro a
    obtain ⟨n, hn⟩ := cover a
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun m hm => mono hm hn)
  have hs : ∀ {a n} (h : a ∈ B n), s a n = ⟨⟨a, h⟩⟩ := fun h => dite_eq_left h
  refine inVariety_of_injective (S' := UP M) ⟨fun a => cls M (s a), fun a b => ?_⟩ ?_ hU
  · rw [cls_mul, cls_eq]
    filter_upwards [ev a, ev b] with n ha hb
    rw [hs ha, hs hb, hs (mul_mem ha hb)]
    rfl
  · intro a b hab
    have hab := cls_eq.1 hab
    obtain ⟨n, h1, h2, h3⟩ := (hab.and ((ev a).and (ev b))).exists
    rw [hs h2, hs h3] at h1
    exact congrArg (fun x : M n => (x.down : A)) h1

end BAND67
