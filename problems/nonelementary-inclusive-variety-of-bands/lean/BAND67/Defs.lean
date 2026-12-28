import Mathlib

/-! A nonelementary inclusive variety of bands (Lyapin's Notebook 6.7): definitions and statement. -/

universe w

namespace BAND67

open FirstOrder

/-- The free semigroup `X⁺` on a countably infinite alphabet `X = ℕ` (nonempty words). -/
abbrev Word := FreeSemigroup ℕ

/-- `S` satisfies the inclusion `u ∈̂ V`: every homomorphism `ψ : X⁺ → S` has some `v ∈ V`
with `ψ u = ψ v`. -/
def Satisfies (S : Type*) [Mul S] (u : Word) (V : Set Word) : Prop :=
  ∀ ψ : Word →ₙ* S, ∃ v ∈ V, ψ u = ψ v

/-- Membership in the inclusive variety defined by a set `I` of inclusions. -/
def InVariety (I : Set (Word × Set Word)) (S : Type*) [Mul S] : Prop :=
  ∀ p ∈ I, Satisfies S p.1 p.2

/-- The function symbols of the language of semigroups: one binary symbol. -/
inductive MulFunc : ℕ → Type
  | mul : MulFunc 2

/-- The first-order language with one binary function symbol and no relation symbols
(equality is part of the logic). -/
def Lmul : FirstOrder.Language.{0, 0} := ⟨MulFunc, fun _ => Empty⟩

/-- A set with a multiplication, as a first-order structure. -/
@[reducible] def mulStructure (S : Type*) [Mul S] : Lmul.Structure S where
  funMap := fun {_} f x => match f with
    | .mul => x 0 * x 1
  RelMap := fun {_} r _ => nomatch r

/-- `S` is a model of the set `Σ` of first-order sentences. -/
def Models (S : Type*) [Mul S] (T : Lmul.Theory) : Prop :=
  letI := mulStructure S
  S ⊨ T

/-- The inclusive variety defined by `I` is elementary (axiomatizable): some set of first-order
sentences has exactly its members as models, among nonempty semigroups in the universe `w`. -/
def IsElementary (I : Set (Word × Set Word)) : Prop :=
  ∃ T : Lmul.Theory, ∀ (S : Type w) [Semigroup S] [Nonempty S], InVariety I S ↔ Models S T

/-- A band: every element is idempotent. -/
def IsBand (S : Type*) [Mul S] : Prop := ∀ x : S, x * x = x

/-- The two inclusions `x ∈̂ {x²}` and `u ∈̂ V`. -/
def bandIncl (u : Word) (V : Set Word) : Set (Word × Set Word) :=
  {(FreeSemigroup.of 0, {FreeSemigroup.of 0 * FreeSemigroup.of 0}), (u, V)}

/-- The theorem. There are a word `u` and a countably infinite `V` such that the class `K` defined by
`{x ∈̂ {x²}, u ∈̂ V}` is not axiomatizable; more precisely some countable band `T ∉ K` has all its finite
subsemigroups in `K`. -/
def MainStatement : Prop :=
  ∃ (u : Word) (V : Set Word), V.Countable ∧ V.Infinite ∧
    ¬ IsElementary.{w} (bandIncl u V) ∧
    ∃ (T : Type) (_ : Semigroup T), Countable T ∧ IsBand T ∧ ¬ InVariety (bandIncl u V) T ∧
      ∀ S : Subsemigroup T, Finite S → InVariety (bandIncl u V) S

/-! ### Sanity checks -/

/-- `x ∈̂ {x²}` says exactly that the semigroup is a band. -/
theorem satisfies_sq_iff (S : Type*) [Semigroup S] :
    Satisfies S (FreeSemigroup.of 0) {FreeSemigroup.of 0 * FreeSemigroup.of 0} ↔ IsBand S := by
  constructor
  · intro h x
    obtain ⟨v, rfl, hv⟩ := h (FreeSemigroup.lift fun _ => x)
    simpa using hv.symm
  · intro h ψ
    exact ⟨_, rfl, by rw [map_mul, h]⟩

/-- The class is "bands satisfying `u ∈̂ V`". -/
theorem inVariety_bandIncl (S : Type*) [Semigroup S] (u : Word) (V : Set Word) :
    InVariety (bandIncl u V) S ↔ IsBand S ∧ Satisfies S u V := by
  rw [← satisfies_sq_iff]
  simp [InVariety, bandIncl]

/-- `Bool` with `&&` is a band, `ℕ` with `+` (as `Multiplicative ℕ`) is not. -/
example : IsBand (Multiplicative ℕ) ↔ False := by
  simp only [iff_false]
  intro h
  exact absurd (congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd 1))) (by decide)

/-- An inclusion that forces a finite choice: `x ∈̂ {xy, yx}` holds in left zero semigroups. -/
example (S : Type) [Semigroup S] (h : ∀ a b : S, a * b = a) :
    Satisfies S (.of 0) {.of 0 * .of 1, .of 1 * .of 0} :=
  fun ψ => ⟨_, Or.inl rfl, by rw [map_mul, h]⟩

/-- `IsElementary` is not vacuously false: the class of all bands is elementary. -/
theorem bands_elementary : IsElementary.{w}
    {((.of 0 : Word), ({.of 0 * .of 0} : Set Word))} := by
  let t : Lmul.Term (Empty ⊕ Fin 1) := .var (Sum.inr 0)
  let φ : Lmul.Sentence :=
    (Language.Term.bdEqual (Language.Term.func (L := Lmul) MulFunc.mul ![t, t]) t).all
  refine ⟨{φ}, fun S _ _ => ?_⟩
  have h1 : InVariety {((.of 0 : Word), ({.of 0 * .of 0} : Set Word))} S ↔ IsBand S := by
    rw [← satisfies_sq_iff]; simp [InVariety]
  rw [h1, Models]
  letI := mulStructure S
  simp only [Language.Theory.model_iff, Set.mem_singleton_iff, forall_eq]
  rfl

end BAND67
