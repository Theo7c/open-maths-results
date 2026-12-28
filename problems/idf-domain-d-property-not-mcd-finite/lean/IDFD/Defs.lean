import Mathlib

/-! Definitions and final statement for IDFD: an IDF-domain with the D-property that is not
MCD-finite. -/

namespace IDFD

/-- D-property: for nonzero `a, b, c`, if `a ∣ b * c` and every common divisor of `a` and `b` is a
unit, then `a ∣ c`. -/
def DProperty (R : Type*) [CommRing R] : Prop :=
  ∀ a b c : R, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ∣ b * c → (∀ y, y ∣ a → y ∣ b → IsUnit y) → a ∣ c

/-- IDF: each nonzero element has finitely many irreducible divisors up to associates. -/
def IDF (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, a ≠ 0 → {q : Associates R | ∃ p : R, Irreducible p ∧ p ∣ a ∧ Associates.mk p = q}.Finite

/-- Antimatter: there are no irreducible elements. -/
def Antimatter (R : Type*) [CommRing R] : Prop := ∀ p : R, ¬ Irreducible p

/-- `d` is an MCD of the tuple `a`: `a i = d * e i` for all `i`, and every common divisor of the
quotients `e i` is a unit. -/
def IsMCD {R ι : Type*} [CommRing R] (a : ι → R) (d : R) : Prop :=
  ∃ e : ι → R, (∀ i, a i = d * e i) ∧ ∀ y, (∀ i, y ∣ e i) → IsUnit y

/-- The MCDs of a tuple, up to associates. -/
def mcdClasses {R ι : Type*} [CommRing R] (a : ι → R) : Set (Associates R) :=
  {q | ∃ d, IsMCD a d ∧ Associates.mk d = q}

/-- MCD-finite: every finite nonempty tuple of nonzero elements has finitely many MCDs up to
associates. -/
def MCDFinite (R : Type*) [CommRing R] : Prop :=
  ∀ (n : ℕ) (a : Fin n → R), 0 < n → (∀ i, a i ≠ 0) → (mcdClasses a).Finite

/-- Property 1: two nonzero elements generate the unit ideal or have a common nonunit divisor. -/
def ComaximalOrCommonDivisor (R : Type*) [CommRing R] : Prop :=
  ∀ a b : R, a ≠ 0 → b ≠ 0 →
    Ideal.span {a, b} = ⊤ ∨ ∃ x, x ∣ a ∧ x ∣ b ∧ ¬ IsUnit x

/-- The Theorem, together with its consequence for `R[X]`. -/
def MainTheorem : Prop :=
  ∃ (R : Type) (_ : CommRing R), IsDomain R ∧ CharZero R ∧ Countable R ∧
    ComaximalOrCommonDivisor R ∧ DProperty R ∧
    Antimatter R ∧ IDF R ∧
    (∃ a : Fin 3 → R, (∀ i, a i ≠ 0) ∧
      ∃ d : ℕ → R, (∀ n, IsMCD a (d n)) ∧ ∀ m n, m ≠ n → ¬ Associated (d m) (d n)) ∧
    ¬ MCDFinite R ∧
    ¬ IDF (Polynomial R)

/-- Consequence of Eftekhari-Khorsandi, Theorem 2.1: if `R[X]` is IDF then `R` is MCD-finite. -/
def PolynomialIDFImpliesMCDFinite : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R], IDF (Polynomial R) → MCDFinite R

/-! ### Sanity checks -/

example (K : Type*) [Field K] : Antimatter K := fun p hp =>
  hp.not_isUnit (isUnit_iff_ne_zero.2 hp.ne_zero)

example : ¬ Antimatter ℤ := fun h => h 2 Int.prime_two.irreducible

example : IDF ℤ := fun a ha => by
  have h : {d : ℤ | d ∣ a}.Finite :=
    (Set.finite_Icc (-|a|) |a|).subset fun d hd =>
      abs_le.1 (Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs d a).2 hd))
  refine (h.image Associates.mk).subset ?_
  rintro q ⟨p, -, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

example : DProperty ℤ := fun a b c _ _ _ h hc =>
  IsCoprime.dvd_of_dvd_mul_left
    (isCoprime_of_dvd a b (by tauto) fun z hz _ h1 h2 => hz (hc z h1 h2)) h

/-- `2` is an MCD of `(4, 6)` in `ℤ`, and `1` is not. -/
example : IsMCD ![(4 : ℤ), 6] 2 := by
  refine ⟨![2, 3], by simp [Fin.forall_fin_two], fun y hy => ?_⟩
  have h0 : y ∣ 2 := hy 0
  have h1 : y ∣ 3 := hy 1
  exact isUnit_of_dvd_one (by simpa using dvd_sub h1 h0)

example : ¬ IsMCD ![(4 : ℤ), 6] 1 := by
  rintro ⟨e, he, h⟩
  have h0 : (4 : ℤ) = e 0 := by simpa using he 0
  have h1 : (6 : ℤ) = e 1 := by simpa using he 1
  have := h 2 (by rw [Fin.forall_fin_two, ← h0, ← h1]; constructor <;> norm_num)
  exact Int.prime_two.not_unit this

end IDFD
