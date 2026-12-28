import Mathlib

/-! # UFDN: statement. Source: `paper-proof.md`. -/

namespace UFDN

universe u

/-- Quasi-n-factorial: two products of `n` atoms that are equal agree up to order and associates. -/
def QuasiFactorial (n : ℕ) (S : Type u) [CommRing S] : Prop :=
  ∀ α β : Fin n → S, (∀ i, Irreducible (α i)) → (∀ i, Irreducible (β i)) →
    ∏ i, α i = ∏ i, β i → ∃ σ : Equiv.Perm (Fin n), ∀ i, Associated (α i) (β (σ i))

/-- Atomic: every nonzero nonunit is a finite product of atoms. -/
def Atomic (S : Type u) [CommRing S] : Prop :=
  ∀ s : S, s ≠ 0 → ¬ IsUnit s → ∃ m : Multiset S, (∀ a ∈ m, Irreducible a) ∧ m.prod = s

/-- Bounded factorization domain: atomic, and for each nonzero nonunit there is a bound on the
number of factors in its factorizations into nonunits (in particular into atoms). -/
def BoundedFactorization (S : Type u) [CommRing S] : Prop :=
  Atomic S ∧ ∀ s : S, s ≠ 0 → ¬ IsUnit s →
    ∃ B : ℕ, ∀ m : Multiset S, (∀ a ∈ m, ¬ IsUnit a) → m.prod = s → Multiset.card m ≤ B

/-- The Theorem. `Algebra k S` with `k` a field and `S` a domain says that `S` contains `k`. -/
def MainStatement : Prop :=
  ∀ (N : ℕ) (_ : 2 ≤ N) (k : Type u) [Field k] [Countable k],
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S),
      BoundedFactorization S ∧
      (∀ s : S, IsUnit s ↔ ∃ c : k, c ≠ 0 ∧ algebraMap k S c = s) ∧
      IsIntegrallyClosed S ∧
      (∀ n, 2 ≤ n → n ≤ N → QuasiFactorial n S) ∧
      ¬ UniqueFactorizationMonoid S

/-- The case N = 2: an atomic quasi-2-factorial domain need not be a UFD. -/
def QuasiTwoStatement : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S),
    Atomic S ∧ QuasiFactorial 2 S ∧ ¬ UniqueFactorizationMonoid S

/-- Remark: no finite set of values `n` can replace "all n". -/
def NoFiniteSetStatement : Prop :=
  ∀ F : Finset ℕ, ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S),
    Atomic S ∧ (∀ n ∈ F, QuasiFactorial n S) ∧ ¬ UniqueFactorizationMonoid S

/-! ## Sanity checks -/

theorem quasi_zero (S : Type u) [CommRing S] : QuasiFactorial 0 S :=
  fun _ _ _ _ _ => ⟨1, fun i => i.elim0⟩

theorem quasi_one (S : Type u) [CommRing S] : QuasiFactorial 1 S := by
  intro α β _ _ h
  refine ⟨1, fun i => ?_⟩
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp at h
  simp [h]

/-- `ℤ√-5` is not quasi-2-factorial: `2 * 3 = (1 + √-5)(1 - √-5)`. So the property can fail. -/
theorem not_quasi_two_sqrt : ¬ QuasiFactorial 2 (ℤ√(-5)) := by
  have key : ∀ z : ℤ√(-5), z.norm = 4 ∨ z.norm = 9 ∨ z.norm = 6 → Irreducible z := by
    intro z hz
    have nn : ∀ w : ℤ√(-5), 0 ≤ w.norm := fun w => by
      rw [Zsqrtd.norm_def]; nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
    have un : ∀ w : ℤ√(-5), w.norm = 1 → IsUnit w := fun w hw => by
      rw [← Zsqrtd.norm_eq_one_iff, hw]; rfl
    have bad : ∀ w : ℤ√(-5), w.norm ≠ 2 ∧ w.norm ≠ 3 := fun w => by
      have h1 : w.norm = w.re * w.re + 5 * (w.im * w.im) := by rw [Zsqrtd.norm_def]; ring
      constructor <;> intro h <;> rw [h1] at h
      all_goals
        have h2 : w.im = 0 := by
          by_contra h0
          have : 1 ≤ w.im * w.im := by
            have := mul_self_pos.mpr h0
            omega
          nlinarith [mul_self_nonneg w.re]
        rw [h2] at h
        have h3 : w.re ≤ 2 := by nlinarith
        have h4 : -2 ≤ w.re := by nlinarith
        interval_cases w.re <;> omega
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · have := Zsqrtd.norm_eq_one_iff.mpr h
      omega
    · have h : z.norm = a.norm * b.norm := by rw [hab, Zsqrtd.norm_mul]
      have ha := nn a
      have hb := nn b
      have ba := bad a
      have bb := bad b
      by_contra hc
      push Not at hc
      have a1 : a.norm ≠ 1 := fun h => hc.1 (un a h)
      have b1 : b.norm ≠ 1 := fun h => hc.2 (un b h)
      have a0 : a.norm ≠ 0 := fun h' => by rw [h', zero_mul] at h; omega
      have b0 : b.norm ≠ 0 := fun h' => by rw [h', mul_zero] at h; omega
      have a4 : 4 ≤ a.norm := by omega
      have b4 : 4 ≤ b.norm := by omega
      have : 16 ≤ a.norm * b.norm := by nlinarith
      omega
  intro h
  obtain ⟨σ, hσ⟩ := h ![2, 3] ![⟨1, 1⟩, ⟨1, -1⟩]
    (by intro i; fin_cases i <;> exact key _ (by decide))
    (by intro i; fin_cases i <;> exact key _ (by decide))
    (by simp only [Fin.prod_univ_two]; decide)
  have h0 := hσ 0
  obtain ⟨u, hu⟩ := h0
  have h1 : (![2, 3] 0 : ℤ√(-5)).norm * (u : ℤ√(-5)).norm
      = (![(⟨1, 1⟩ : ℤ√(-5)), ⟨1, -1⟩] (σ 0)).norm := by rw [← Zsqrtd.norm_mul, hu]
  have h2 : (![(⟨1, 1⟩ : ℤ√(-5)), ⟨1, -1⟩] (σ 0)).norm = 6 := by
    generalize σ 0 = i
    fin_cases i <;> decide
  have h3 : (![2, 3] 0 : ℤ√(-5)).norm = 4 := by decide
  rw [h2, h3] at h1
  omega

end UFDN
