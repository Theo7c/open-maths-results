import IDFD.Defs

/-! If `R[X]` is IDF then `R` is MCD-finite (the direction of Eftekhari-Khorsandi, Theorem 2.1,
that is needed). -/

namespace IDFD
open Polynomial Pointwise

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A polynomial with no nonunit constant divisor is a product of at most `natDegree`
irreducibles. -/
lemma mem_pow_natDegree (f : R[X]) (hf : f ≠ 0) :
    ∀ (n : ℕ) (g : R[X]), g.natDegree = n → g ∣ f → (∀ c, C c ∣ g → IsUnit c) →
      Associates.mk g ∈ (insert 1 {q : Associates R[X] |
        ∃ p, Irreducible p ∧ p ∣ f ∧ Associates.mk p = q}) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hn hgf hc
    have h1 : (1 : Associates R[X]) ∈ insert 1 {q : Associates R[X] |
        ∃ p, Irreducible p ∧ p ∣ f ∧ Associates.mk p = q} := Set.mem_insert _ _
    have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero hf hgf
    by_cases hu : IsUnit g
    · rw [Associates.mk_eq_one.2 hu]; exact Set.one_mem_pow h1
    have hdeg : ∀ k, k ∣ g → ¬ IsUnit k → 1 ≤ k.natDegree := by
      intro k hk hku
      by_contra h
      have h' : k = C (k.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      apply hku
      rw [h'] at hk ⊢
      exact (hc _ hk).map C
    by_cases hi : Irreducible g
    · refine Set.pow_subset_pow_right h1 (hn ▸ hdeg g dvd_rfl hu) ?_
      rw [pow_one]
      exact Or.inr ⟨g, hi, hgf, rfl⟩
    · have : ∃ a b, g = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra h
        push Not at h
        exact hi ⟨hu, fun {a b} hab => by
          by_cases ha : IsUnit a
          · exact Or.inl ha
          · exact Or.inr (h a b hab ha)⟩
      obtain ⟨a, b, rfl, ha, hb⟩ := this
      have da := hdeg a (dvd_mul_right _ _) ha
      have db := hdeg b (dvd_mul_left _ _) hb
      have hd := natDegree_mul (left_ne_zero_of_mul hg0) (right_ne_zero_of_mul hg0)
      have e : n = a.natDegree + b.natDegree := by omega
      rw [e, pow_add, ← Associates.mk_mul_mk]
      exact Set.mul_mem_mul
        (ih _ (by omega) a rfl ((dvd_mul_right _ _).trans hgf)
          fun c h => hc c (h.trans (dvd_mul_right _ _)))
        (ih _ (by omega) b rfl ((dvd_mul_left _ _).trans hgf)
          fun c h => hc c (h.trans (dvd_mul_left _ _)))

lemma finite_pow {M : Type*} [Monoid M] {s : Set M} (hs : s.Finite) (n : ℕ) : (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem mcdFinite_of_idf_polynomial (h : IDF R[X]) : MCDFinite R := by
  intro n a hn ha
  let F : (Fin n → R) → R[X] := fun e => ∑ i : Fin n, C (e i) * X ^ (i : ℕ)
  have hF : ∀ e (i : Fin n), (F e).coeff i = e i := by
    intro e i
    simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj]
    simp
  have hf : F a ≠ 0 := fun h0 => ha ⟨0, hn⟩ (by rw [← hF a ⟨0, hn⟩, h0, coeff_zero])
  have hmul : ∀ d e, (∀ i, a i = d * e i) → F a = C d * F e := by
    intro d e he
    simp only [F, Finset.mul_sum, he, C_mul, mul_assoc]
  have hfin := finite_pow ((h _ hf).insert 1) (F a).natDegree
  have key : ∀ q ∈ mcdClasses a, ∃ d g, Associates.mk d = q ∧ F a = C d * g ∧
      Associates.mk g ∈ (insert 1 {q : Associates R[X] |
        ∃ p, Irreducible p ∧ p ∣ F a ∧ Associates.mk p = q}) ^ (F a).natDegree := by
    rintro q ⟨d, ⟨e, he, hy⟩, rfl⟩
    have hm := hmul d e he
    refine ⟨d, F e, rfl, hm, ?_⟩
    have hdv : F e ∣ F a := hm ▸ dvd_mul_left _ _
    refine Set.pow_subset_pow_right (Set.mem_insert _ _) (natDegree_le_of_dvd hdv hf)
      (mem_pow_natDegree (F a) hf _ (F e) rfl hdv fun c hc => hy c fun i => ?_)
    rw [← hF e i]
    exact (C_dvd_iff_dvd_coeff _ _).1 hc i
  choose! d g h1 h2 h3 using key
  refine Set.Finite.of_injOn (f := fun q => Associates.mk (g q)) (fun q hq => h3 q hq) ?_ hfin
  intro q hq q' hq' hqq
  obtain ⟨v, hv⟩ := Associates.mk_eq_mk_iff_associated.1 hqq
  have e1 := h2 q hq
  have e2 := h2 q' hq'
  have hg0 : g q ≠ 0 := by rintro h0; rw [h0, mul_zero] at e1; exact hf e1
  obtain ⟨c, hc, hcv⟩ := Polynomial.isUnit_iff.1 v.isUnit
  have e3 : d q = d q' * c := by
    apply C_injective
    apply mul_right_cancel₀ hg0
    rw [← e1, e2, ← hv, ← hcv, C_mul]; ring
  rw [← h1 q hq, ← h1 q' hq', Associates.mk_eq_mk_iff_associated]
  rw [e3]; exact associated_mul_unit_left _ _ hc

end IDFD
