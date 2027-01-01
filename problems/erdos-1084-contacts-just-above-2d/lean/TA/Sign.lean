/- Section 7 of contact-theorem.md, the sign lemma: many sign vectors with pairwise orthogonality. -/
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Finset

namespace TA

/-- `j` pairwise orthogonal sign vectors of length `N`. -/
def Signs (j N : ℕ) : Prop :=
  ∃ f : Fin j → Fin N → ℤ, (∀ a k, f a k = 1 ∨ f a k = -1) ∧
    ∀ a b, a ≠ b → ∑ k, f a k * f b k = 0

lemma Signs.of {ι κ : Type*} [Fintype κ] {j N : ℕ} (f : ι → κ → ℤ)
    (hs : ∀ a k, f a k = 1 ∨ f a k = -1) (ho : ∀ a b, a ≠ b → ∑ k, f a k * f b k = 0)
    (g : Fin j ↪ ι) (h : Fintype.card κ = N) : Signs j N := by
  let e := Fintype.equivFinOfCardEq h
  refine ⟨fun a k => f (g a) (e.symm k), fun a k => hs _ _, fun a b hab => ?_⟩
  rw [Equiv.sum_comp e.symm (fun k => f (g a) k * f (g b) k)]
  exact ho _ _ (g.injective.ne hab)

lemma Signs.mono {j j' N : ℕ} (h : j ≤ j') (H : Signs j' N) : Signs j N := by
  obtain ⟨f, hs, ho⟩ := H
  exact Signs.of f hs ho (Fin.castLEEmb h) (Fintype.card_fin N)

lemma Signs.add {j N M : ℕ} (H : Signs j N) (H' : Signs j M) : Signs j (N + M) := by
  obtain ⟨f, hs, ho⟩ := H
  obtain ⟨f', hs', ho'⟩ := H'
  refine Signs.of (ι := Fin j) (κ := Fin N ⊕ Fin M) (fun a => Sum.elim (f a) (f' a)) ?_ ?_
    (Function.Embedding.refl _) (by simp)
  · rintro a (k | k)
    · exact hs a k
    · exact hs' a k
  · intro a b hab
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [ho a b hab, ho' a b hab, add_zero]

lemma Signs.zero (j : ℕ) : Signs j 0 :=
  ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, fun _ _ _ => by simp⟩

lemma Signs.mul {j N : ℕ} (H : Signs j N) (u : ℕ) : Signs j (u * N) := by
  induction u with
  | zero => rw [zero_mul]; exact Signs.zero j
  | succ u ih => rw [Nat.succ_mul]; exact ih.add H

lemma sylvester (i : ℕ) : Signs (2 ^ i) (2 ^ i) := by
  induction i with
  | zero =>
    exact ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, fun a b hab => (hab (by ext; omega)).elim⟩
  | succ i ih =>
    obtain ⟨f, hs, ho⟩ := ih
    have hc : Fintype.card (Fin (2 ^ i) ⊕ Fin (2 ^ i)) = 2 ^ (i + 1) := by
      rw [Fintype.card_sum, Fintype.card_fin, pow_succ]; ring
    refine Signs.of (ι := Fin (2 ^ i) ⊕ Fin (2 ^ i)) (κ := Fin (2 ^ i) ⊕ Fin (2 ^ i))
      (fun a => match a with
        | .inl a => Sum.elim (f a) (f a)
        | .inr a => Sum.elim (f a) (fun k => - f a k)) ?_ ?_
      (Fintype.equivFinOfCardEq hc).symm.toEmbedding hc
    · rintro (a | a) (k | k)
      · exact hs a k
      · exact hs a k
      · exact hs a k
      · rcases hs a k with h | h <;> simp [h]
    · rintro (a | a) (b | b) hab <;> rw [Fintype.sum_sum_type] <;>
        simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
      · rw [ho a b fun h => hab (by rw [h]), add_zero]
      · exact add_neg_cancel _
      · exact add_neg_cancel _
      · rw [ho a b fun h => hab (by rw [h]), add_zero]

section Paley

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma ringChar_ne_two (hK : Fintype.card K % 4 = 3) : ringChar K ≠ 2 := by
  intro h
  have := FiniteField.even_card_iff_char_two.1 h
  omega

lemma chi_neg_one (hK : Fintype.card K % 4 = 3) : quadraticChar K (-1) = -1 := by
  rw [quadraticChar_neg_one (ringChar_ne_two hK), ZMod.χ₄_nat_three_mod_four hK]

lemma chi_sum (hK : Fintype.card K % 4 = 3) {x x' : K} (h : x ≠ x') :
    ∑ y, quadraticChar K (x - y) * quadraticChar K (x' - y) = -1 := by
  have hδ : x - x' ≠ 0 := sub_ne_zero.2 h
  have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one (ringChar_ne_two hK))
  rw [(quadraticChar_isQuadratic K).inv, chi_neg_one hK, neg_neg, jacobiSum] at hJ
  have e : ∀ y, quadraticChar K (x - y) * quadraticChar K (x' - y) =
      -(quadraticChar K ((x - y) / (x - x')) * quadraticChar K (1 - (x - y) / (x - x'))) := by
    intro y
    have h1 : x - y = (x - x') * ((x - y) / (x - x')) := by field_simp
    have h2 : x' - y = (x - x') * (-1 * (1 - (x - y) / (x - x'))) := by field_simp; ring
    have h3 := quadraticChar_sq_one hδ
    conv_lhs => rw [h1, h2]
    rw [map_mul, map_mul, map_mul, chi_neg_one hK]
    linear_combination (-(quadraticChar K ((x - y) / (x - x')) *
      quadraticChar K (1 - (x - y) / (x - x')))) * h3
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_neg_distrib]
  have := Equiv.sum_comp ((Equiv.subLeft x).trans (Equiv.divRight₀ (x - x') hδ))
    (fun t => quadraticChar K t * quadraticChar K (1 - t))
  have h4 : ∑ y, quadraticChar K ((x - y) / (x - x')) * quadraticChar K (1 - (x - y) / (x - x')) = 1 :=
    this.trans hJ
  rw [h4]

/-- Paley's matrix of order `|K| + 1`. -/
lemma paley (hK : Fintype.card K % 4 = 3) : Signs (Fintype.card K + 1) (Fintype.card K + 1) := by
  have hc : Fintype.card (Option K) = Fintype.card K + 1 := Fintype.card_option
  have hsum : ∀ x : K, ∑ y, quadraticChar K (x - y) = 0 := fun x =>
    (Equiv.sum_comp (Equiv.subLeft x) (fun t => quadraticChar K t)).trans
      (quadraticChar_sum_zero (ringChar_ne_two hK))
  have hdel : ∀ x : K, ∑ y, (if x = y then (1 : ℤ) else 0) = 1 := fun x => by simp
  refine Signs.of (ι := Option K) (κ := Option K)
    (fun a b => match a, b with
      | none, _ => 1
      | some _, none => 1
      | some x, some y => quadraticChar K (x - y) - if x = y then 1 else 0) ?_ ?_
    (Fintype.equivFinOfCardEq hc).symm.toEmbedding hc
  · rintro (_ | x) (_ | y)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · by_cases h : x = y
      · subst h; right; simp
      · simp only [if_neg h, sub_zero]
        exact quadraticChar_dichotomy (sub_ne_zero.2 h)
  · rintro (_ | x) (_ | x') hab <;> rw [Fintype.sum_option]
    · exact (hab rfl).elim
    · simp only [one_mul, Finset.sum_sub_distrib, hsum, hdel]; norm_num
    · simp only [mul_one, Finset.sum_sub_distrib, hsum, hdel]; norm_num
    · have h : x ≠ x' := fun h => hab (by rw [h])
      have e : ∀ y, (quadraticChar K (x - y) - if x = y then 1 else 0) *
          (quadraticChar K (x' - y) - if x' = y then 1 else 0) =
          quadraticChar K (x - y) * quadraticChar K (x' - y)
          - (if x' = y then quadraticChar K (x - y) else 0)
          - (if x = y then quadraticChar K (x' - y) else 0) := by
        intro y
        by_cases h1 : x = y
        · by_cases h2 : x' = y
          · exact (h (h1.trans h2.symm)).elim
          · simp [h1, h2]
        · by_cases h2 : x' = y <;> simp [h1, h2]
      have h5 : quadraticChar K (x' - x) = - quadraticChar K (x - x') := by
        rw [← neg_sub x x', neg_eq_neg_one_mul, map_mul, chi_neg_one hK, neg_one_mul]
      simp only [e, Finset.sum_sub_distrib, chi_sum hK h, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, h5]
      ring

end Paley

lemma pow3_mod (e : ℕ) : 3 ^ (2 * e + 1) % 8 = 3 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have : 3 ^ (2 * (e + 1) + 1) = 9 * 3 ^ (2 * e + 1) := by ring
    omega

lemma paley_pow (e : ℕ) : Signs (3 ^ (2 * e + 1) + 1) (3 ^ (2 * e + 1) + 1) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fintype (GaloisField 3 (2 * e + 1)) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 3 (2 * e + 1)) = 3 ^ (2 * e + 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 _ (by omega)]
  have := paley (K := GaloisField 3 (2 * e + 1)) (by rw [hc]; have := pow3_mod e; omega)
  rwa [hc] at this

/-- **Sign lemma.** The pairwise Hamming distance is `2H`, half of the length `4H`. -/
theorem sign_lemma {j H : ℕ} (hj : 4 ≤ j) (hH : 9 * j ^ 2 ≤ 8 * H) : Signs j (4 * H) := by
  classical
  obtain ⟨i, hi1, hi2⟩ : ∃ i, j ≤ 4 * 2 ^ i ∧ 4 * 2 ^ i < 2 * j := by
    have hex : ∃ i, j ≤ 4 * 2 ^ i := ⟨j, by have := Nat.lt_two_pow_self (n := j); omega⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | i
    · simp; omega
    · have := Nat.find_min hex (m := i) (by omega)
      rw [pow_succ]; omega
  obtain ⟨e, he1, he2⟩ : ∃ e, j ≤ 3 ^ (2 * e + 1) + 1 ∧ 3 ^ (2 * e + 1) + 1 ≤ 9 * j := by
    have hex : ∃ e, j ≤ 3 ^ (2 * e + 1) + 1 := ⟨j, by
      have := Nat.lt_pow_self (n := 2 * j + 1) (a := 3) (by norm_num); omega⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | e
    · simp; omega
    · have h1 := Nat.find_min hex (m := e) (by omega)
      have : 3 ^ (2 * (e + 1) + 1) = 9 * 3 ^ (2 * e + 1) := by ring
      omega
  have hm := pow3_mod e
  obtain ⟨b, hb⟩ : ∃ b, 3 ^ (2 * e + 1) + 1 = 4 * b := ⟨(3 ^ (2 * e + 1) + 1) / 4, by omega⟩
  have hbo : Odd b := Nat.odd_iff.2 (by omega)
  have hP := (paley_pow e).mono he1
  have hS := (sylvester (i + 2)).mono (j := j) (by rw [pow_add]; omega)
  rw [hb] at hP he2
  have h2i : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
  rw [h2i] at hS
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ i := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have hcop : Nat.Coprime b a := by
    rw [ha]; exact (Nat.Coprime.pow_left i (Nat.coprime_two_left.2 hbo)).symm
  rw [← ha] at hS hi2
  obtain ⟨t, ht, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime H hcop hapos.ne'
  have hle : b * t ≤ H := by
    have h1 : b * t ≤ b * a := Nat.mul_le_mul_left _ ht.le
    have h2 : (4 * a) * (4 * b) ≤ (2 * j) * (9 * j) := Nat.mul_le_mul hi2.le he2
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u, H = b * t + a * u :=
    ⟨(H - b * t) / a, by
      have : a ∣ H - b * t := (Nat.modEq_iff_dvd' hle).1 hmod
      rw [Nat.mul_div_cancel' this]; omega⟩
  have := (hS.mul u).add (hP.mul t)
  have e1 : u * (4 * a) + t * (4 * b) = 4 * H := by rw [hu]; ring
  rwa [e1] at this

end TA

#print axioms TA.sign_lemma
