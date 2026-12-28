import BTQ42.Defs

/-! Length bounds in a domain: they give ACCP, atomicity and maximal common divisors. -/
namespace BTQ42

variable {R : Type*} [CommRing R]

/-- Products of nonunits dividing `x` have at most `n` factors. -/
def DvdBound (x : R) (n : ℕ) : Prop := ∀ t : Multiset R, (∀ a ∈ t, ¬ IsUnit a) → t.prod ∣ x → t.card ≤ n

lemma DvdBound.bf {x : R} {n : ℕ} (h : DvdBound x n) : BFBound x n :=
  fun t ht e => h t ht (dvd_of_eq e)

lemma DvdBound.pred {x y u : R} {n : ℕ} (h : DvdBound x n) (hu : ¬ IsUnit u) (e : x = y * u) :
    ∃ k, n = k + 1 ∧ DvdBound y k := by
  have key : ∀ t : Multiset R, (∀ a ∈ t, ¬ IsUnit a) → t.prod ∣ y → t.card + 1 ≤ n := by
    intro t ht hd
    have := h (u ::ₘ t) (by simpa [hu] using ht) (by
      rw [Multiset.prod_cons, e, mul_comm]; exact mul_dvd_mul_right hd u)
    simpa using this
  have h0 := key 0 (by simp) (by simp)
  simp only [Multiset.card_zero] at h0
  exact ⟨n - 1, by omega, fun t ht hd => by have := key t ht hd; omega⟩

lemma DvdBound.accp [IsDomain R] : ∀ (n : ℕ) (x : R), DvdBound x n → ACCPElt x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x h a h0 hd
    by_cases hall : ∀ k, Associated (a k) (a 0)
    · exact ⟨0, fun k _ => hall k⟩
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      have hdk : ∀ k, a k ∣ a 0 := by
        intro k
        induction k with
        | zero => exact dvd_rfl
        | succ k ih => exact (hd k).trans ih
      obtain ⟨u, hu⟩ := hdk k
      have hu' : ¬ IsUnit u := by
        rintro ⟨v, rfl⟩; exact hk ⟨v, hu.symm⟩
      obtain ⟨j, hj, hb⟩ := DvdBound.pred (h0 ▸ h) hu' hu
      obtain ⟨N, hN⟩ := ih j (by omega) _ hb (fun i => a (k + i)) rfl fun i => hd (k + i)
      refine ⟨k + N, fun i hi => ?_⟩
      have := hN (i - k) (by omega)
      simpa [Nat.add_sub_cancel' (show k ≤ i by omega)] using this

lemma AtomicElt.mul {a b : R} (ha : AtomicElt a) (hb : AtomicElt b) : AtomicElt (a * b) := by
  have aux : ∀ {u c : R}, IsUnit u → AtomicElt c → AtomicElt (u * c) := by
    rintro u c hu (hc | ⟨t, ht, rfl⟩)
    · exact Or.inl (hu.mul hc)
    · induction t using Multiset.induction_on with
      | empty => left; simpa using hu
      | cons d t _ =>
        right
        refine ⟨(u * d) ::ₘ t, fun b hb => ?_, by simp [mul_assoc]⟩
        rcases Multiset.mem_cons.1 hb with rfl | hb
        · obtain ⟨v, rfl⟩ := hu
          exact (irreducible_units_mul v).2 (ht d (Multiset.mem_cons_self _ _))
        · exact ht b (Multiset.mem_cons_of_mem hb)
  rcases ha with ha | ⟨t, ht, rfl⟩
  · exact aux ha hb
  · rcases hb with hb | ⟨s, hs, rfl⟩
    · rw [mul_comm]; exact aux hb (Or.inr ⟨t, ht, rfl⟩)
    · refine Or.inr ⟨t + s, fun b hb => ?_, by simp⟩
      rcases Multiset.mem_add.1 hb with h | h
      exacts [ht b h, hs b h]

lemma DvdBound.atomic : ∀ (n : ℕ) (x : R), DvdBound x n → AtomicElt x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x h
    by_cases hu : IsUnit x
    · exact Or.inl hu
    by_cases hi : Irreducible x
    · exact Or.inr ⟨{x}, by simpa using hi, by simp⟩
    · rw [irreducible_iff] at hi
      push Not at hi
      obtain ⟨y, z, e, hy, hz⟩ := hi hu
      obtain ⟨j, hj, hb⟩ := h.pred hz e
      obtain ⟨k, hk, hb'⟩ := h.pred hy (e.trans (mul_comm _ _))
      rw [e]
      exact (ih j (by omega) y hb).mul (ih k (by omega) z hb')

/-- If one element of `S` is `d * k` with `k` of bounded length, a common divisor `d` extends to a maximal one. -/
lemma DvdBound.mcd [IsDomain R] (S : Finset R) (g : R) (hg : g ∈ S) (hg0 : g ≠ 0) :
    ∀ (n : ℕ) (d k : R), g = d * k → DvdBound k n → (∀ s ∈ S, d ∣ s) →
      ∃ d : R, (∀ s ∈ S, d ∣ s) ∧ ∀ d' : R, (∀ s ∈ S, d * d' ∣ s) → IsUnit d' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d k e h hd
    by_cases hall : ∀ d' : R, (∀ s ∈ S, d * d' ∣ s) → IsUnit d'
    · exact ⟨d, hd, hall⟩
    · push Not at hall
      obtain ⟨d', hd', hu⟩ := hall
      obtain ⟨k', hk'⟩ := hd' g hg
      have hd0 : d ≠ 0 := by rintro rfl; simp [e] at hg0
      have hk : k = k' * d' := by
        apply mul_left_cancel₀ hd0
        rw [← e, hk']; ring
      obtain ⟨j, hj, hb⟩ := h.pred hu hk
      exact ih j (by omega) (d * d') k' hk' hb hd'

end BTQ42
