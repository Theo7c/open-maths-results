import TORNIL.Blocks

/-! Characteristic 0: the assembly of paper section 4. -/

namespace TORNIL
open Module Polynomial

variable {F : Type*} [Field F]

/-- Block S on the first `2e+1` chains followed by a block with constant of the opposite sign. -/
lemma combine [CharZero F] {r : ℕ} {k : ℕ → ℕ} {e m E : ℕ} (he : 2 * e + 1 < r)
    (hm : ∀ l, l < 2 * e + 1 → k l = m + 2) (hk : ∀ l, l < r → 1 ≤ k l) (hE : 0 < E)
    (ht : ∀ c : F, Tail F r k (2 * e + 1) E c) :
    ∃ y : ℕ → W F r k, (∀ l, y l ∈ Lev F r k 1) ∧ ∃ s, 0 < s ∧ opT y ^ s = 1 := by
  obtain ⟨c, hc, s, hs, hdvd⟩ := two_blocks (F := F) ((m + 2) * (2 * e + 1)) E (by positivity) hE
  obtain ⟨yB, hB, hkill⟩ := ht (-c)
  let y : ℕ → W F r k := fun l => if l < 2 * e + 1 then yS F r k e c l else yB l
  refine ⟨y, fun l => ?_, s, hs, pow_eq_one hdvd fun l j hl hj => ?_⟩
  · simp only [y]; split_ifs
    · exact yS_mem _ _ _
    · exact hB l
  · have h2 := hkill y fun l h _ => ite_eq_right (by omega)
    by_cases h : l < 2 * e + 1
    · exact headS hc he.le hm (fun l h => ite_eq_left h)
        (h2 _ 0 le_rfl he (hk _ he)) l j h hj
    · rw [mul_smul, h2 l j (by omega) hl hj, smul_zero]

theorem core_char0 [CharZero F] {K r r1 b : ℕ} (hr : r1 < r) (hb : 2 ≤ b) (hK : b ≤ K) :
    ∃ y : ℕ → W F r (len K r1 b), (∀ l, y l ∈ Lev F r (len K r1 b) 1) ∧
      ∃ s, 0 < s ∧ opT y ^ s = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 2 := ⟨b - 2, by omega⟩
  set k := len (m + 2) r1 (n + 2) with hkdef
  have klt : ∀ l, l < r1 → k l = m + 2 := fun l h => len_lt h
  have keq : k r1 = n + 2 := len_eq _ _ _
  have kgt : ∀ l, r1 < l → k l = 1 := fun l h => len_gt h
  have hk : ∀ l, l < r → 1 ≤ k l := by
    intro l _
    rcases lt_trichotomy l r1 with h | rfl | h
    · rw [klt l h]; omega
    · rw [keq]; omega
    · rw [kgt l h]
  rcases Nat.even_or_odd' r1 with ⟨e, he | he⟩
  · rcases Nat.eq_zero_or_pos e with rfl | he0
    · -- one block B
      obtain rfl : r1 = 0 := by omega
      obtain ⟨y, hy, hkill⟩ := tailB (F := F) 1 hk hr keq (fun l h _ => kgt l h)
      refine ⟨y, hy, n + 2 + (r - 1 - 0), by omega, pow_eq_one dvd_rfl fun l j hl hj => ?_⟩
      have := hkill y (fun _ _ _ => rfl) l j (Nat.zero_le _) hl hj
      rwa [map_one] at this
    · obtain ⟨e, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
      have h0 : 2 * e + 1 < r := by omega
      have hm : ∀ l, l < 2 * e + 1 → k l = m + 2 := fun l h => klt l (by omega)
      have hm0 : k (2 * e + 1) = m + 2 := klt _ (by omega)
      have hm1 : k (2 * e + 1 + 1) = n + 2 := by rw [← keq]; congr 1; omega
      have h1 : ∀ l, 2 * e + 1 + 1 < l → l < r → k l = 1 := fun l h _ => kgt l (by omega)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases Nat.lt_or_ge (2 * e + 1 + 2) r with h3 | h3
        · exact combine h0 hm hk (by omega) fun c => tailB3 c hk h3 hm0 hm1 h1
        · have h3' : 2 * e + 1 + 2 = r := by omega
          rcases Nat.eq_zero_or_pos m with rfl | hm2
          · -- all chains have length 2 and `r` is odd: one block S
            have hS : ∀ l, l < 2 * (e + 1) + 1 → k l = 0 + 2 := by
              intro l hl
              rcases lt_or_eq_of_le (show l ≤ r1 by omega) with h | rfl
              · exact klt l h
              · exact keq
            have hr' : 2 * (e + 1) + 1 = r := by omega
            refine ⟨yS F r k (e + 1) 1, yS_mem _ _, (0 + 2) * (2 * (e + 1) + 1), by positivity,
              pow_eq_one dvd_rfl fun l j hl hj => ?_⟩
            have := headS (F := F) (y := yS F r k (e + 1) 1) (q := 1) one_ne_zero hr'.le hS
              (fun _ _ => rfl) (by rw [hr', o_out, smul_zero]) l j (by omega) hj
            rwa [mul_one, map_one] at this
          · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
            exact combine h0 hm hk (by omega) fun c => tailB2 c hk h3' hm0 hm1
      · refine combine h0 hm hk (E := n + 1 + (m + 1 - n) + (r - 1 - (2 * e + 1) + (n + 1)))
          (by omega) fun c => tailB1 c hk (by omega) (by omega) (by omega) (by omega) (by omega) h1
  · subst he
    exact combine hr klt hk (by omega) fun c => tailB c hk hr keq (fun l h _ => kgt l h)
end TORNIL
