import SwitchQ.Scales

/-! # Bookkeeping of the nested schedule -/

open Finset

namespace SwitchQ

variable {n : ℕ}

/-- The two halves of an Euler split. -/
noncomputable def half (c : ℕ) (U : E n → ℕ) : E n → ℕ :=
  if c = 0 then (halve_matrix U).choose else fun e => U e - (halve_matrix U).choose e

lemma half_add (U : E n → ℕ) (e) : half 0 U e + half 1 U e = U e := by
  have := (halve_matrix U).choose_spec.1 e
  simp only [half, if_true, one_ne_zero, if_false]; omega

lemma half_deg (c : ℕ) (U : E n → ℕ) (v) : 2 * deg (half c U) v ≤ deg U v + 1 := by
  unfold half; split_ifs
  · exact (halve_matrix U).choose_spec.2.1 v
  · exact (halve_matrix U).choose_spec.2.2 v

section
variable (m : ℕ) (nw : ℕ → ℕ → E n → ℕ)

/-- What the previous block brought. -/
def prv (j k : ℕ) : E n → ℕ := if k = 0 then 0 else nw j (k - 1)

/-- `UU i k`: what is sent during the `k`-th block of level `m - i`. -/
noncomputable def UU : ℕ → ℕ → E n → ℕ
  | 0, k => prv nw m k
  | i + 1, k => fun e => half (k % 2) (UU i (k / 2)) e + prv nw (m - (i + 1)) k e

/-- What is held for later blocks at the start of base block `τ`. -/
noncomputable def WW : ℕ → ℕ → E n → ℕ
  | 0, _ => 0
  | i + 1, τ => fun e => WW i τ e +
      if τ / 2 ^ (m - (i + 1)) % 2 = 0 then half 1 (UU m nw i (τ / 2 ^ (m - i))) e else 0

lemma div_pow_succ (τ a : ℕ) : τ / 2 ^ (a + 1) = τ / 2 ^ a / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

lemma dvd_succ_iff (τ a : ℕ) : 2 ^ (a + 1) ∣ τ + 1 ↔ 2 ^ a ∣ τ + 1 ∧ τ / 2 ^ a % 2 = 1 := by
  constructor
  · intro h
    have h1 : 2 ^ a ∣ τ + 1 := (pow_dvd_pow 2 (Nat.le_succ a)).trans h
    refine ⟨h1, ?_⟩
    obtain ⟨c, hc⟩ := h
    have h2 := Nat.succ_div (a := τ) (b := 2 ^ a)
    rw [if_pos h1] at h2
    have h3 : (τ + 1) / 2 ^ a = 2 * c := by
      rw [hc, pow_succ, mul_assoc]; exact Nat.mul_div_cancel_left _ (by positivity)
    have : τ.succ / 2 ^ a = 2 * c := h3
    omega
  · rintro ⟨h1, h2⟩
    have h3 := Nat.succ_div (a := τ) (b := 2 ^ a)
    rw [if_pos h1] at h3
    have h4 : (τ + 1) = 2 ^ a * ((τ + 1) / 2 ^ a) := (Nat.mul_div_cancel' h1).symm
    have h5 : (τ + 1) / 2 ^ a = 2 * (τ / 2 ^ a / 2 + 1) := by
      have : (τ + 1) / 2 ^ a = τ / 2 ^ a + 1 := h3
      omega
    rw [h4, h5, pow_succ]; exact ⟨τ / 2 ^ a / 2 + 1, by ring⟩

lemma succ_div_pow (τ a : ℕ) : (τ + 1) / 2 ^ a = τ / 2 ^ a + if 2 ^ a ∣ τ + 1 then 1 else 0 :=
  Nat.succ_div (a := τ) (b := 2 ^ a)

/-- Conservation of selected packets. -/
lemma WW_step (i : ℕ) (hi : i ≤ m) (τ : ℕ) (e : E n) :
    WW m nw i (τ + 1) e + UU m nw i ((τ + 1) / 2 ^ (m - i)) e = WW m nw i τ e +
      if 2 ^ (m - i) ∣ τ + 1 then ∑ j ∈ Icc (m - i) m, if 2 ^ j ∣ τ + 1 then nw j (τ / 2 ^ j) e else 0
      else UU m nw i (τ / 2 ^ (m - i)) e := by
  induction i with
  | zero =>
    simp only [WW, UU, Nat.sub_zero, Icc_self, sum_singleton, succ_div_pow]
    split_ifs with h
    · simp [prv]
    · simp
  | succ i ih =>
    have ih := ih (by omega)
    obtain ⟨a, ha, ha'⟩ : ∃ a, m - (i + 1) = a ∧ m - i = a + 1 := ⟨m - (i+1), rfl, by omega⟩
    simp only [WW, UU, ha]
    rw [ha'] at ih ⊢
    by_cases h : 2 ^ a ∣ τ + 1
    · have e1 := succ_div_pow τ a
      rw [if_pos h] at e1
      by_cases ho : τ / 2 ^ a % 2 = 1
      · have h2 := (dvd_succ_iff τ a).2 ⟨h, ho⟩
        rw [if_pos h2] at ih
        have e2 : ((τ + 1) / 2 ^ a) % 2 = 0 := by omega
        have e3 : (τ + 1) / 2 ^ a / 2 = (τ + 1) / 2 ^ (a + 1) := (div_pow_succ _ _).symm
        have e4 : ¬ τ / 2 ^ a % 2 = 0 := by omega
        rw [e2, e3, if_pos rfl, if_neg e4, if_pos h]
        have e5 := half_add (UU m nw i ((τ + 1) / 2 ^ (a + 1))) e
        have e6 : prv nw a ((τ + 1) / 2 ^ a) e = nw a (τ / 2 ^ a) e := by rw [e1]; simp [prv]
        rw [e6]
        have e7 : ∑ j ∈ Icc a m, (if 2 ^ j ∣ τ + 1 then nw j (τ / 2 ^ j) e else 0) =
            nw a (τ / 2 ^ a) e + ∑ j ∈ Icc (a + 1) m, if 2 ^ j ∣ τ + 1 then nw j (τ / 2 ^ j) e else 0 := by
          rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : a ≤ m), sum_insert (by simp), if_pos h]
        rw [e7]; omega
      · have h2 : ¬ 2 ^ (a + 1) ∣ τ + 1 := fun hh => ho ((dvd_succ_iff τ a).1 hh).2
        rw [if_neg h2] at ih
        have e2 : ((τ + 1) / 2 ^ a) % 2 = 1 := by omega
        have e8 : (τ + 1) / 2 ^ (a + 1) = τ / 2 ^ (a + 1) := by rw [succ_div_pow, if_neg h2]; rfl
        have e3 : (τ + 1) / 2 ^ a / 2 = τ / 2 ^ (a + 1) := by rw [← div_pow_succ, e8]
        have e4 : τ / 2 ^ a % 2 = 0 := by omega
        rw [e2, e3, if_neg one_ne_zero, if_pos e4, if_pos h]
        rw [e8] at ih
        have e6 : prv nw a ((τ + 1) / 2 ^ a) e = nw a (τ / 2 ^ a) e := by rw [e1]; simp [prv]
        rw [e6]
        have e7 : ∑ j ∈ Icc a m, (if 2 ^ j ∣ τ + 1 then nw j (τ / 2 ^ j) e else 0) =
            nw a (τ / 2 ^ a) e := by
          rw [sum_eq_single a]
          · rw [if_pos h]
          · intro j hj hne
            rw [if_neg]
            intro hh; exact h2 ((pow_dvd_pow 2 (by have := mem_Icc.1 hj; omega)).trans hh)
          · intro hh; exact absurd (mem_Icc.2 ⟨le_rfl, by omega⟩) hh
        rw [e7]; omega
    · have h2 : ¬ 2 ^ (a + 1) ∣ τ + 1 := fun hh => h ((dvd_succ_iff τ a).1 hh).1
      rw [if_neg h2] at ih
      have e8 : (τ + 1) / 2 ^ (a + 1) = τ / 2 ^ (a + 1) := by rw [succ_div_pow, if_neg h2]; rfl
      have e9 : (τ + 1) / 2 ^ a = τ / 2 ^ a := by rw [succ_div_pow, if_neg h]; rfl
      rw [e8] at ih ⊢
      rw [e9, if_neg h]
      omega

lemma WW_le (i : ℕ) (hi : i ≤ m) (τ : ℕ) (e : E n) :
    WW m nw i τ e + UU m nw i (τ / 2 ^ (m - i)) e ≤ ∑ j ∈ Icc (m - i) m, prv nw j (τ / 2 ^ j) e := by
  induction i with
  | zero => simp [WW, UU]
  | succ i ih =>
    have ih := ih (by omega)
    obtain ⟨a, ha, ha'⟩ : ∃ a, m - (i + 1) = a ∧ m - i = a + 1 := ⟨m - (i+1), rfl, by omega⟩
    simp only [WW, UU, ha]
    rw [ha'] at ih ⊢
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : a ≤ m), sum_insert (by simp), ← div_pow_succ]
    have := half_add (UU m nw i (τ / 2 ^ (a + 1))) e
    rcases Nat.mod_two_eq_zero_or_one (τ / 2 ^ a) with h | h
    · rw [h, if_pos rfl]; omega
    · rw [h, if_neg one_ne_zero]; omega

/-- The degrees of what is sent telescope. -/
lemma UU_deg (F f : ℕ → Fin n ⊕ Fin n → ℕ) (hF0 : ∀ v, F 0 v = 0 ∧ f 0 v = 0)
    (hF : ∀ j < m, ∀ v, F (j + 1) v = 2 * F j v + f (j + 1) v)
    (hnw : ∀ j ≤ m, ∀ k v, deg (nw j k) v ≤ f j v) (i : ℕ) (hi : i ≤ m) (k : ℕ) (v) :
    ((deg (UU m nw i k) v : ℕ) : ℝ) + F (m - i) v ≤ F m v / 2 ^ i + 1 + f (m - i) v := by
  have hprv : ∀ j ≤ m, ∀ k, deg (prv nw j k) v ≤ f j v := by
    intro j hj k; unfold prv; split_ifs
    · rw [deg_eq]; simp
    · exact hnw j hj _ v
  induction i generalizing k with
  | zero =>
    have : ((deg (prv nw m k) v : ℕ) : ℝ) ≤ f m v := by exact_mod_cast hprv m le_rfl k
    simp only [UU, Nat.sub_zero, pow_zero, div_one]; linarith
  | succ i ih =>
    have ih := ih (by omega) (k / 2)
    obtain ⟨a, ha, ha'⟩ : ∃ a, m - (i + 1) = a ∧ m - i = a + 1 := ⟨m - (i+1), rfl, by omega⟩
    have h1 : deg (UU m nw (i + 1) k) v = deg (half (k % 2) (UU m nw i (k / 2))) v + deg (prv nw a k) v := by
      rw [← deg_add]; simp only [UU, ha]
    have h2 : (2:ℝ) * (deg (half (k % 2) (UU m nw i (k / 2))) v : ℕ) ≤ (deg (UU m nw i (k / 2)) v : ℕ) + 1 := by
      exact_mod_cast half_deg (k % 2) (UU m nw i (k / 2)) v
    have h3 : ((deg (prv nw a k) v : ℕ) : ℝ) ≤ f a v := by exact_mod_cast hprv a (by omega) k
    rw [ha'] at ih
    rw [hF a (by omega)] at ih
    rw [h1, ha]
    push_cast at ih ⊢
    have h4 : (F m v : ℝ) / 2 ^ (i + 1) = F m v / 2 ^ i / 2 := by rw [pow_succ, div_mul_eq_div_div]
    rw [h4]; linarith

end

/-! ## Packets not selected yet -/

section
variable (R sg : ℕ → ℕ → ℕ) (A : ℕ → ℕ)

/-- The unselected packets of the current block of level `J`, over its completed sub-blocks. -/
def Hr (J τ : ℕ) : ℕ := ∑ i ∈ range J, if τ / 2 ^ i % 2 = 1 then R i (τ / 2 ^ i - 1) else 0

lemma Hr_step (h0 : ∀ k, R 0 k = A k) (hs0 : ∀ k, sg 0 k = 0) (J : ℕ)
    (h : ∀ i < J, ∀ k, R (i + 1) k + sg (i + 1) k = R i (2 * k) + R i (2 * k + 1)) (τ : ℕ) :
    Hr R J (τ + 1) + (∑ j ∈ range (J + 1), if 2 ^ j ∣ τ + 1 then sg j (τ / 2 ^ j) else 0) +
      (if 2 ^ J ∣ τ + 1 then R J (τ / 2 ^ J) else 0) = Hr R J τ + A τ := by
  induction J with
  | zero => simp [Hr, h0, hs0]
  | succ J ih =>
    have ih := ih fun i hi => h i (by omega)
    have hH : ∀ τ, Hr R (J + 1) τ = Hr R J τ + if τ / 2 ^ J % 2 = 1 then R J (τ / 2 ^ J - 1) else 0 :=
      fun τ => sum_range_succ _ _
    rw [hH, hH, sum_range_succ]
    by_cases hd : 2 ^ J ∣ τ + 1
    · have e1 := succ_div_pow τ J
      rw [if_pos hd] at e1 ih
      by_cases ho : τ / 2 ^ J % 2 = 1
      · have h2 := (dvd_succ_iff τ J).2 ⟨hd, ho⟩
        have e2 : ¬ ((τ + 1) / 2 ^ J) % 2 = 1 := by omega
        rw [if_neg e2, if_pos ho, if_pos h2, if_pos h2]
        have h3 := h J (by omega) (τ / 2 ^ (J + 1))
        have e3 := div_pow_succ τ J
        have e4 : 2 * (τ / 2 ^ (J + 1)) = τ / 2 ^ J - 1 := by omega
        have e5 : 2 * (τ / 2 ^ (J + 1)) + 1 = τ / 2 ^ J := by omega
        rw [e5, e4] at h3
        omega
      · have h2 : ¬ 2 ^ (J + 1) ∣ τ + 1 := fun hh => ho ((dvd_succ_iff τ J).1 hh).2
        have e2 : ((τ + 1) / 2 ^ J) % 2 = 1 := by omega
        rw [if_pos e2, if_neg ho, if_neg h2, if_neg h2, e1, Nat.add_sub_cancel]
        omega
    · have h2 : ¬ 2 ^ (J + 1) ∣ τ + 1 := fun hh => hd ((dvd_succ_iff τ J).1 hh).1
      have e9 : (τ + 1) / 2 ^ J = τ / 2 ^ J := by rw [succ_div_pow, if_neg hd]; rfl
      rw [if_neg hd] at ih
      rw [if_neg h2, if_neg h2, e9]
      omega

end
end SwitchQ
