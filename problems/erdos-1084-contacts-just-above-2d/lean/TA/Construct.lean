/- Section 7 of contact-theorem.md: configurations attaining the bounds. -/
import TA.Upper
import TA.Sign

set_option autoImplicit false

open Finset ContactSection4 ContactSection5

namespace TA

/-- Padding orthogonal sign vectors with ones. -/
lemma pad {j L N : ℕ} (h : Signs j L) (hLN : L ≤ N) :
    ∃ f : Fin j → Fin N → ℝ, (∀ a k, f a k = 1 ∨ f a k = -1) ∧
      ∀ a b, a ≠ b → ∑ k, f a k * f b k = (N : ℝ) - L := by
  obtain ⟨f, hs, ho⟩ := h
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hLN
  refine ⟨fun a => Fin.append (fun k => (f a k : ℝ)) (fun _ : Fin M => 1), fun a k => ?_,
    fun a b hab => ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
      rcases hs a k with h | h <;> rw [h] <;> simp
    · simp only [Fin.append_right]; exact Or.inl trivial
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have : ∑ k, (f a k : ℝ) * f b k = 0 := by exact_mod_cast ho a b hab
    rw [this]; simp

/-- The coordinates of the whole configuration. -/
def conf {j d : ℕ} (z : Fin j → Fin d → ℝ) : (Fin d × Bool) ⊕ Fin j → Fin d → ℝ
  | .inl v => fun k => if k = v.1 then sg v.2 else 0
  | .inr a => z a

/-- Points realising the coordinates. -/
noncomputable def pts {j d : ℕ} (z : Fin j → Fin d → ℝ) (p : (Fin d × Bool) ⊕ Fin j) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => (√2)⁻¹ * conf z p k

lemma pts_coord {j d : ℕ} (z : Fin j → Fin d → ℝ) : Coord (pts z) Sum.inl (conf z) where
  inj := Sum.inl_injective
  dist p q := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
    rw [Real.norm_eq_abs, sq_abs]
    change _ = 2 * ((√2)⁻¹ * conf z p k - (√2)⁻¹ * conf z q k) ^ 2
    rw [← mul_sub, mul_pow, h]; ring
  vert k b k' := rfl

lemma sq_vert {d : ℕ} (k : Fin d) (b : Bool) :
    sq (fun k' : Fin d => if k' = k then sg b else 0) = 1 := by
  unfold sq
  simp only [ite_pow, sg_sq]
  simp

/-- A configuration with many contacts from good added points. -/
theorem attained {j d t : ℕ} (z : Fin j → Fin d → ℝ)
    (hb : ∀ a k, 1 + 2 * |z a k| ≤ sq (z a)) (hbad : ∀ a, bad (z a) ≤ t)
    (hc : ∀ a b, a ≠ b → ∑ k, (z a k - z b k) ^ 2 = 2) :
    (∀ p q, p ≠ q → 1 ≤ ‖pts z p - pts z q‖) ∧ numNoncontacts (pts z) ≤ (j + 1) * d + j * t := by
  have hC := pts_coord z
  have hvz : ∀ v a, 2 ≤ ∑ k, (conf z (.inr a) k - conf z (.inl v) k) ^ 2 := by
    rintro ⟨k, b⟩ a
    have h1 : ∑ k', (z a k' - if k' = k then sg b else 0) ^ 2 = _ := dist_vert (z a) k b
    change 2 ≤ ∑ k', (z a k' - if k' = k then sg b else 0) ^ 2
    rw [h1]
    have h2 := hb a k
    have h3 := le_abs_self (z a k)
    have h4 := neg_abs_le (z a k)
    cases b <;> simp only [sg, if_true, Bool.false_eq_true, if_false] <;> linarith
  have two : ∀ p q, p ≠ q → 2 ≤ ∑ k, (conf z p k - conf z q k) ^ 2 := by
    rintro (v | a) (w | b) hpq
    · obtain ⟨k, b⟩ := v
      obtain ⟨k', b'⟩ := w
      have h1 := dist_vert (fun i : Fin d => if i = k then sg b else 0) k' b'
      rw [sq_vert] at h1
      change 2 ≤ ∑ i, ((if i = k then sg b else 0) - if i = k' then sg b' else 0) ^ 2
      rw [h1]
      by_cases hk : k' = k
      · subst hk
        cases b <;> cases b'
        · exact (hpq rfl).elim
        · norm_num [sg]
        · norm_num [sg]
        · exact (hpq rfl).elim
      · simp only [if_neg hk]; linarith
    · have := hvz v b
      refine this.trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring))
    · exact hvz w a
    · exact (hc a b fun h => hpq (by rw [h])).ge
  have hsep : ∀ p q, p ≠ q → 1 ≤ ‖pts z p - pts z q‖ := by
    intro p q hpq
    have h1 := two p q hpq
    rw [hC.dist] at h1
    by_contra h2
    push Not at h2
    have := norm_nonneg (pts z p - pts z q)
    nlinarith
  refine ⟨hsep, ?_⟩
  have hcount := hC.count hsep
  have hcard : ((univ.image (Sum.inl : Fin d × Bool → (Fin d × Bool) ⊕ Fin j))ᶜ).card = j :=
    hC.card_out (by simp; ring)
  have hmem : ∀ p ∈ (univ.image (Sum.inl : Fin d × Bool → (Fin d × Bool) ⊕ Fin j))ᶜ,
      ∃ a, p = Sum.inr a := by
    rintro (v | a) hp
    · exact (Finset.mem_compl.1 hp (Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩)).elim
    · exact ⟨a, rfl⟩
  have h1 : ∑ p ∈ (univ.image (Sum.inl : Fin d × Bool → (Fin d × Bool) ⊕ Fin j))ᶜ,
      (d + bad (conf z p)) ≤ j * (d + t) := by
    have := Finset.sum_le_card_nsmul _ (fun p => d + bad (conf z p)) (d + t) fun p hp => by
      obtain ⟨a, rfl⟩ := hmem p hp
      exact Nat.add_le_add_left (hbad a) d
    rwa [hcard, smul_eq_mul] at this
  have h2 : ∑ p ∈ (univ.image (Sum.inl : Fin d × Bool → (Fin d × Bool) ⊕ Fin j))ᶜ,
      ∑ q ∈ (univ.image (Sum.inl : Fin d × Bool → (Fin d × Bool) ⊕ Fin j))ᶜ,
        ind (graph (pts z)) p q = 0 := by
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨a, rfl⟩ := hmem p hp
    obtain ⟨b, rfl⟩ := hmem q hq
    refine ind_not fun hadj => ?_
    have h3 := (hC.adj_iff _ _).1 hadj
    exact h3.2 (hc a b fun h => h3.1 (by rw [h]))
  rw [h2] at hcount
  nlinarith

/-- **Odd square.** -/
theorem construct_odd {j d : ℕ} (hj : 4 ≤ j) (hd : 4096 * (j + 2) ^ 2 ≤ d) (hodd : OddSq d) :
    ∃ X : (Fin d × Bool) ⊕ Fin j → EuclideanSpace ℝ (Fin d),
      (∀ p q, p ≠ q → 1 ≤ ‖X p - X q‖) ∧ numNoncontacts X ≤ (j + 1) * d := by
  obtain ⟨m, ⟨n, hn⟩, hm⟩ := hodd
  have hnj : 32 * (j + 2) ≤ n + 1 := by
    by_contra h
    push Not at h
    have : m ≤ 64 * (j + 2) := by omega
    have := Nat.pow_le_pow_left this 2
    nlinarith
  have hS : Signs j (4 * n ^ 2) := sign_lemma hj (by nlinarith)
  have hdn : d = 4 * n ^ 2 + 4 * n := by rw [hn] at hm; nlinarith
  obtain ⟨f, hf, ho⟩ := pad hS (show 4 * n ^ 2 ≤ d by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdn' : (d : ℝ) = 4 * n ^ 2 + 4 * n := by exact_mod_cast hdn
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 / (2 * n) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hgn : 2 * n * g = 1 := by rw [hg]; field_simp
  have hf2 : ∀ a k, f a k ^ 2 = 1 := fun a k => by rcases hf a k with h | h <;> rw [h] <;> norm_num
  have hgd : g ^ 2 * d = 1 + 2 * g := by
    rw [hdn']; linear_combination (2 * n * g + 1 + 2 * g) * hgn
  have hsq : ∀ a, sq (fun k => g * f a k) = 1 + 2 * g := fun a => by
    unfold sq
    simp only [mul_pow, hf2, mul_one]
    rw [← hgd]; simp; ring
  have habs : ∀ a k, |g * f a k| = g := fun a k => by
    rcases hf a k with h | h <;> rw [h] <;> simp [abs_of_pos hg0]
  have := attained (t := 0) (fun a k => g * f a k) (fun a k => by rw [hsq, habs]) (fun a => by
      unfold bad
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ h
      exact h (by rw [hsq, habs])) (fun a b hab => by
      have h1 : ∀ k, (g * f a k - g * f b k) ^ 2 = g ^ 2 * 2 - 2 * g ^ 2 * (f a k * f b k) :=
        fun k => by linear_combination g ^ 2 * hf2 a k + g ^ 2 * hf2 b k
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ho a b hab]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (4 * n * g + 2) * hgn)
  exact ⟨_, this.1, by simpa using this.2⟩

/-- **All other dimensions.** -/
theorem construct_other {j d : ℕ} (hj : 4 ≤ j) (hd : 4096 * (j + 2) ^ 2 ≤ d) (hodd : ¬ OddSq d) :
    ∃ X : (Fin d × Bool) ⊕ Fin j → EuclideanSpace ℝ (Fin d),
      (∀ p q, p ≠ q → 1 ≤ ‖X p - X q‖) ∧ numNoncontacts X ≤ (j + 1) * d + j := by
  have hd' : (4096 : ℝ) * (j + 2) ^ 2 ≤ d := by exact_mod_cast hd
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = d + 1 :=
    ⟨√(d + 1), by positivity, Real.sq_sqrt (by positivity)⟩
  have hrj : 64 * ((j : ℝ) + 2) ≤ r := by
    by_contra h
    push Not at h
    nlinarith
  have hrd : 384 * r ≤ d + 1 := by nlinarith
  -- the Hamming distance is `2H`
  obtain ⟨H, hH1, hH2⟩ : ∃ H : ℕ, (d : ℝ) / 2 - r - 1 < 2 * H ∧ 2 * (H : ℝ) < d / 2 - r + 1 := by
    have h0 : 0 ≤ ((d : ℝ) / 2 - r + 1) / 2 := by linarith
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one (((d : ℝ) / 2 - r + 1) / 2)
    refine ⟨⌊((d : ℝ) / 2 - r + 1) / 2⌋₊, by linarith, lt_of_le_of_ne (by linarith) fun h3 => ?_⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ⌊((d : ℝ) / 2 - r + 1) / 2⌋₊ := ⟨_, rfl⟩
    rw [← hH] at h3
    have h4 : 2 * r = d + 2 - 4 * H := by linarith
    rcases r_cases hr hr0 with hirr | ⟨m, hm, hmd⟩
    · have := irr_coeff hirr (x := 2) (y := d + 2 - 4 * H) (by push_cast; exact h4)
      omega
    · refine hodd ⟨m, ?_, hmd⟩
      rw [hm] at h4
      have h5 : 2 * m + 4 * H = d + 2 := by
        have : 2 * (m : ℝ) + 4 * H = d + 2 := by linarith
        exact_mod_cast this
      by_contra hme
      obtain ⟨n, hn⟩ := Nat.not_odd_iff_even.1 hme
      have : d + 1 = 2 * (2 * n ^ 2) := by rw [hmd, hn]; ring
      omega
  have hS : Signs j (4 * H) := by
    refine sign_lemma hj ?_
    have : 9 * (j : ℝ) ^ 2 ≤ 8 * H := by nlinarith
    exact_mod_cast this
  have hjd : j ≤ d := by nlinarith
  have hLd : 4 * H ≤ d - j := by
    have : 4 * (H : ℝ) + j ≤ d := by linarith
    have : 4 * H + j ≤ d := by exact_mod_cast this
    omega
  obtain ⟨N, hN⟩ : ∃ N, N = d - j := ⟨_, rfl⟩
  rw [← hN] at hLd
  obtain ⟨f, hf, ho⟩ := pad hS hLd
  have hjN : j + N = d := by omega
  have hNr : (N : ℝ) = d - j := by rw [← hjN]; push_cast; ring
  -- parameters
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = d / 2 - 2 * H := ⟨_, rfl⟩
  have a1 : r - 1 < α := by rw [hα]; linarith
  have a2 : α < r + 1 := by rw [hα]; linarith
  have a0 : 0 < α := by linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = d / α := ⟨_, rfl⟩
  have hαβ : α * β = d := by rw [hβ]; field_simp
  have b1 : β < r + 1 := by
    rw [hβ, div_lt_iff₀ a0]; nlinarith
  have b2 : r - 1 < β := by
    rw [hβ, lt_div_iff₀ a0]; nlinarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (β + α) / 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (β - α) / 2 := ⟨_, rfl⟩
  have hqv : q - v = α := by rw [hq, hv]; ring
  have hq2 : q ^ 2 = d + v ^ 2 := by rw [hq, hv]; linear_combination hαβ
  have v1 : v < 1 := by rw [hv]; linarith
  have v2 : -1 < v := by rw [hv]; linarith
  have q1 : 1 < q := by rw [hq]; linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 / (q - 1) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact one_div_pos.2 (by linarith)
  have hgq : g * (q - 1) = 1 := by rw [hg]; exact one_div_mul_cancel (by linarith)
  -- normalised vectors
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Fin j → Fin d → ℝ,
      (∀ a, ∃ m, u a m = v ∧ ∀ k, k ≠ m → u a k = 1 ∨ u a k = -1) ∧
      (∀ a b, a ≠ b → ∑ k, u a k * u b k = 2 * v + d - 2 - 4 * H) := by
    subst hjN
    refine ⟨fun a => Fin.append (fun k => if k = a then v else 1) (f a), fun a => ?_, fun a b hab => ?_⟩
    · refine ⟨Fin.castAdd N a, by simp only [Fin.append_left, if_true], fun k => ?_⟩
      refine Fin.addCases (fun k hk => ?_) (fun k _ => ?_) k
      · have hka : k ≠ a := fun h => hk (by rw [h])
        left; simp only [Fin.append_left, if_neg hka]
      · simp only [Fin.append_right]; exact hf a k
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [ho a b hab]
      have h1 : ∀ k : Fin j, (if k = a then v else 1) * (if k = b then v else 1) =
          1 + (if k = a then v - 1 else 0) + (if k = b then v - 1 else 0) := by
        intro k
        by_cases h1 : k = a
        · by_cases h2 : k = b
          · exact (hab (h1.symm.trans h2)).elim
          · simp [h1, hab]
        · by_cases h2 : k = b <;> simp [h1, h2]
          all_goals (try simp [Ne.symm hab])
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp
      ring
  have hun : ∀ a, ∑ k, u a k ^ 2 = q ^ 2 - 1 := by
    intro a
    obtain ⟨m, hm, hk⟩ := hu1 a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hm,
      Finset.sum_congr rfl fun k hk' => show u a k ^ 2 = 1 by
        rcases hk k (Finset.ne_of_mem_erase hk') with h | h <;> rw [h] <;> norm_num]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), hq2]
    push_cast; ring
  have hsq : ∀ a, sq (fun k => g * u a k) = 1 + 2 * g := by
    intro a
    unfold sq
    simp only [mul_pow]
    rw [← Finset.mul_sum, hun]
    linear_combination (g * (q + 1) + 1) * hgq
  have hone : ∀ a k, (u a k = 1 ∨ u a k = -1) → |g * u a k| = g := by
    intro a k h
    rcases h with h | h <;> rw [h] <;> simp [abs_of_pos hg0]
  have hle : ∀ a k, |g * u a k| ≤ g := by
    intro a k
    obtain ⟨m, hm, hk⟩ := hu1 a
    by_cases h : k = m
    · rw [h, hm, abs_mul, abs_of_pos hg0]
      exact mul_le_of_le_one_right hg0.le (abs_le.2 ⟨v2.le, v1.le⟩)
    · exact (hone a k (hk k h)).le
  have := attained (t := 1) (fun a k => g * u a k)
    (fun a k => by rw [hsq]; have := hle a k; linarith)
    (fun a => by
      obtain ⟨m, hm, hk⟩ := hu1 a
      unfold bad
      refine (Finset.card_le_card (t := {m}) fun k hk' => ?_).trans (Finset.card_singleton m).le
      rw [Finset.mem_singleton]
      by_contra h
      exact (Finset.mem_filter.1 hk').2 (by rw [hsq, hone a k (hk k h)]))
    (fun a b hab => by
      have h1 : ∀ k, (g * u a k - g * u b k) ^ 2 =
          g ^ 2 * u a k ^ 2 + g ^ 2 * u b k ^ 2 - 2 * g ^ 2 * (u a k * u b k) := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hun, hun, hu2 a b hab]
      have h2 : 2 * v + d - 2 - 4 * H = 2 * q - 2 := by rw [hα] at hqv; linarith
      rw [h2]
      linear_combination 2 * (g * (q - 1) + 1) * hgq)
  exact ⟨_, this.1, by simpa using this.2⟩

end TA

#print axioms TA.construct_odd
#print axioms TA.construct_other
