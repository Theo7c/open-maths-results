/-
Copyright (c) 2026 Theo Coates. Released under Apache 2.0.
Written by an AI model (Claude Opus 5.6, Anthropic); not checked by a human mathematician.

Counting grid points, the number of slices, and the extra points of the dense sets.
-/
import DelaunaySpread.Statement

namespace DelaunaySpread

/-! ### Counting grid points in a disc -/

/-- For `j ≥ 2` the disc `a ^ 2 + b ^ 2 ≤ j` holds at least `1.687 j + 2.109` integer points. -/
lemma disc_count (j : ℕ) (hj : 2 ≤ j) : ∃ Q : Finset (ℤ × ℤ), (0, 0) ∈ Q ∧
    (∀ p ∈ Q, p.1 ^ 2 + p.2 ^ 2 ≤ (j : ℤ)) ∧ 1687 * j + 2109 ≤ 1000 * Q.card := by
  -- small cases: the count at `a` is enough for every `j` from `a` to `b`
  have small : ∀ (a b n : ℕ) (s : ℤ), 0 ≤ s →
      n ≤ ((Finset.Icc (-s) s ×ˢ Finset.Icc (-s) s).filter
        fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (a : ℤ)).card →
      1687 * b + 2109 ≤ 1000 * n → a ≤ j → j ≤ b →
      ∃ Q : Finset (ℤ × ℤ), (0, 0) ∈ Q ∧
        (∀ p ∈ Q, p.1 ^ 2 + p.2 ^ 2 ≤ (j : ℤ)) ∧ 1687 * j + 2109 ≤ 1000 * Q.card := by
    intro a b n s hs hn hb haj hjb
    refine ⟨(Finset.Icc (-s) s ×ˢ Finset.Icc (-s) s).filter
      fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 ≤ (a : ℤ), ?_, ?_, ?_⟩
    · simp [hs]
    · intro p hp
      have := (Finset.mem_filter.1 hp).2
      omega
    · omega
  rcases le_or_gt j 4 with h | h
  · exact small 2 4 9 1 (by norm_num) (by decide +kernel) (by norm_num) hj h
  rcases le_or_gt j 11 with h' | h'
  · exact small 5 11 21 2 (by norm_num) (by decide +kernel) (by norm_num) h h'
  rcases le_or_gt j 20 with h | h
  · exact small 12 20 37 3 (by norm_num) (by decide +kernel) (by norm_num) h' h
  rcases le_or_gt j 39 with h' | h'
  · exact small 20 39 69 4 (by norm_num) (by decide +kernel) (by norm_num) h.le h'
  rcases le_or_gt j 74 with h | h
  · exact small 40 74 129 6 (by norm_num) (by decide +kernel) (by norm_num) h' h
  -- large `j`: a square
  · set n := Nat.sqrt (j / 2) with hn
    have h1 : n * n ≤ j / 2 := Nat.sqrt_le _
    have h2 : j / 2 < (n + 1) * (n + 1) := Nat.lt_succ_sqrt _
    have h3 : 6 ≤ n := by
      by_contra hlt
      have : n + 1 ≤ 6 := by omega
      have := Nat.mul_le_mul this this
      omega
    refine ⟨Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, by simp, ?_, ?_⟩
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      have ha : a ^ 2 ≤ (n : ℤ) ^ 2 := sq_le_sq' hp.1.1 hp.1.2
      have hb : b ^ 2 ≤ (n : ℤ) ^ 2 := sq_le_sq' hp.2.1 hp.2.2
      have h4 : 2 * (n * n) ≤ j := by omega
      have h5 : 2 * ((n : ℤ) * n) ≤ j := by exact_mod_cast h4
      change a ^ 2 + b ^ 2 ≤ (j : ℤ)
      nlinarith
    · rw [Finset.card_product, Int.card_Icc]
      have h4 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
      rw [h4]
      have h5 : j + 1 ≤ 2 * ((n + 1) * (n + 1)) := by omega
      nlinarith

/-- The grid used in dimension 4. -/
lemma grid4 {r : ℝ} (hr : 4 ≤ r) : ∃ G : Finset (Fin 2 → ℤ), 0 ∈ G ∧
    (∀ z ∈ G, 4 * ∑ i, (z i : ℝ) ^ 2 + 1 ≤ 3 * r ^ 2 / 4) ∧ 0.3163 * r ^ 2 ≤ (G.card : ℝ) := by
  classical
  have h16 : 16 ≤ r ^ 2 := by nlinarith
  set j := ⌊(3 * r ^ 2 / 4 - 1) / 4⌋₊ with hj
  have h1 : (j : ℝ) ≤ (3 * r ^ 2 / 4 - 1) / 4 := Nat.floor_le (by linarith)
  have h2 : (3 * r ^ 2 / 4 - 1) / 4 < j + 1 := Nat.lt_floor_add_one _
  have h3 : 2 ≤ j := Nat.le_floor (by push_cast; linarith)
  obtain ⟨Q, h0, hQ, hc⟩ := disc_count j h3
  have hinj : Function.Injective fun p : ℤ × ℤ => (![p.1, p.2] : Fin 2 → ℤ) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    simp at h1 h2
    rw [h1, h2]
  refine ⟨Q.image fun p => ![p.1, p.2], ?_, ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨_, h0, ?_⟩
    ext i; fin_cases i <;> simp
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    have h4 : ((p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2 ≤ j := by exact_mod_cast hQ p hp
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [Finset.card_image_of_injective _ hinj]
    have h4 : (1687 * j + 2109 : ℝ) ≤ 1000 * Q.card := by exact_mod_cast hc
    linarith

/-- The number of slices. -/
lemma slices {r : ℝ} (hr : 4 ≤ r) : 2 ≤ ⌊r / 2⌋₊ + 1 ∧
    (∀ k < ⌊r / 2⌋₊ + 1, 2 * (k : ℝ) ≤ r) ∧ r / 2 ≤ ((⌊r / 2⌋₊ + 1 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ ⌊r / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  · intro k hk
    have h1 : (k : ℝ) ≤ ⌊r / 2⌋₊ := by exact_mod_cast Nat.lt_succ_iff.1 hk
    have h2 := Nat.floor_le (show 0 ≤ r / 2 by linarith)
    linarith
  · push_cast; exact (Nat.lt_floor_add_one _).le

lemma edges4 {r N g : ℝ} (hr : 4 ≤ r) (hN : r / 2 ≤ N) (hg : 0.3163 * r ^ 2 ≤ g) :
    0.05 * r ^ 5 ≤ N * (g * g) := by
  have h1 : (0.3163 * r ^ 2) * (0.3163 * r ^ 2) ≤ g * g :=
    mul_le_mul hg hg (by positivity) (le_trans (by positivity) hg)
  have h2 : r / 2 * ((0.3163 * r ^ 2) * (0.3163 * r ^ 2)) ≤ N * (g * g) :=
    mul_le_mul hN h1 (by positivity) (le_trans (by linarith) hN)
  have h3 : 0 < r ^ 5 := by positivity
  nlinarith

/-- Extra points: a box of the grid `2 ℤ ^ 4` outside the sphere of radius `n`. -/
lemma box (n : ℕ) (hn : 4 ≤ n) : ∃ X : Finset (Pt 4), X.card = (n + 1) ^ 4 ∧
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) ∧ (∀ x ∈ X, (n : ℝ) + 2 ≤ ‖x‖) ∧
    ∀ x ∈ X, ‖x‖ ≤ 6 * n := by
  classical
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  let I : Fin 4 → Finset ℤ := fun i => if i = 0 then Finset.Icc (n : ℤ) (2 * n) else Finset.Icc 0 n
  let f : (Fin 4 → ℤ) → Pt 4 := fun a => WithLp.toLp 2 fun i => 2 * (a i : ℝ)
  have hI0 : I 0 = Finset.Icc (n : ℤ) (2 * n) := ite_eq_left rfl
  have hI : ∀ i, i ≠ 0 → I i = Finset.Icc (0 : ℤ) n := fun i hi => ite_eq_right hi
  have hd : ∀ a b, dist (f a) (f b) ^ 2 = ∑ i, (2 * (a i : ℝ) - 2 * (b i : ℝ)) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [f, Real.dist_eq, sq_abs]
  have hnm : ∀ a, ‖f a‖ ^ 2 = ∑ i, (2 * (a i : ℝ)) ^ 2 := by
    intro a
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [f, mul_pow, sq_abs]
  have hsep : ∀ a b, a ≠ b → 2 ≤ dist (f a) (f b) := by
    intro a b hab
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [hd]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    have h1 : (1 : ℝ) ≤ ((a i : ℝ) - b i) ^ 2 := by
      have : (1 : ℤ) ≤ (a i - b i) ^ 2 := by
        have := sub_ne_zero.2 hi
        have : 0 < (a i - b i) ^ 2 := by positivity
        omega
      exact_mod_cast this
    have h2 := Finset.single_le_sum (f := fun i => (2 * (a i : ℝ) - 2 * (b i : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  have hinj : Function.Injective f := by
    intro a b h
    by_contra hab
    have := hsep a b hab
    rw [h, dist_self] at this
    linarith
  have hmem : ∀ a ∈ Fintype.piFinset I, ((n : ℝ) ≤ a 0 ∧ (a 0 : ℝ) ≤ 2 * n) ∧
      ∀ i, i ≠ 0 → (0 : ℝ) ≤ a i ∧ (a i : ℝ) ≤ n := by
    intro a ha
    have h := Fintype.mem_piFinset.1 ha
    refine ⟨?_, ?_⟩
    · have h0 := h 0
      rw [hI0, Finset.mem_Icc] at h0
      exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
    · intro i hi
      have h0 := h i
      rw [hI i hi, Finset.mem_Icc] at h0
      exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
  refine ⟨(Fintype.piFinset I).image f, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset, Fin.prod_univ_four]
    have h1 : (I 0).card = n + 1 := by rw [hI0, Int.card_Icc]; omega
    have h2 : ∀ i, i ≠ 0 → (I i).card = n + 1 := by
      intro i hi; rw [hI i hi, Int.card_Icc]; omega
    rw [h1, h2 1 (by decide), h2 2 (by decide), h2 3 (by decide)]; ring
  · intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    exact hsep a b fun h => hxy (h ▸ rfl)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnm, Fin.sum_univ_four]
    have h1 := (hmem a ha).1.1
    nlinarith [sq_nonneg (2 * (a 1 : ℝ)), sq_nonneg (2 * (a 2 : ℝ)), sq_nonneg (2 * (a 3 : ℝ))]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hnm, Fin.sum_univ_four]
    obtain ⟨⟨h1, h1'⟩, h2⟩ := hmem a ha
    have k0 : (a 0 : ℝ) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by linarith) h1' 2
    have k1 := pow_le_pow_left₀ (h2 1 (by decide)).1 (h2 1 (by decide)).2 2
    have k2 := pow_le_pow_left₀ (h2 2 (by decide)).1 (h2 2 (by decide)).2 2
    have k3 := pow_le_pow_left₀ (h2 3 (by decide)).1 (h2 3 (by decide)).2 2
    nlinarith

end DelaunaySpread
