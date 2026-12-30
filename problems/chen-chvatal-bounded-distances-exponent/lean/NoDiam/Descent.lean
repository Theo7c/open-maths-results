import CCExt.Counting

/-! # Step 1: descent with constant loss -/

open Finset

namespace NoDiam

open CCExt

universe u

/-- The loss: `h 0 = 1`, `h r = 2 * 3^(r-1)`. -/
noncomputable def h : ℕ → ℝ
  | 0 => 1
  | r + 1 => 2 * 3 ^ r

lemma h_ge_one (r : ℕ) : 1 ≤ h r := by
  cases r with
  | zero => simp [h]
  | succ r =>
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    simp only [h]; linarith

lemma h_pos (r : ℕ) : 0 < h r := lt_of_lt_of_le one_pos (h_ge_one r)

lemma h_mono_succ (k : ℕ) {r : ℕ} (hr : r ≤ k + 1) : h r ≤ h (k + 1) := by
  cases r with
  | zero => exact h_ge_one _
  | succ r =>
    simp only [h]
    have : (3 : ℝ) ^ r ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

lemma h_sum (r : ℕ) : ∑ j ∈ range r, h j ≤ h r / 2 := by
  cases r with
  | zero => simp [h]
  | succ r =>
    apply le_of_eq
    induction r with
    | zero => simp [h]
    | succ r ih => rw [sum_range_succ, ih]; simp only [h]; ring

variable {V : Type u} [MetricSpace V] [Fintype V]

/-- Ordered pairs of distinct points of `X` at distance below `d`. -/
noncomputable def low (X : Finset V) (d : ℝ) : Finset (V × V) :=
  open Classical in X.offDiag.filter fun e => dist e.1 e.2 < d

lemma mem_low {X : Finset V} {d : ℝ} {e : V × V} :
    e ∈ low X d ↔ (e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 ≠ e.2) ∧ dist e.1 e.2 < d := by
  simp [low]

/-- A sphere with at least the average number of points. (Copied from `CCExt.sphere`.) -/
lemma sphere {X : Finset V} {d ε : ℝ} (hX : X.Nonempty)
    (h : ε * (X.card : ℝ) ^ 2 ≤ (pairsAt X d).card) :
    ∃ X' : Finset V, X' ⊆ X ∧ (∀ a ∈ X', ∀ b ∈ X', dist a b ≤ 2 * d) ∧
      ε * X.card ≤ X'.card := by
  classical
  obtain ⟨b, hb, hmax⟩ := exists_max_image X
    (fun b => ((pairsAt X d).filter fun e => e.1 = b).card) hX
  have h1 := card_le_real (s := pairsAt X d) (t := X) (f := fun e => e.1)
    (c := ((pairsAt X d).filter fun e => e.1 = b).card)
    (fun e he => (mem_pairsAt.1 he).1) (fun y hy => by exact_mod_cast hmax y hy)
  have hx0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  refine ⟨X.filter fun a => dist b a = d, filter_subset _ _, ?_, ?_⟩
  · intro a ha c hc
    have := dist_triangle_left a c b
    rw [(mem_filter.1 ha).2, (mem_filter.1 hc).2] at this
    linarith
  · have h2 : ((pairsAt X d).filter fun e => e.1 = b).card ≤
        (X.filter fun a => dist b a = d).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro e he
        obtain ⟨e1, e2⟩ := mem_filter.1 he
        obtain ⟨_, e3, e4⟩ := mem_pairsAt.1 e1
        exact mem_filter.2 ⟨e3, by rw [← e2]; exact e4⟩
      · intro e he f hf hef
        exact Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm) hef
    have h2 : (((pairsAt X d).filter fun e => e.1 = b).card : ℝ) ≤
        (X.filter fun a => dist b a = d).card := by exact_mod_cast h2
    refine le_trans ?_ h2
    refine le_of_mul_le_mul_left ?_ hx0
    calc _ = ε * (X.card : ℝ) ^ 2 := by ring
      _ ≤ _ := h.trans h1

/-- Step 1. `r` is the number of distances below `d`. In the result at least half of the
ordered pairs of distinct points of `X` have distance `≥ e`. -/
lemma descent {D : Finset ℝ} (hDpos : ∀ e ∈ D, 0 < e) (hD : ∀ a b : V, a ≠ b → dist a b ∈ D)
    (r : ℕ) : ∀ (W : Finset V) (d : ℝ), W.Nonempty → 0 < d →
      (∀ a ∈ W, ∀ b ∈ W, dist a b ≤ 2 * d) → (D.filter (· < d)).card = r →
      ∃ (X : Finset V) (e : ℝ), 0 < e ∧ (∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * e) ∧
        2 * ((low X e).card : ℝ) ≤ X.card * (X.card - 1) ∧
        (W.card : ℝ) / h r - r ≤ X.card := by
  classical
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro W d hW hd hdiam hr
  have hw1 : (1 : ℝ) ≤ W.card := by exact_mod_cast hW.card_pos
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  by_cases hc : 2 * ((low W d).card : ℝ) ≤ W.card * (W.card - 1)
  · refine ⟨W, d, hd, hdiam, hc, ?_⟩
    have := div_le_self (by linarith : (0 : ℝ) ≤ W.card) (h_ge_one r)
    linarith
  push Not at hc
  set P : ℝ := W.card * (W.card - 1) with hP
  have hP0 : 0 ≤ P := mul_nonneg (by linarith) (by linarith)
  set F := D.filter (· < d) with hF
  let j : ℝ → ℕ := fun e => (D.filter (· < e)).card
  have hjlt : ∀ e ∈ F, j e < r := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    rw [← hr]
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨e, he, by simp⟩
    · intro w hw
      obtain ⟨w1, w2⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨w1, w2.trans h2⟩
  have hjmono : ∀ e ∈ F, ∀ f ∈ F, e < f → j e < j f := by
    intro e he f _ hef
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨e, mem_filter.2 ⟨(mem_filter.1 he).1, hef⟩, by simp⟩
    · intro w hw
      obtain ⟨w1, w2⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨w1, w2.trans hef⟩
  have hjinj : Set.InjOn j F := by
    intro e he f hf hef
    rcases lt_trichotomy e f with h1 | h1 | h1
    · exact absurd hef (hjmono e he f hf h1).ne
    · exact h1
    · exact absurd hef (hjmono f hf e he h1).ne'
  have hsumh : ∑ e ∈ F, h (j e) ≤ h r / 2 := by
    rw [← sum_image (f := h) hjinj]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => (h_pos i).le) (h_sum r)
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.1 hi
    exact mem_range.2 (hjlt e he)
  have hlow : ((low W d).card : ℝ) ≤ ∑ e ∈ F, ((pairsAt W e).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun e : V × V => dist e.1 e.2) (t := F)]
    · push_cast
      apply sum_le_sum
      intro e _
      have : ((low W d).filter fun x => dist x.1 x.2 = e).card ≤ (pairsAt W e).card := by
        apply card_le_card
        intro x hx
        obtain ⟨x1, x2⟩ := mem_filter.1 hx
        obtain ⟨⟨x3, x4, _⟩, _⟩ := mem_low.1 x1
        exact mem_pairsAt.2 ⟨x3, x4, x2⟩
      exact_mod_cast this
    · intro x hx
      obtain ⟨⟨_, _, x5⟩, x6⟩ := mem_low.1 hx
      exact mem_filter.2 ⟨hD _ _ x5, x6⟩
  have hex : ∃ e ∈ F, h (j e) / h r * P < (pairsAt W e).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ e ∈ F, ((pairsAt W e).card : ℝ) ≤ (∑ e ∈ F, h (j e)) / h r * P := by
      rw [sum_div, sum_mul]; exact sum_le_sum hcon
    have h2 : (∑ e ∈ F, h (j e)) / h r ≤ 1 / 2 := by
      rw [div_le_iff₀ (h_pos r)]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hP0
    linarith
  obtain ⟨e, he, hbig⟩ := hex
  have heD := (mem_filter.1 he).1
  have hw2 : (2 : ℝ) ≤ W.card := by
    have h1 : W.card ≠ 1 := by
      intro h1
      have h2 : low W d = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨⟨x3, x4, x5⟩, _⟩ := mem_low.1 hx
        exact x5 (card_le_one.1 h1.le _ x3 _ x4)
      rw [h2, card_empty] at hc
      push_cast at hc; linarith
    have h2 := hW.card_pos
    have : 2 ≤ W.card := by omega
    exact_mod_cast this
  have hw0 : (0 : ℝ) < W.card := by linarith
  obtain ⟨S, -, hSd, hSc⟩ := sphere (ε := h (j e) / h r * ((W.card - 1) / W.card)) hW (by
    refine le_of_eq_of_le ?_ hbig.le
    rw [hP]; field_simp)
  have hSc' : h (j e) / h r * (W.card - 1) ≤ S.card := by
    refine le_of_eq_of_le ?_ hSc
    field_simp
  have hSpos : (0 : ℝ) < S.card :=
    lt_of_lt_of_le (mul_pos (div_pos (h_pos _) (h_pos _)) (by linarith)) hSc'
  have hSne : S.Nonempty := card_pos.1 (by exact_mod_cast hSpos)
  obtain ⟨X, e', he', hX, hhalf, hXc⟩ := ih (j e) (hjlt e he) S e hSne (hDpos e heD) hSd rfl
  refine ⟨X, e', he', hX, hhalf, le_trans ?_ hXc⟩
  have h1 : ((W.card : ℝ) - 1) / h r ≤ S.card / h (j e) := by
    rw [le_div_iff₀ (h_pos _)]
    refine le_of_eq_of_le ?_ hSc'
    ring
  have h2 : 1 / h r ≤ 1 := by rw [div_le_one (h_pos r)]; exact h_ge_one r
  have h3 : ((j e : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hjlt e he
  rw [sub_div] at h1
  linarith

end NoDiam
