import CCExt.Counting

/-! # Section 4: descent -/

open Finset

namespace CCExt

universe u

section finite
variable {V : Type u} [MetricSpace V] [Fintype V]

/-- The last stage of the descent, as a finite inequality. -/
lemma stop {D : Finset ℝ} (hD : ∀ a b : V, a ≠ b → dist a b ∈ D) {K m q ε d : ℝ}
    (hK : (D.card : ℝ) ≤ K) (hK1 : 1 ≤ K) (hm0 : 0 < m) (hm : ((lines V).ncard : ℝ) ≤ m)
    (hq0 : 0 < q) (hq : q ^ 2 = 9 * m) (hkq : 2 * K + 2 ≤ q) (hd : 0 < d) {X : Finset V}
    (hX : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * d) (hε : 0 < ε) (hε1 : 64 * K * ε ≤ 1)
    (hX16 : (16 : ℝ) ≤ X.card)
    (hlow : ∀ e ∈ D, e < d → ((pairsAt X e).card : ℝ) ≤ ε * X.card ^ 2)
    (hhigh : 4 * q * m ≤ ε * X.card ^ 2) :
    (X.card : ℝ) ^ 4 ≤ 4000000 * K * ε * m ^ 4 := by
  classical
  set x : ℝ := (X.card : ℝ) with hx
  have hx0 : 0 < x := by linarith
  have hMB : ∀ l, 0 < l → d ≤ l → ∀ Z ⊆ X, MatchBound Z l q := by
    intro l hl hdl Z hZ
    refine cor4 hD hm hq0.le hq (by linarith) hl fun a ha b hb => ?_
    have := hX a (hZ ha) b (hZ hb); linarith
  -- every distance other than `d` is rare
  have hrare : ∀ e ∈ D, e ≠ d → ((pairsAt X e).card : ℝ) ≤ ε * x ^ 2 := by
    intro e he hed
    rcases lt_or_gt_of_ne hed with h | h
    · exact hlow e he h
    · exact (cor5 hd h hX (hMB e (hd.trans h) h.le X subset_rfl) hq0.le hm).trans hhigh
  -- the total number of exceptional incidences
  let S : Finset ((_ : V) × V) := X.sigma fun c => bad X d c
  have hS : (S.card : ℝ) ≤ K * (ε * x ^ 2) := by
    have h1 : (S.card : ℝ) ≤ D.card * (ε * x ^ 2) := by
      apply card_le_real (f := fun y => dist y.2 y.1)
      · intro y hy
        exact hD _ _ (mem_bad.1 (mem_sigma.1 hy).2).2.1
      · intro e he
        rcases (S.filter fun y => dist y.2 y.1 = e).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
        · rw [h0]; simp; positivity
        · obtain ⟨y1, y2⟩ := mem_filter.1 hy
          have hed : e ≠ d := y2 ▸ (mem_bad.1 (mem_sigma.1 y1).2).2.2
          refine le_trans ?_ (hrare e he hed)
          have : (S.filter fun y => dist y.2 y.1 = e).card ≤ (pairsAt X e).card := by
            apply card_le_card_of_injOn (fun y => (y.2, y.1))
            · intro w hw
              obtain ⟨w1, w2⟩ := mem_filter.1 hw
              obtain ⟨w3, w4⟩ := mem_sigma.1 w1
              exact mem_pairsAt.2 ⟨(mem_bad.1 w4).1, w3, w2⟩
            · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h; rfl
          exact_mod_cast this
    exact h1.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  set z : ℝ := 4 * K * ε * x with hzdef
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ x / 16 := by nlinarith
  let Z := X.filter fun c => z < (bad X d c).card
  have hZ : (Z.card : ℝ) ≤ x / 4 := by
    have h1 : (Z.card : ℝ) * z ≤ S.card := by
      rw [card_sigma]; push_cast
      calc (Z.card : ℝ) * z = ∑ c ∈ Z, z := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ Z, ((bad X d c).card : ℝ) := sum_le_sum fun c hc => (mem_filter.1 hc).2.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => Nat.cast_nonneg _
    have h2 : (Z.card : ℝ) * z ≤ x / 4 * z := by
      calc _ ≤ K * (ε * x ^ 2) := h1.trans hS
        _ = x / 4 * z := by rw [hzdef]; ring
    exact le_of_mul_le_mul_right h2 hz0
  let Y := X \ Z
  have hYX : Y ⊆ X := sdiff_subset
  set N : ℝ := (Y.card : ℝ) with hNdef
  have hN : 3 * x / 4 ≤ N := by
    have h1 : X.card ≤ Y.card + Z.card := by
      rw [← card_sdiff_add_card_eq_card (filter_subset _ _ : Z ⊆ X)]
    have h1 : x ≤ N + Z.card := by rw [hx, hNdef]; exact_mod_cast h1
    linarith
  have hN0 : 0 < N := by linarith
  have hmq : 0 < 16 * m * q := by positivity
  set s : ℝ := N ^ 2 / (16 * m * q) with hs
  have hsm : 16 * m * q * s = N ^ 2 := by rw [hs]; field_simp
  have hNx : 9 / 16 * x ^ 2 ≤ N ^ 2 := by nlinarith
  have hs4 : 4 ≤ s := by
    rw [hs, le_div_iff₀ hmq]
    have : 64 * ε ≤ 1 := by nlinarith
    have : 64 * ε * x ^ 2 ≤ 1 * x ^ 2 := by gcongr
    nlinarith
  have h6 := lemma6 (Y := Y) (d := d) (q := q) (m := m) (s := s) (z := z) hd
    (fun a ha b hb => hX a (hYX ha) b (hYX hb)) (hMB d hd le_rfl Y hYX) hq0 hm0 hm
    (by
      intro c hc
      obtain ⟨c1, c2⟩ := mem_sdiff.1 hc
      have c3 : ((bad X d c).card : ℝ) ≤ z := by
        by_contra h; exact c2 (mem_filter.2 ⟨c1, not_le.1 h⟩)
      have c4 : (bad Y d c).card ≤ (bad X d c).card := by
        apply card_le_card; intro w hw
        obtain ⟨w1, w2⟩ := mem_bad.1 hw
        exact mem_bad.2 ⟨hYX w1, w2⟩
      have c4 : ((bad Y d c).card : ℝ) ≤ (bad X d c).card := by exact_mod_cast c4
      linarith)
    (by rw [hNdef] at hN0; exact_mod_cast hN0) (by linarith) hs4 hsm.le
  rw [← hNdef] at h6
  have h7 : N * (3 / 8 * s ^ 2) ≤ 32 * m * z := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hN0.le) h6
    nlinarith
  -- eliminate `s` and `q`
  have h8 : N ^ 4 = 2304 * m ^ 3 * s ^ 2 := by
    calc N ^ 4 = (16 * m * q * s) ^ 2 := by rw [hsm]; ring
      _ = 256 * m ^ 2 * q ^ 2 * s ^ 2 := by ring
      _ = _ := by rw [hq]; ring
  have h9 : N ^ 5 ≤ 786432 * m ^ 4 * K * ε * x := by
    calc N ^ 5 = N * N ^ 4 := by ring
      _ = 6144 * m ^ 3 * (N * (3 / 8 * s ^ 2)) := by rw [h8]; ring
      _ ≤ 6144 * m ^ 3 * (32 * m * z) := by gcongr
      _ = _ := by rw [hzdef]; ring
  have h10 : (3 * x / 4) ^ 5 ≤ N ^ 5 := by gcongr
  have h11 : x * x ^ 4 ≤ x * (4000000 * K * ε * m ^ 4) := by
    have h12 : 0 ≤ m ^ 4 * K * ε * x := by positivity
    nlinarith
  exact le_of_mul_le_mul_left h11 hx0

/-- A frequent distance gives a large sphere. -/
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

end finite

/-- All "for large `n`" facts used at one stage. -/
lemma asymp {K γ t c : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ) (ht : γ ≤ t) (ht' : t ≤ 1 / 180)
    (hc : 0 < c) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ (n : ℝ) ∧ 2 * K + 2 ≤ 3 * (n : ℝ) ^ ((1 + γ) / 2) ∧
      64 * K * (n : ℝ) ^ (-(8 * t)) ≤ 1 ∧
      ∀ x : ℝ, c * (n : ℝ) ^ (1 - t + γ) ≤ x → 16 ≤ x ∧
        4 * (3 * (n : ℝ) ^ ((1 + γ) / 2)) * (n : ℝ) ^ (1 + γ) ≤ (n : ℝ) ^ (-(8 * t)) * x ^ 2 ∧
        4000000 * K * (n : ℝ) ^ (-(8 * t)) * ((n : ℝ) ^ (1 + γ)) ^ 4 < x ^ 4 := by
  set A : ℝ := 64 * K + 16 / c + 12 / c ^ 2 + (4000000 * K + 1) / c ^ 4 with hA
  have hev := ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  have hA' : A ≤ (n : ℝ) ^ γ := hn₁ n ((le_max_left _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have p1 : 0 ≤ 16 / c := by positivity
  have p2 : 0 ≤ 12 / c ^ 2 := by positivity
  have p3 : 0 ≤ (4000000 * K + 1) / c ^ 4 := by positivity
  have big : ∀ e, γ ≤ e → A ≤ (n : ℝ) ^ e := fun e he =>
    hA'.trans (Real.rpow_le_rpow_of_exponent_le hn1 he)
  refine ⟨hn1, ?_, ?_, ?_⟩
  · have := big ((1 + γ) / 2) (by linarith)
    linarith
  · rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    have := big (8 * t) (by linarith)
    linarith
  · intro x hx
    have hy0 : 0 < c * (n : ℝ) ^ (1 - t + γ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have h1 := big (1 - t + γ) (by linarith)
      have h2 : 16 / c ≤ (n : ℝ) ^ (1 - t + γ) := by linarith
      rw [div_le_iff₀ hc] at h2
      linarith
    · have h1 := big (1 / 2 - 10 * t + γ / 2) (by linarith)
      have h2 : 12 / c ^ 2 ≤ (n : ℝ) ^ (1 / 2 - 10 * t + γ / 2) := by linarith
      rw [div_le_iff₀ (by positivity)] at h2
      have e1 : (n : ℝ) ^ (-(8 * t)) * (c * (n : ℝ) ^ (1 - t + γ)) ^ 2 =
          ((n : ℝ) ^ (1 / 2 - 10 * t + γ / 2) * c ^ 2) *
            ((n : ℝ) ^ ((1 + γ) / 2) * (n : ℝ) ^ (1 + γ)) := by
        have : (n : ℝ) ^ (-(8 * t)) * ((n : ℝ) ^ (1 - t + γ) * (n : ℝ) ^ (1 - t + γ)) =
            (n : ℝ) ^ (1 / 2 - 10 * t + γ / 2) *
              ((n : ℝ) ^ ((1 + γ) / 2) * (n : ℝ) ^ (1 + γ)) := by
          simp only [← Real.rpow_add hn0]; congr 1; ring
        linear_combination c ^ 2 * this
      calc _ = 12 * ((n : ℝ) ^ ((1 + γ) / 2) * (n : ℝ) ^ (1 + γ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := e1.symm
        _ ≤ _ := by gcongr
    · have h1 := big (4 * t) (by linarith)
      have h2 : (4000000 * K + 1) / c ^ 4 ≤ (n : ℝ) ^ (4 * t) := by linarith
      rw [div_le_iff₀ (by positivity)] at h2
      have e1 : (c * (n : ℝ) ^ (1 - t + γ)) ^ 4 =
          ((n : ℝ) ^ (4 * t) * c ^ 4) * ((n : ℝ) ^ (-(8 * t)) * ((n : ℝ) ^ (1 + γ)) ^ 4) := by
        have : ((n : ℝ) ^ (1 - t + γ)) ^ 4 =
            (n : ℝ) ^ (4 * t) * ((n : ℝ) ^ (-(8 * t)) * ((n : ℝ) ^ (1 + γ)) ^ 4) := by
          simp only [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
          congr 1; push_cast; ring
        linear_combination c ^ 4 * this
      have h3 : 0 < (n : ℝ) ^ (-(8 * t)) * ((n : ℝ) ^ (1 + γ)) ^ 4 := by positivity
      calc _ = 4000000 * K * ((n : ℝ) ^ (-(8 * t)) * ((n : ℝ) ^ (1 + γ)) ^ 4) := by ring
        _ < ((n : ℝ) ^ (4 * t) * c ^ 4) * ((n : ℝ) ^ (-(8 * t)) * ((n : ℝ) ^ (1 + γ)) ^ 4) :=
            mul_lt_mul_of_pos_right (by linarith) h3
        _ = _ := e1.symm
        _ ≤ _ := by gcongr

lemma q_sq {n : ℝ} (hn : 0 ≤ n) (γ : ℝ) :
    (3 * n ^ ((1 + γ) / 2)) ^ 2 = 9 * n ^ (1 + γ) := by
  have h : (n ^ ((1 + γ) / 2)) ^ 2 = n ^ (1 + γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; congr 1; push_cast; ring
  rw [mul_pow, h]; norm_num

/-- The descent. `j` bounds the number of distances below `d`. -/
lemma descent {K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ) (j : ℕ) :
    ∀ t c : ℝ, γ ≤ t → 9 ^ j * t ≤ 1 / 180 → 0 < c →
    ∃ n₀ : ℕ, ∀ (V : Type u) [MetricSpace V] [Fintype V], n₀ ≤ Fintype.card V →
      ∀ D : Finset ℝ, (D.card : ℝ) ≤ K → (∀ e ∈ D, 0 < e) →
      (∀ a b : V, a ≠ b → dist a b ∈ D) →
      ((lines V).ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 + γ) →
      ∀ (X : Finset V) (d : ℝ), 0 < d → (∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * d) →
        (D.filter (· < d)).card ≤ j →
        c * (Fintype.card V : ℝ) ^ (1 - t + γ) ≤ X.card → False := by
  induction j with
  | zero =>
    intro t c ht ht' hc
    obtain ⟨n₀, h₀⟩ := asymp hK hγ ht (by simpa using ht') hc
    refine ⟨n₀, ?_⟩
    intro V _ _ hn D hDK hDpos hD hlines X d hd hX hj hXc
    obtain ⟨a1, a2, a3, a4⟩ := h₀ _ hn
    obtain ⟨a5, a6, a7⟩ := a4 _ hXc
    have hn0 : (0 : ℝ) < Fintype.card V := by linarith
    have hj : D.filter (· < d) = ∅ := card_eq_zero.1 (Nat.le_zero.1 hj)
    refine absurd (stop hD hDK hK (by positivity) hlines (by positivity) ?_ a2 hd hX
      (by positivity) a3 a5 ?_ a6) (not_le.2 a7)
    · exact q_sq hn0.le γ
    · intro e he hed
      have : e ∈ D.filter (· < d) := mem_filter.2 ⟨he, hed⟩
      rw [hj] at this; simp at this
  | succ j ih =>
    intro t c ht ht' hc
    have h9 : (1 : ℝ) ≤ 9 ^ j := one_le_pow₀ (by norm_num)
    have ht0 : 0 < t := hγ.trans_le ht
    have ht1 : 9 ^ j * (9 * t) ≤ 1 / 180 := by rw [pow_succ] at ht'; linarith
    obtain ⟨n₀, h₀⟩ := asymp hK hγ ht (by nlinarith) hc
    obtain ⟨n₁, h₁⟩ := ih (9 * t) c (by linarith) ht1 hc
    refine ⟨max n₀ n₁, ?_⟩
    intro V _ _ hn D hDK hDpos hD hlines X d hd hX hj hXc
    obtain ⟨a1, a2, a3, a4⟩ := h₀ _ ((le_max_left _ _).trans hn)
    obtain ⟨a5, a6, a7⟩ := a4 _ hXc
    have hn0 : (0 : ℝ) < Fintype.card V := by linarith
    by_cases hex : ∃ e ∈ D, e < d ∧
        (Fintype.card V : ℝ) ^ (-(8 * t)) * (X.card : ℝ) ^ 2 < (pairsAt X e).card
    · obtain ⟨e, he, hed, hbig⟩ := hex
      have hXne : X.Nonempty := by
        rw [nonempty_iff_ne_empty]; rintro rfl; simp at a5; linarith
      obtain ⟨X', _, hX', hc'⟩ := sphere hXne hbig.le
      refine h₁ V ((le_max_right _ _).trans hn) D hDK hDpos hD hlines X' e (hDpos e he) hX' ?_ ?_
      · have hss : D.filter (· < e) ⊂ D.filter (· < d) := by
          rw [ssubset_iff_of_subset]
          · exact ⟨e, mem_filter.2 ⟨he, hed⟩, by simp⟩
          · intro w hw
            obtain ⟨w1, w2⟩ := mem_filter.1 hw
            exact mem_filter.2 ⟨w1, lt_trans w2 hed⟩
        have := card_lt_card hss
        omega
      · refine le_trans ?_ hc'
        have e1 : c * (Fintype.card V : ℝ) ^ (1 - 9 * t + γ) =
            (Fintype.card V : ℝ) ^ (-(8 * t)) * (c * (Fintype.card V : ℝ) ^ (1 - t + γ)) := by
          have : (Fintype.card V : ℝ) ^ (1 - 9 * t + γ) =
              (Fintype.card V : ℝ) ^ (-(8 * t)) * (Fintype.card V : ℝ) ^ (1 - t + γ) := by
            rw [← Real.rpow_add hn0]; congr 1; ring
          rw [this]; ring
        rw [e1]
        gcongr
    · push Not at hex
      refine absurd (stop hD hDK hK (by positivity) hlines (by positivity) ?_ a2 hd hX
        (by positivity) a3 a5 hex a6) (not_le.2 a7)
      exact q_sq hn0.le γ

end CCExt
