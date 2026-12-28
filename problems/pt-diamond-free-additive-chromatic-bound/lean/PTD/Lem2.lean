import PTD.Lem1

/-! # Paper Lemma 2: deleting three neighbourhoods -/

namespace PTD
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {N : ℕ}

/-- `x y` is a `K`-small edge. -/
def Small (G : SimpleGraph V) (N : ℕ) (K : Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ L, IsLine G L ∧ x ∈ L ∧ y ∈ L ∧ #(L ∩ K) < N

theorem Small.symm {K : Finset V} {x y : V} (h : Small G N K x y) : Small G N K y x := by
  obtain ⟨h, L, hL, a, b, c⟩ := h
  exact ⟨h.symm, L, hL, b, a, c⟩

/-- Ordered `K`-small edges inside `Y`. -/
noncomputable def EE (G : SimpleGraph V) (N : ℕ) (K Y : Finset V) : Finset (V × V) :=
  (Y ×ˢ Y).filter fun e => Small G N K e.1 e.2

theorem peel_edges (hG : DF G) {m : ℕ} {K : Finset V} (Y : Finset V) (hYK : Y ⊆ K)
    (hY : Peel G m Y) : #(EE G N K Y) ≤ 2 * (m + N) * #Y := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
  by_cases hn : Y.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hn; subst hn; simp [EE]
  obtain ⟨v, hv, L, hL, hvL, hcard⟩ := hY Y Subset.rfl hn
  have h1 := ih (Y.erase v) (erase_ssubset hv) ((erase_subset _ _).trans hYK)
    (hY.mono (erase_subset _ _) le_rfl)
  have h2 : #(Y.filter fun w => Small G N K v w) ≤ m + N := by
    have a : (Y.filter fun w => Small G N K v w) ⊆
        (Y.filter fun w => G.Adj v w ∧ w ∉ L) ∪ (Y.filter fun w => Small G N K v w ∧ w ∈ L) := by
      intro w hw
      obtain ⟨x, y⟩ := mem_filter.1 hw
      by_cases h : w ∈ L
      · exact mem_union_right _ (mem_filter.2 ⟨x, y, h⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨x, y.1, h⟩)
    have b : #(Y.filter fun w => Small G N K v w ∧ w ∈ L) ≤ N := by
      by_cases h : (Y.filter fun w => Small G N K v w ∧ w ∈ L).Nonempty
      · obtain ⟨w, hw⟩ := h
        obtain ⟨-, ⟨hvw, M, hM, hvM, hwM, hc⟩, hwL⟩ := mem_filter.1 hw
        obtain rfl := F2 hG hL hM hvw.ne hvL hwL hvM hwM
        refine (card_le_card fun u hu => ?_).trans hc.le
        obtain ⟨x, -, y⟩ := mem_filter.1 hu
        exact mem_inter.2 ⟨y, hYK x⟩
      · rw [not_nonempty_iff_eq_empty] at h; simp [h]
    exact (card_le_card a).trans ((card_union_le _ _).trans (by omega))
  have h3 : EE G N K Y ⊆ EE G N K (Y.erase v) ∪
      ((Y.filter fun w => Small G N K v w).image (fun w => (v, w)) ∪
        (Y.filter fun w => Small G N K v w).image (fun w => (w, v))) := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨h, hs⟩ := mem_filter.1 hxy
    obtain ⟨hx, hy⟩ := mem_product.1 h
    dsimp only at hs hx hy
    by_cases hxv : x = v
    · subst hxv
      exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hs⟩, rfl⟩))
    by_cases hyv : y = v
    · subst hyv
      exact mem_union_right _ (mem_union_right _
        (mem_image.2 ⟨x, mem_filter.2 ⟨hx, hs.symm⟩, rfl⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨mem_erase.2 ⟨hxv, hx⟩,
        mem_erase.2 ⟨hyv, hy⟩⟩, hs⟩)
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have h5 := card_image_le (s := Y.filter fun w => Small G N K v w) (f := fun w => (v, w))
  have h6 := card_image_le (s := Y.filter fun w => Small G N K v w) (f := fun w => (w, v))
  have h7 := card_erase_add_one hv
  calc #(EE G N K Y) ≤ 2 * (m + N) * #(Y.erase v) + 2 * (m + N) := by omega
    _ = 2 * (m + N) * #Y := by rw [← h7]; ring

/-- Unpack lowness of `C \ N(p)` as labels on `C`. -/
theorem strip {m k : ℕ} {C : Finset V} {p : V} (h : Low G N m k (del G C p)) :
    ∃ g : V → ℕ, (∀ v ∈ C, g v ≤ k) ∧ (∀ i, Sparse G N (C.filter fun v => g v = i + 1)) ∧
      Peel G m (C.filter fun v => ¬ G.Adj p v ∧ g v = 0) := by
  obtain ⟨f, f1, f2, f3⟩ := h
  refine ⟨fun v => if G.Adj p v then 0 else f v, ?_, ?_, ?_⟩
  · intro v hv
    by_cases h : G.Adj p v
    · simp [h]
    · simpa [h] using f1 v (mem_filter.2 ⟨hv, h⟩)
  · intro i
    refine (f3 i).mono fun v hv => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    by_cases h : G.Adj p v
    · simp [h] at h2
    · simp only [h, ite_false] at h2
      exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h⟩, h2⟩
  · refine f2.mono (fun v hv => ?_) le_rfl
    obtain ⟨h1, h, h2⟩ := mem_filter.1 hv
    simp only [h, ite_false] at h2
    exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h⟩, h2⟩

/-- Removing the common neighbours of two vertices costs one in each coordinate. -/
theorem Low.add_common [Fintype V] (hG : DF G) (hN : 2 ≤ N) {m k : ℕ} {X : Finset V} {p q : V}
    (hpq : p ≠ q) (h : Low G N m k (X.filter fun v => ¬ (G.Adj p v ∧ G.Adj q v))) :
    Low G N (m + 1) (k + 1) X := by
  rw [filter_not] at h
  rcases F3 hG hN hpq (X.filter fun v => G.Adj p v ∧ G.Adj q v)
    (fun v hv => (mem_filter.1 hv).2) with h' | ⟨L, hL, hW⟩
  · exact (Low.add_one (by omega) h' h).mono Subset.rfl (by omega) le_rfl
  · exact (Low.add_line hG hL hW h).mono Subset.rfl le_rfl (by omega)

/-- Two vertices, each in at most one of three sets, both avoid one of the sets. -/
theorem two_of_three {a b c a' b' c' : Prop} (h : ¬ (a ∧ b) ∧ ¬ (a ∧ c) ∧ ¬ (b ∧ c))
    (h' : ¬ (a' ∧ b') ∧ ¬ (a' ∧ c') ∧ ¬ (b' ∧ c')) :
    (¬ a ∧ ¬ a') ∨ (¬ b ∧ ¬ b') ∨ (¬ c ∧ ¬ c') := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases a' <;> by_cases b' <;> simp_all

/-- **Paper Lemma 2**, `t = r + 2`. -/
theorem lemma2 [Fintype V] (hG : DF G) {r : ℕ} (hpath : ∀ p, ¬ IndPath G p (r + 2))
    (hN : N = (r + 2) * 2 ^ (r + 2)) {m k : ℕ} {C : Finset V} {p₁ p₂ p₃ : V}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (h1 : Low G N m k (del G C p₁)) (h2 : Low G N m k (del G C p₂))
    (h3 : Low G N m k (del G C p₃)) :
    Low G N (6 * (r + 1) * (m + N) + 3) (3 * k + 4) C := by
  have hN2 : 2 ≤ N := by
    have : 1 ≤ 2 ^ (r + 2) := Nat.one_le_two_pow
    rw [hN]; nlinarith
  obtain ⟨g₁, a1, b1, c1⟩ := strip h1
  obtain ⟨g₂, a2, b2, c2⟩ := strip h2
  obtain ⟨g₃, a3, b3, c3⟩ := strip h3
  by_contra hcon
  set m' := 6 * (r + 1) * (m + N) with hm'
  let C1 := C.filter fun v => g₁ v = 0
  let C2 := C1.filter fun v => g₂ v = 0
  let C3 := C2.filter fun v => g₃ v = 0
  have s1 : C1 ⊆ C := filter_subset _ _
  have s2 : C2 ⊆ C := (filter_subset _ _).trans s1
  have hC3 : ¬ Low G N (m' + 3) 4 C3 := fun h => hcon (by
    have e2 := Low.add_sparse (X := C2) g₃ (fun v hv => a3 v (s2 hv))
      (fun i => (b3 i).mono (filter_subset_filter _ s2)) h
    have e1 := Low.add_sparse (X := C1) g₂ (fun v hv => a2 v (s1 hv))
      (fun i => (b2 i).mono (filter_subset_filter _ s1)) e2
    exact (Low.add_sparse (X := C) g₁ a1 b1 e1).mono Subset.rfl le_rfl (by omega))
  let C4 := C3.filter fun v => ¬ (G.Adj p₁ v ∧ G.Adj p₂ v)
  let C5 := C4.filter fun v => ¬ (G.Adj p₁ v ∧ G.Adj p₃ v)
  let C6 := C5.filter fun v => ¬ (G.Adj p₂ v ∧ G.Adj p₃ v)
  have hC6 : ¬ Low G N m' 1 C6 := fun h => hC3
    (Low.add_common hG hN2 h12 (Low.add_common hG hN2 h13 (Low.add_common hG hN2 h23 h)))
  obtain ⟨K, hK, hKn, hcore⟩ := core (by omega) m' C6 hC6
  have hmem : ∀ v ∈ K, v ∈ C ∧ g₁ v = 0 ∧ g₂ v = 0 ∧ g₃ v = 0 ∧ ¬ (G.Adj p₁ v ∧ G.Adj p₂ v) ∧
      ¬ (G.Adj p₁ v ∧ G.Adj p₃ v) ∧ ¬ (G.Adj p₂ v ∧ G.Adj p₃ v) := by
    intro v hv
    have := hK hv
    simp only [C6, C5, C4, C3, C2, C1, mem_filter] at this
    obtain ⟨⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩, x7⟩ := this
    exact ⟨x1, x2, x3, x4, x5, x6, x7⟩
  -- upper bound
  have up : ∀ (p : V) (g : V → ℕ), (∀ v ∈ K, g v = 0) →
      Peel G m (C.filter fun v => ¬ G.Adj p v ∧ g v = 0) →
      #(EE G N K (del G K p)) ≤ 2 * (m + N) * #K := by
    intro p g hg hp
    refine (peel_edges hG (del G K p) (filter_subset _ _) (hp.mono (fun v hv => ?_) le_rfl)).trans
      (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))
    obtain ⟨x, y⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨(hmem v x).1, y, hg v x⟩
  have u1 := up p₁ g₁ (fun v hv => (hmem v hv).2.1) c1
  have u2 := up p₂ g₂ (fun v hv => (hmem v hv).2.2.1) c2
  have u3 := up p₃ g₃ (fun v hv => (hmem v hv).2.2.2.1) c3
  have hsub : EE G N K K ⊆ EE G N K (del G K p₁) ∪ (EE G N K (del G K p₂) ∪
      EE G N K (del G K p₃)) := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hxy1, hs⟩ := mem_filter.1 hxy
    obtain ⟨hxK, hyK⟩ := mem_product.1 hxy1
    have mk : ∀ p, ¬ G.Adj p x ∧ ¬ G.Adj p y → (x, y) ∈ EE G N K (del G K p) := fun p h =>
      mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨hxK, h.1⟩, mem_filter.2 ⟨hyK, h.2⟩⟩, hs⟩
    rcases two_of_three (hmem x hxK).2.2.2.2 (hmem y hyK).2.2.2.2 with h | h | h
    · exact mem_union_left _ (mk _ h)
    · exact mem_union_right _ (mem_union_left _ (mk _ h))
    · exact mem_union_right _ (mem_union_right _ (mk _ h))
  have hupper : #(EE G N K K) ≤ 6 * (m + N) * #K := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    calc _ ≤ 2 * (m + N) * #K + (2 * (m + N) * #K + 2 * (m + N) * #K) := by omega
      _ = _ := by ring
  -- lower bound
  set A := K.filter fun v => ¬ TwoBig G K N v with hA
  have hKA : #K ≤ (r + 1) * #A := by
    have := lemma1 hG hpath K
    rwa [← hN] at this
  have hfib : ∀ v ∈ A, m' + 1 ≤ #((EE G N K K).filter fun e => e.1 = v) := by
    intro v hv
    obtain ⟨hvK, hv2⟩ := mem_filter.1 hv
    obtain ⟨⟨L, hL, hvL, hLb⟩, hdeg⟩ := hcore v hvK
    refine (hdeg L hL hvL).trans_le (card_le_card_of_injOn (fun w => (v, w)) ?_ ?_)
    · intro w hw
      obtain ⟨hwK, hvw, hwL⟩ := mem_filter.1 hw
      obtain ⟨M, hM, hvM, hwM⟩ := exists_line_adj hvw
      have hs : #(M ∩ K) < N := by
        by_contra h
        exact hv2 ⟨L, M, hL, hM, fun e => hwL (e ▸ hwM), hvL, hvM, hLb, not_lt.1 h⟩
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hvK, hwK⟩, hvw, M, hM, hvM, hwM, hs⟩, rfl⟩
    · intro a _ b _ h
      exact (Prod.mk.inj h).2
  have hlower : #A * (m' + 1) ≤ #(EE G N K K) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := K) (s := EE G N K K)
      (fun e he => (mem_product.1 (mem_filter.1 he).1).1)]
    refine le_trans ?_ (sum_le_sum_of_subset (filter_subset _ _ : A ⊆ K))
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hfib
  have hApos : 0 < #A := by
    have : 0 < #K := card_pos.2 hKn
    by_contra h
    have : #A = 0 := by omega
    rw [this] at hKA; omega
  have : #A * (m' + 1) ≤ #A * m' :=
    calc _ ≤ 6 * (m + N) * #K := hlower.trans hupper
      _ ≤ 6 * (m + N) * ((r + 1) * #A) := Nat.mul_le_mul_left _ hKA
      _ = #A * m' := by rw [hm']; ring
  have := Nat.le_of_mul_le_mul_left this hApos
  omega

end PTD
