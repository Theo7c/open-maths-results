/-
Layer 5: the core column statement gives the plain matrix statement D(8).
-/
import Trees
import Tiling

open scoped Pointwise

namespace D8

/-! ### One column: from paths to a partner function -/

theorem count_fst (E : Multiset (ℕ × ℕ)) (i : ℕ) :
    (E.map Prod.fst).count i = (E.filter (fun e => i = e.1)).card := Multiset.count_map ..
theorem count_snd (E : Multiset (ℕ × ℕ)) (i : ℕ) :
    (E.map Prod.snd).count i = (E.filter (fun e => i = e.2)).card := Multiset.count_map ..

/-- In a tiled column every ordinary row has one partner: another row, or none (the auxiliary row). -/
theorem partner {c : ℕ} {E : Multiset (ℕ × ℕ)} (hE : Til c E) (i : ℕ) (hi : i < 8) :
    ∃ b ≤ 8, ∀ x, net E i x = if x = b then sgn c i else 0 := by
  have hn : need c i = sgn c i := by unfold need; rw [ite_eq_left hi]
  obtain ⟨h1, h2⟩ := hE i
  have hbig : ∀ b, 8 < b → need c b = 0 := fun b hb => by
    unfold need; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases sgn_cases c i with hs | hs
  · rw [hn, hs] at h1 h2
    rw [count_fst] at h1; rw [count_snd] at h2
    obtain ⟨⟨a, b⟩, he⟩ := Multiset.card_eq_one.1 (h1.trans (by norm_num))
    have h2 := Multiset.card_eq_zero.1 (h2.trans (by norm_num))
    have hmem : (a, b) ∈ E.filter (fun e => i = e.1) := by rw [he]; simp
    obtain ⟨hm, rfl⟩ : (a, b) ∈ E ∧ i = a := by simpa using hmem
    refine ⟨b, ?_, fun x => ?_⟩
    · by_contra hb
      have h3 := (hE b).2
      rw [hbig b (by omega)] at h3
      have := Multiset.count_eq_zero.1 (h3.trans (by simp))
      exact this (Multiset.mem_map.2 ⟨_, hm, rfl⟩)
    · have e1 : E.count (i, x) = if x = b then 1 else 0 := by
        rw [← Multiset.count_filter_of_pos (p := fun e : ℕ × ℕ => i = e.1) (s := E) rfl, he,
          Multiset.count_singleton]
        simp
      have e2 : E.count (x, i) = 0 := by
        rw [← Multiset.count_filter_of_pos (p := fun e : ℕ × ℕ => i = e.2) (s := E) rfl, h2]; simp
      unfold net; rw [e1, e2, hs]; split <;> simp
  · rw [hn, hs] at h1 h2
    rw [count_fst] at h1; rw [count_snd] at h2
    obtain ⟨⟨b, a⟩, he⟩ := Multiset.card_eq_one.1 (h2.trans (by norm_num))
    have h1 := Multiset.card_eq_zero.1 (h1.trans (by norm_num))
    have hmem : (b, a) ∈ E.filter (fun e => i = e.2) := by rw [he]; simp
    obtain ⟨hm, rfl⟩ : (b, a) ∈ E ∧ i = a := by simpa using hmem
    refine ⟨b, ?_, fun x => ?_⟩
    · by_contra hb
      have h3 := (hE b).1
      rw [hbig b (by omega)] at h3
      have := Multiset.count_eq_zero.1 (h3.trans (by simp))
      exact this (Multiset.mem_map.2 ⟨_, hm, rfl⟩)
    · have e1 : E.count (x, i) = if x = b then 1 else 0 := by
        rw [← Multiset.count_filter_of_pos (p := fun e : ℕ × ℕ => i = e.2) (s := E) rfl, he,
          Multiset.count_singleton]
        simp
      have e2 : E.count (i, x) = 0 := by
        rw [← Multiset.count_filter_of_pos (p := fun e : ℕ × ℕ => i = e.1) (s := E) rfl, h1]; simp
      unfold net; rw [e1, e2, hs]; split <;> simp

/-! ### The column of a matrix as a bit mask -/

def mask (u : Fin 8 → ℤ) : ℕ := Nat.ofBits fun i => decide (u i = 1)

theorem mask_sgn {u : Fin 8 → ℤ} (hu : ∀ i, u i = 1 ∨ u i = -1) (i : Fin 8) : sgn (mask u) i = u i := by
  unfold sgn mask
  rw [Nat.testBit_ofBits_lt _ _ i.2]
  rcases hu i with h | h <;> simp [h]

theorem mask_sum {u : Fin 8 → ℤ} (hu : ∀ i, u i = 1 ∨ u i = -1) :
    ∑ k ∈ Finset.range 8, sgn (mask u) k = ∑ i, u i := by
  rw [Finset.sum_range]; exact Finset.sum_congr rfl fun i _ => mask_sgn hu i

theorem mask_valid {u : Fin 8 → ℤ} (hu : ∀ i, u i = 1 ∨ u i = -1)
    (hs : ∑ i, u i = -2 ∨ ∑ i, u i = 0 ∨ ∑ i, u i = 2) : Valid (mask u) := by
  unfold Valid isValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, colSum_eq, mask_sum hu]
  refine ⟨Nat.ofBits_lt_two_pow _, ?_⟩
  tauto

/-! ### All columns together -/

/-- the choice of paths, as partner functions; `8` means "deleted" -/
theorem exists_partners (hC : Core) {n : ℕ} {M : Fin 8 → Fin n → ℤ}
    (hM : ∀ i j, M i j = 1 ∨ M i j = -1) (hr : ∀ i, ∑ j, M i j = 0)
    (hc : ∀ j, ∑ i, M i j = -2 ∨ ∑ i, M i j = 0 ∨ ∑ i, M i j = 2) :
    ∃ f : Fin n → Fin 8 → Fin 9,
      (∀ j (i b : Fin 8), f j i = b.castSucc → f j b = i.castSucc ∧ M b j = - M i j) ∧
      (∀ j i, f j i = Fin.last 8 → M i j * ∑ k, M k j = 2) ∧
      ∀ (i : Fin 8) (b : Fin 9), ∑ j, (if f j i = b then M i j else 0) = 0 := by
  classical
  let c : Fin n → ℕ := fun j => mask fun i => M i j
  have hcs : ∀ j (i : Fin 8), sgn (c j) i = M i j := fun j i => mask_sgn (fun i => hM i j) i
  have hv : ∀ j, Valid (c j) := fun j => mask_valid (fun i => hM i j) (hc j)
  have hG : Good (Finset.univ.val.map c) := by
    refine hC _ ?_ ?_
    · intro x hx; obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hx; exact hv j
    · intro i hi
      rw [Multiset.map_map]
      have : ∀ j, ((fun x => sgn x i) ∘ c) j = M ⟨i, hi⟩ j := fun j => hcs j ⟨i, hi⟩
      rw [Multiset.map_congr rfl fun j _ => this j]
      exact hr ⟨i, hi⟩
  have hG' : (0 : Net) ∈ ∑ j, nets (c j) := by
    unfold Good Nets at hG; rw [Multiset.map_map] at hG; exact hG
  obtain ⟨N, hN, hsum⟩ := (Set.mem_finsetSum _ _ _).1 hG'
  have hN' : ∀ j, ∃ E, Til (c j) E ∧ net E = N j := fun j => hN (Finset.mem_univ j)
  choose E hE hEN using hN'
  have hp : ∀ j (i : Fin 8), ∃ b : Fin 9, ∀ x : Fin 9, net (E j) i x = if x = b then M i j else 0 := by
    intro j i
    obtain ⟨b, hb, h⟩ := partner (hE j) i i.2
    refine ⟨⟨b, by omega⟩, fun x => ?_⟩
    rw [h x, hcs]; simp only [Fin.ext_iff]
  choose f hf using hp
  have hne : ∀ i j, M i j ≠ 0 := fun i j h => by rcases hM i j with h' | h' <;> rw [h'] at h <;> norm_num at h
  have anti : ∀ j a b, net (E j) a b = - net (E j) b a := by intro j a b; unfold net; ring
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j i b hib
    have h1 := hf j i b.castSucc
    rw [ite_eq_left hib.symm] at h1
    have h2 := hf j b i.castSucc
    have h3 := anti j (i : ℕ) (b : ℕ)
    simp only [Fin.val_castSucc] at h1 h2
    rw [h1, h2] at h3
    by_cases h : i.castSucc = f j b
    · rw [ite_eq_left h] at h3; exact ⟨h.symm, by rw [h3, neg_neg]⟩
    · rw [ite_eq_right h, neg_zero] at h3; exact absurd h3 (hne i j)
  · intro j i hi
    have h1 := hf j i (Fin.last 8)
    rw [ite_eq_left hi.symm] at h1
    simp only [Fin.val_last] at h1
    have h8 := hE j 8
    have hneed : need (c j) 8 = - ∑ k, M k j := by
      unfold need; rw [ite_eq_right (by norm_num), ite_eq_left rfl, mask_sum fun i => hM i j]
    rw [hneed] at h8
    unfold net at h1
    rcases hM i j with h | h
    · rw [h] at h1 ⊢
      have hm : ((i : ℕ), 8) ∈ E j := Multiset.count_pos.1 (by omega)
      have : 0 < ((E j).map Prod.snd).count 8 :=
        Multiset.count_pos.2 (Multiset.mem_map.2 ⟨_, hm, rfl⟩)
      rw [h8.2] at this
      rcases hc j with h' | h' | h' <;> rw [h'] at this ⊢ <;> simp at this ⊢
    · rw [h] at h1 ⊢
      have hm : (8, (i : ℕ)) ∈ E j := Multiset.count_pos.1 (by omega)
      have : 0 < ((E j).map Prod.fst).count 8 :=
        Multiset.count_pos.2 (Multiset.mem_map.2 ⟨_, hm, rfl⟩)
      rw [h8.1] at this
      rcases hc j with h' | h' | h' <;> rw [h'] at this ⊢ <;> simp at this ⊢
  · intro i b
    have h1 := congrFun (congrFun hsum i) b
    rw [Finset.sum_apply, Finset.sum_apply] at h1
    rw [show (0 : Net) i b = 0 from rfl] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [← hEN, hf]; simp only [eq_comm]

/-- **Layer 5.** -/
theorem statementD8_of_core (hC : Core) : StatementD8 := by
  classical
  intro n M hM hr hc
  obtain ⟨f, h1, h2, h3⟩ := exists_partners hC hM hr hc
  let X : Finset (Fin 8 × Fin n) := Finset.univ.filter fun p => f p.2 p.1 = Fin.last 8
  have hX : ∀ p, p ∈ X ↔ f p.2 p.1 = Fin.last 8 := fun p => by simp [X]
  refine ⟨X, fun p hp => h2 _ _ ((hX p).1 hp), ?_, ?_, ?_⟩
  · -- number of deletions in a column
    intro j
    have hcard : (X.filter fun p => p.2 = j).card = (Finset.univ.filter fun i => f j i = Fin.last 8).card := by
      symm
      refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
      · intro i hi; simpa [X] using hi
      · intro a _ b _ h; exact (Prod.mk.inj h).1
      · rintro ⟨i, j'⟩ hp
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨hp, rfl⟩ := hp
        exact ⟨i, by simpa using hp, rfl⟩
    rw [hcard]
    let D := Finset.univ.filter fun i => f j i = Fin.last 8
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => f j i = Fin.last 8) (fun i => M i j)
    have hrest : ∑ i ∈ Finset.univ.filter (fun i => ¬ f j i = Fin.last 8), M i j = 0 := by
      have hcs : ∀ i, f j i ≠ Fin.last 8 → ∃ b : Fin 8, f j i = b.castSucc := fun i hi =>
        ⟨(f j i).castPred hi, by simp⟩
      refine Finset.sum_involution (fun i hi => (f j i).castPred (Finset.mem_filter.1 hi).2) ?_ ?_ ?_ ?_
      · intro i hi
        have := (h1 j i _ (Fin.castSucc_castPred (f j i) (Finset.mem_filter.1 hi).2).symm).2
        rw [this]; ring
      · intro i hi hne heq
        have := (h1 j i _ (Fin.castSucc_castPred (f j i) (Finset.mem_filter.1 hi).2).symm).2
        rw [heq] at this; omega
      · intro i hi
        have := (h1 j i _ (Fin.castSucc_castPred (f j i) (Finset.mem_filter.1 hi).2).symm).1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [this]; exact (Fin.castSucc_lt_last i).ne
      · intro i hi
        have := (h1 j i _ (Fin.castSucc_castPred (f j i) (Finset.mem_filter.1 hi).2).symm).1
        simp only [this, Fin.castPred_castSucc]
    rw [hrest, add_zero] at hsplit
    have hterm : ∀ i ∈ D, M i j * ∑ k, M k j = 2 := fun i hi => h2 j i (Finset.mem_filter.1 hi).2
    have hmul : (∑ k, M k j) * ∑ k, M k j = 2 * (D.card : ℤ) := by
      have e : (∑ i ∈ D, M i j) * ∑ k, M k j = 2 * (D.card : ℤ) := by
        rw [Finset.sum_mul, Finset.sum_congr rfl hterm]; simp [mul_comm]
      rwa [show ∑ i ∈ D, M i j = ∑ k, M k j from hsplit] at e
    change ((D.card : ℕ) : ℤ) = _
    generalize ((D.card : ℕ) : ℤ) = k at hmul ⊢
    rcases hc j with h | h | h <;> rw [h] at hmul ⊢
    · obtain rfl : k = 2 := by linarith
      norm_num
    · obtain rfl : k = 0 := by linarith
      norm_num
    · obtain rfl : k = 2 := by linarith
      norm_num
  · -- each row loses as many + as -
    intro i
    have h := h3 i (Fin.last 8)
    rw [← Finset.sum_filter] at h
    rw [← h]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp', rfl⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hX p).1 hp'⟩
    · intro p hp q hq hpq
      have e1 := (Finset.mem_filter.1 hp).2
      have e2 := (Finset.mem_filter.1 hq).2
      exact Prod.ext (e1.trans e2.symm) hpq
    · intro j hj
      exact ⟨(i, j), Finset.mem_filter.2 ⟨(hX _).2 (Finset.mem_filter.1 hj).2, rfl⟩, rfl⟩
    · intro p hp
      rw [(Finset.mem_filter.1 hp).2]
  · -- rectangles
    have hflip : ∀ i b : Fin 8, ∃ φ : Fin n → Fin n, ∀ j, f j i = b.castSucc →
        f (φ j) i = b.castSucc ∧ φ (φ j) = j ∧ M i (φ j) = - M i j := by
      intro i b
      obtain ⟨φ, hφ⟩ := exists_flip (Finset.univ.filter fun j => f j i = b.castSucc) (fun j => M i j)
        (fun j _ => hM i j) (by rw [Finset.sum_filter]; exact h3 i b.castSucc)
      refine ⟨φ, fun j hj => ?_⟩
      obtain ⟨a1, a2, a3⟩ := hφ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
      exact ⟨(Finset.mem_filter.1 a1).2, a2, a3⟩
    choose φ hφ using hflip
    let θ : Fin 8 → Fin 8 → Fin n → Fin n := fun i b => if i ≤ b then φ i b else φ b i
    have θsymm : ∀ i b, θ i b = θ b i := by
      intro i b
      simp only [θ]
      rcases lt_trichotomy i b with h | h | h
      · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h)]
      · rw [h]
      · rw [ite_eq_left h.le, ite_eq_right (not_le.2 h)]
    have hθ : ∀ i b j, f j i = b.castSucc →
        f (θ i b j) i = b.castSucc ∧ θ i b (θ i b j) = j ∧ M i (θ i b j) = - M i j := by
      intro i b j hj
      by_cases hib : i ≤ b
      · simp only [θ, hib, ite_true]; exact hφ i b j hj
      · simp only [θ, hib, ite_false]
        obtain ⟨g1, g2⟩ := h1 j i b hj
        obtain ⟨a1, a2, a3⟩ := hφ b i j g1
        obtain ⟨g3, g4⟩ := h1 _ b i a1
        exact ⟨g3, a2, by rw [g4, a3, g2, neg_neg]⟩
    let β := {x : Fin 8 × Fin 8 × Fin n // f x.2.2 x.1 = x.2.1.castSucc}
    refine splits_of hM (β := β) (fun x => (x.1.1, x.1.2.2)) ?_
      (fun x => ⟨(x.1.2.1, x.1.1, x.1.2.2), (h1 _ _ _ x.2).1⟩)
      (fun x => ⟨(x.1.1, x.1.2.1, θ x.1.1 x.1.2.1 x.1.2.2), (hθ _ _ _ x.2).1⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, b, j⟩, hx⟩ ⟨⟨i', b', j'⟩, hy⟩ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      simp only at hx hy
      rw [hx] at hy
      obtain rfl := Fin.castSucc_injective _ hy
      rfl
    · intro x; rfl
    · intro x
      apply Subtype.ext
      simp only [(hθ _ _ _ x.2).2.1]
    · intro x
      apply Subtype.ext
      simp only [θsymm x.1.1 x.1.2.1]
    · intro x; rfl
    · intro x; exact (h1 _ _ _ x.2).2
    · intro x; rfl
    · intro x; exact (hθ _ _ _ x.2).2.2
    · rintro ⟨i, j⟩
      rw [Finset.mem_compl, hX]
      constructor
      · intro h
        exact ⟨⟨(i, (f j i).castPred h, j), by simp⟩, rfl⟩
      · rintro ⟨⟨⟨i', b, j'⟩, hx⟩, h⟩
        simp only [Prod.mk.injEq] at h hx
        obtain ⟨rfl, rfl⟩ := h
        rw [hx]; exact (Fin.castSucc_lt_last b).ne

/-- an accepted certificate proves D(8) -/
theorem statementD8_of_checkAll {C : Cert} (h : checkAll C = true) : StatementD8 :=
  statementD8_of_core (core_of_checkAll h)

end D8
#print axioms D8.statementD8_of_checkAll
