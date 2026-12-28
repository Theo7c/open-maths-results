import PTDMAXP.Exc

/-! # Lemma ND: splitting a stable set, and the greedy choice -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- `I` can be split into at most `k` parts such that for each `i ∈ 𝒰` and each part, at least `σ`
vertices of `F i` have no neighbour in that part of `I ∩ Q i`. -/
def Split (G : SimpleGraph V) (F Q : ℕ → Finset V) (I : Finset V) (σ : ℕ) (𝒰 : Finset ℕ) (k : ℕ) :
    Prop :=
  ∃ e : V → ℕ, (∀ z, e z < k) ∧ ∀ i ∈ 𝒰, ∀ p,
    σ ≤ #((F i).filter fun y => ∀ z ∈ I, z ∈ Q i → e z = p → ¬ G.Adj y z)

variable {F Q : ℕ → Finset V} {I : Finset V} {σ : ℕ}

theorem Split.good {𝒰 : Finset ℕ} {k : ℕ} (H : Split G F Q I σ 𝒰 k) :
    ∃ e : V → ℕ, (∀ z, e z < k) ∧ ∀ i ∈ 𝒰, ∀ p, ∃ good ⊆ F i, σ ≤ #good ∧
      ∀ y ∈ good, ∀ z ∈ I, z ∈ Q i → e z = p → ¬ G.Adj y z := by
  obtain ⟨e, e1, e2⟩ := H
  exact ⟨e, e1, fun i hi p => ⟨_, filter_subset _ _, e2 i hi p, fun y hy => (mem_filter.1 hy).2⟩⟩

theorem Split.mono {𝒰 𝒰' : Finset ℕ} {k k' : ℕ} (H : Split G F Q I σ 𝒰 k) (h : 𝒰' ⊆ 𝒰)
    (hk : k ≤ k') : Split G F Q I σ 𝒰' k' := by
  obtain ⟨e, e1, e2⟩ := H
  exact ⟨e, fun z => (e1 z).trans_le hk, fun i hi => e2 i (h hi)⟩

theorem Split.union {𝒰 𝒰' : Finset ℕ} {k k' : ℕ} (H : Split G F Q I σ 𝒰 k)
    (H' : Split G F Q I σ 𝒰' k') : Split G F Q I σ (𝒰 ∪ 𝒰') (k * k') := by
  obtain ⟨e, e1, e2⟩ := H
  obtain ⟨d, d1, d2⟩ := H'
  refine ⟨fun z => e z * k' + d z, fun z => ?_, fun i hi p => ?_⟩
  · have := e1 z
    have := d1 z
    calc e z * k' + d z < (e z + 1) * k' := by rw [add_mul]; omega
      _ ≤ k * k' := Nat.mul_le_mul_right _ (e1 z)
  · rcases mem_union.1 hi with hi | hi
    · refine (e2 i hi (p / k')).trans (card_le_card fun y hy => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨h1, fun z hz hzQ hp => h2 z hz hzQ ?_⟩
      change e z * k' + d z = p at hp
      rw [← hp, Nat.add_comm (e z * _), Nat.add_mul_div_right _ _ (by have := d1 z; omega),
        Nat.div_eq_of_lt (d1 z), Nat.zero_add]
    · refine (d2 i hi (p % k')).trans (card_le_card fun y hy => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨h1, fun z hz hzQ hp => h2 z hz hzQ ?_⟩
      change e z * k' + d z = p at hp
      rw [← hp, Nat.add_comm (e z * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (d1 z)]

theorem Split.empty (k : ℕ) (hk : 0 < k) : Split G F Q I σ ∅ k :=
  ⟨fun _ => 0, fun _ => hk, by simp⟩

theorem blocks (σ : ℕ) : ∀ (k : ℕ) (A : Finset V), k * σ ≤ #A →
    ∃ b : V → ℕ, ∀ p < k, σ ≤ #(A.filter fun y => b y = p) := by
  intro k
  induction k with
  | zero => exact fun _ _ => ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    intro A hA
    rw [add_mul, one_mul] at hA
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (show σ ≤ #A by omega)
    obtain ⟨b, hb⟩ := ih (A \ B) (by rw [card_sdiff_of_subset hB]; omega)
    refine ⟨fun y => if y ∈ B then k else b y, fun p hp => ?_⟩
    by_cases hpk : p = k
    · rw [← hBc]
      exact card_le_card fun y hy => mem_filter.2 ⟨hB hy, by simp [hy, hpk]⟩
    · refine (hb p (by omega)).trans (card_le_card fun y hy => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      obtain ⟨h1, h3⟩ := mem_sdiff.1 h1
      exact mem_filter.2 ⟨h1, by simp [h3, h2]⟩

theorem assign (s : ℕ) (𝒰 : Finset ℕ) (A : ℕ → Finset V)
    (hA : ∀ i ∈ 𝒰, A i ⊆ F i ∧ (s * r + 1) * σ ≤ #(A i))
    (hr : ∀ i ∈ 𝒰, ∀ z ∈ I, z ∈ Q i → #((F i).filter (G.Adj z)) ≤ r)
    (ht : ∀ z ∈ I, ∃ 𝒲 ⊆ 𝒰, #𝒲 ≤ s ∧ ∀ i ∈ 𝒰, i ∉ 𝒲 → z ∈ Q i → ∀ y ∈ A i, ¬ G.Adj z y) :
    Split G F Q I σ 𝒰 (s * r + 1) := by
  have : ∀ i, ∃ b : V → ℕ, i ∈ 𝒰 → ∀ p < s * r + 1, σ ≤ #((A i).filter fun y => b y = p) := fun i => by
    by_cases hi : i ∈ 𝒰
    · obtain ⟨b, hb⟩ := blocks σ _ (A i) (hA i hi).2; exact ⟨b, fun _ => hb⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose b hb using this
  have : ∀ z, ∃ p < s * r + 1, z ∈ I → ∀ i ∈ 𝒰, z ∈ Q i → ∀ y ∈ A i, b i y = p → ¬ G.Adj z y := by
    intro z
    by_cases hz : z ∈ I
    · obtain ⟨𝒲, h1, h2, h3⟩ := ht z hz
      let Bad := (𝒲.filter fun i => z ∈ Q i).biUnion fun i => ((F i).filter (G.Adj z)).image (b i)
      have h4 : #Bad ≤ s * r := by
        refine (card_biUnion_le_card_mul _ _ r fun i hi => ?_).trans
          (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans h2))
        obtain ⟨hi, hzi⟩ := mem_filter.1 hi
        exact card_image_le.trans (hr i (h1 hi) z hz hzi)
      obtain ⟨p, hp, hpB⟩ := exists_mem_notMem_of_card_lt_card (s := Bad) (t := range (s * r + 1))
        (by rw [card_range]; omega)
      refine ⟨p, mem_range.1 hp, fun _ i hi hzi y hy hby hadj => ?_⟩
      by_cases hiW : i ∈ 𝒲
      · exact hpB (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hiW, hzi⟩, mem_image.2
          ⟨y, mem_filter.2 ⟨(hA i hi).1 hy, hadj⟩, hby⟩⟩)
      · exact h3 i hi hiW hzi y hy hadj
    · exact ⟨0, by omega, fun h => absurd h hz⟩
  choose e he he' using this
  refine ⟨e, he, fun i hi p => ?_⟩
  by_cases hp : p < s * r + 1
  · refine (hb i hi p hp).trans (card_le_card fun y hy => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨(hA i hi).1 h1, fun z hz hzQ hez hadj =>
      he' z hz i hi hzQ y h1 (h2.trans hez.symm) hadj.symm⟩
  · refine le_trans ?_ (card_le_card (s := A i) fun y hy => mem_filter.2 ⟨(hA i hi).1 hy,
      fun z hz hzQ hez => absurd (he z) (by omega)⟩)
    refine le_trans ?_ (hA i hi).2
    exact Nat.le_mul_of_pos_left _ (by omega)

/-- Boundedly many indices. -/
theorem few (𝒰 : Finset ℕ) (hA : ∀ i ∈ 𝒰, (r + 1) * σ ≤ #(F i))
    (hr : ∀ i ∈ 𝒰, ∀ z ∈ I, z ∈ Q i → #((F i).filter (G.Adj z)) ≤ r) {N : ℕ} (hN : #𝒰 ≤ N) :
    Split G F Q I σ 𝒰 ((r + 1) ^ N) := by
  refine Split.mono (k := (r + 1) ^ #𝒰) ?_ subset_rfl (Nat.pow_le_pow_right (by omega) hN)
  clear hN
  induction 𝒰 using Finset.induction_on with
  | empty => exact Split.empty _ (by simp)
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha, pow_succ, insert_eq, union_comm]
    refine (ih (fun i hi => hA i (mem_insert_of_mem hi))
      fun i hi => hr i (mem_insert_of_mem hi)).union ?_
    have := assign (G := G) (F := F) (Q := Q) (I := I) (r := r) (σ := σ) 1 {a} F (fun i hi => ?_)
      (fun i hi => ?_) fun z hz => ⟨{a}, subset_rfl, by simp, fun i hi h => absurd hi h⟩
    · rwa [one_mul] at this
    · rw [mem_singleton] at hi
      subst hi
      exact ⟨subset_rfl, by rw [one_mul]; exact hA i (mem_insert_self _ _)⟩
    · rw [mem_singleton] at hi
      subst hi
      exact hr i (mem_insert_self _ _)

/-- `z` touches `s` indices above `i`. -/
def Wit (G : SimpleGraph V) (𝒯 : Finset ℕ) (F Q H : ℕ → Finset V) (s i : ℕ) (z : V) : Prop :=
  ∃ (l : ℕ → ℕ) (w : ℕ → V), (∀ k < s, l k ∈ 𝒯 ∧ i < l k ∧ w k ∈ F (l k) \ H (l k) ∧
    G.Adj z (w k) ∧ z ∈ Q (l k)) ∧ ∀ k t, k < t → t < s → l k ≠ l t

/-- The greedy choice of the paper, in decreasing order: `𝒩` are the normal indices. -/
theorem choice (𝒯 : Finset ℕ) (F Q H : ℕ → Finset V) (I : Finset V) (s B : ℕ) (𝒰 : Finset ℕ) :
    𝒰 ⊆ 𝒯 → ∃ 𝒩 ⊆ 𝒰, ∃ A : ℕ → Finset V, (∀ i ∈ 𝒩, A i ⊆ F i \ H i ∧ B ≤ #(A i)) ∧
      (∀ z ∈ I, #(𝒩.filter fun i => z ∈ Q i ∧ ∃ y ∈ A i, G.Adj z y) ≤ s) ∧
      ∀ i ∈ 𝒰, i ∉ 𝒩 → #((F i \ H i).filter fun y =>
        ¬ ∃ z ∈ I, z ∈ Q i ∧ G.Adj z y ∧ Wit G 𝒯 F Q H s i z) < B := by
  induction 𝒰 using Finset.induction_on_min with
  | empty => exact fun _ => ⟨∅, subset_rfl, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a 𝒰 ha ih =>
    intro hs
    obtain ⟨𝒩, h1, A, h2, h3, h4⟩ := ih fun x hx => hs (mem_insert_of_mem hx)
    have ha𝒩 : a ∉ 𝒩 := fun h => lt_irrefl _ (ha a (h1 h))
    set A0 := (F a \ H a).filter fun y =>
        ¬ ∃ z ∈ I, z ∈ Q a ∧ G.Adj z y ∧ Wit G 𝒯 F Q H s a z with hA0
    by_cases hB : #A0 < B
    · refine ⟨𝒩, h1.trans (subset_insert _ _), A, h2, h3, fun i hi hi𝒩 => ?_⟩
      rcases mem_insert.1 hi with rfl | hi
      · exact hB
      · exact h4 i hi hi𝒩
    · have hup : ∀ i ∈ 𝒩, Function.update A a A0 i = A i := fun i hi =>
        Function.update_of_ne (fun h => ha𝒩 (by rw [← h]; exact hi)) _ _
      refine ⟨insert a 𝒩, insert_subset_insert _ h1, Function.update A a A0, fun i hi => ?_,
        fun z hz => ?_, fun i hi hi𝒩 => ?_⟩
      · rcases mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]; exact ⟨filter_subset _ _, by omega⟩
        · rw [hup i hi]; exact h2 i hi
      · set T := 𝒩.filter fun i => z ∈ Q i ∧ ∃ y ∈ A i, G.Adj z y with hT
        have hsub : (insert a 𝒩).filter (fun i => z ∈ Q i ∧
            ∃ y ∈ Function.update A a A0 i, G.Adj z y) ⊆ insert a T := by
          intro i hi
          obtain ⟨hi, hi'⟩ := mem_filter.1 hi
          rcases mem_insert.1 hi with rfl | hi
          · exact mem_insert_self _ _
          · rw [hup i hi] at hi'
            exact mem_insert_of_mem (mem_filter.2 ⟨hi, hi'⟩)
        by_cases hTs : #T < s
        · exact (card_le_card hsub).trans ((card_insert_le _ _).trans hTs)
        · refine (card_le_card fun i hi => ?_).trans (h3 z hz)
          rcases mem_insert.1 (hsub hi) with rfl | hi'
          · exfalso
            obtain ⟨-, hzQ, y, hy, hzy⟩ := mem_filter.1 hi
            rw [Function.update_self] at hy
            refine (mem_filter.1 hy).2 ⟨z, hz, hzQ, hzy, ?_⟩
            obtain ⟨l, l1, l2⟩ := exists_seq T s (by omega) 0
            have : ∀ k, ∃ w, k < s → w ∈ A (l k) ∧ G.Adj z w := fun k => by
              by_cases hk : k < s
              · obtain ⟨-, -, w, hw⟩ := mem_filter.1 (l1 k hk); exact ⟨w, fun _ => hw⟩
              · exact ⟨z, fun h => absurd h hk⟩
            choose w hw using this
            refine ⟨l, w, fun k hk => ?_, l2⟩
            obtain ⟨a1, a2, -⟩ := mem_filter.1 (l1 k hk)
            exact ⟨hs (mem_insert_of_mem (h1 a1)), ha _ (h1 a1), (h2 _ a1).1 (hw k hk).1,
              (hw k hk).2, a2⟩
          · exact hi'
      · rw [mem_insert, not_or] at hi𝒩
        rcases mem_insert.1 hi with rfl | hi
        · exact absurd rfl hi𝒩.1
        · exact h4 i hi hi𝒩.2

end PTDMAXP
