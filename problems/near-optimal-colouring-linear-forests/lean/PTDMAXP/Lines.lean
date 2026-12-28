import PTDMAXP.Defs

/-! # Lines (maximal cliques), facts (F1)-(F3), and the criterion for an induced `mP_8` -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- A line: a maximal clique. -/
def IsLine (G : SimpleGraph V) (L : Finset V) : Prop :=
  (∀ u ∈ L, ∀ v ∈ L, u ≠ v → G.Adj u v) ∧ ∀ v ∉ L, ∃ u ∈ L, ¬ G.Adj v u

theorem exists_line [Fintype V] (Q : Finset V) (hQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) :
    ∃ L, Q ⊆ L ∧ IsLine G L := by
  let S := (univ : Finset (Finset V)).filter fun L =>
    Q ⊆ L ∧ ∀ u ∈ L, ∀ v ∈ L, u ≠ v → G.Adj u v
  obtain ⟨L, hL, hmax⟩ := S.exists_max_image card ⟨Q, by simp [S]; exact hQ⟩
  simp only [S, mem_filter, mem_univ, true_and] at hL hmax
  refine ⟨L, hL.1, hL.2, fun v hv => ?_⟩
  by_contra hno
  push Not at hno
  have := hmax (insert v L) ⟨hL.1.trans (subset_insert _ _), ?_⟩
  · rw [card_insert_of_notMem hv] at this; omega
  · intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha']; exact hno b hb'
    · rw [hb']; exact (hno a ha').symm
    · exact hL.2 a ha' b hb' hab

/-- The standing hypothesis `K_n - e`-free, with `n = r + 3`. -/
abbrev KF (G : SimpleGraph V) (r : ℕ) : Prop := IndFree (cliqueMinusEdge (r + 3)) G

theorem kme_of {x y : V} (f : ℕ → V) (hxy : x ≠ y) (h : ¬ G.Adj x y)
    (hx : ∀ i < r + 1, G.Adj x (f i)) (hy : ∀ i < r + 1, G.Adj y (f i))
    (hf : ∀ i j, i < j → j < r + 1 → G.Adj (f i) (f j)) :
    (cliqueMinusEdge (r + 3)).IsIndContained G := by
  let g : ℕ → V := fun i => if i = 0 then x else if i = 1 then y else f (i - 2)
  have hlt : ∀ i j, i < j → j < r + 3 → (G.Adj (g i) (g j) ↔ ¬ (i = 0 ∧ j = 1)) ∧ g i ≠ g j := by
    intro i j hij hj
    have j0 : j ≠ 0 := by omega
    by_cases i0 : i = 0
    · by_cases j1 : j = 1
      · simp [g, i0, j1, h, hxy]
      · have := hx (j - 2) (by omega)
        simp [g, i0, j0, j1, this, this.ne]
    · have j1 : j ≠ 1 := by omega
      by_cases i1 : i = 1
      · have := hy (j - 2) (by omega)
        simp [g, i1, j0, j1, this, this.ne]
      · have := hf (i - 2) (j - 2) (by omega) (by omega)
        simp [g, i0, i1, j0, j1, this, this.ne]
  have inj : Function.Injective fun i : Fin (r + 3) => g i := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with h' | h' | h'
    · exact absurd hij (hlt _ _ h' j.2).2
    · exact Fin.ext h'
    · exact absurd hij.symm (hlt _ _ h' i.2).2
  refine ⟨⟨⟨_, inj⟩, ?_⟩⟩
  intro i j
  change G.Adj (g i) (g j) ↔ (i ≠ j ∧ _ ∧ _)
  rw [Ne, Fin.ext_iff]
  rcases lt_trichotomy i.val j.val with h' | h' | h'
  · rw [(hlt _ _ h' j.2).1]; omega
  · rw [h']; simp
  · rw [G.adj_comm, (hlt _ _ h' i.2).1]; omega

theorem exists_seq {α : Type*} (S : Finset α) (k : ℕ) (hk : k ≤ #S) (x0 : α) :
    ∃ f : ℕ → α, (∀ i < k, f i ∈ S) ∧ ∀ i j, i < j → j < k → f i ≠ f j := by
  obtain ⟨T, hT, hTk⟩ := exists_subset_card_eq hk
  let e := T.equivFinOfCardEq hTk
  refine ⟨fun i => if h : i < k then (e.symm ⟨i, h⟩).1 else x0, ?_, ?_⟩
  · intro i hi; simp only [hi, dite_true]; exact hT (e.symm _).2
  · intro i j hij hj h
    have hi : i < k := by omega
    simp only [hi, hj, dite_true] at h
    have := e.symm.injective (Subtype.ext h)
    simp at this; omega

/-- (F1). -/
theorem F1 (hF : KF G r) {L : Finset V} (hL : IsLine G L) {v : V} (hv : v ∉ L) :
    #(L.filter (G.Adj v)) ≤ r := by
  by_contra h
  obtain ⟨u, hu, hvu⟩ := hL.2 v hv
  obtain ⟨f, f1, f2⟩ := exists_seq (L.filter (G.Adj v)) (r + 1) (by omega) v
  refine hF (kme_of (x := v) (y := u) f (fun e => hv (e ▸ hu)) hvu
    (fun i hi => (mem_filter.1 (f1 i hi)).2) (fun i hi => ?_) fun i j hij hj => ?_)
  · have := mem_filter.1 (f1 i hi)
    exact hL.1 u hu _ this.1 (fun e => hvu (e ▸ this.2))
  · exact hL.1 _ (mem_filter.1 (f1 i (by omega))).1 _ (mem_filter.1 (f1 j hj)).1 (f2 i j hij hj)

theorem card_Ico_image {α : Type*} [DecidableEq α] {y : ℕ → α} {a b Q : ℕ} (hb : b ≤ Q)
    (hy : ∀ i j, i < j → j < Q → y i ≠ y j) : #((Ico a b).image y) = b - a := by
  rw [card_image_of_injOn, Nat.card_Ico]
  intro i hi j hj hij
  simp only [coe_Ico, Set.mem_Ico] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (hy _ _ h (by omega))
  · exact h
  · exact absurd hij.symm (hy _ _ h (by omega))

/-- (F1) for a sequence: a vertex with more than `r` neighbours in a line is in it. -/
theorem F1seq (hF : KF G r) {L : Finset V} (hL : IsLine G L) {v : V} {y : ℕ → V} {Q : ℕ}
    (hy : ∀ i j, i < j → j < Q → y i ≠ y j) (a b : ℕ) (hb : b ≤ Q) (hab : r < b - a)
    (h : ∀ i, a ≤ i → i < b → y i ∈ L ∧ G.Adj v (y i)) : v ∈ L := by
  by_contra hv
  have h1 := F1 hF hL hv
  have h2 : (Ico a b).image y ⊆ L.filter (G.Adj v) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [mem_Ico] at hi
    exact mem_filter.2 (h i hi.1 hi.2)
  have h3 := card_le_card h2
  rw [card_Ico_image hb hy] at h3
  omega

/-- (F2). -/
theorem F2 (hF : KF G r) {L L' : Finset V} (hL : IsLine G L) (hL' : IsLine G L') (hne : L ≠ L') :
    #(L ∩ L') ≤ r := by
  have : ∃ v ∈ L', v ∉ L := by
    by_contra h
    push Not at h
    apply hne
    refine Subset.antisymm (fun v hv => ?_) h
    by_contra hv'
    obtain ⟨u, hu, huv⟩ := hL'.2 v hv'
    exact huv (hL.1 v hv u (h u hu) (fun e => hv' (e ▸ hu)))
  obtain ⟨v, hv', hv⟩ := this
  refine (card_le_card fun u hu => ?_).trans (F1 hF hL hv)
  obtain ⟨h1, h2⟩ := mem_inter.1 hu
  exact mem_filter.2 ⟨h1, hL'.1 v hv' u h2 (fun e => hv (e ▸ h1))⟩

theorem F2seq (hF : KF G r) {L L' : Finset V} (hL : IsLine G L) (hL' : IsLine G L')
    {y : ℕ → V} {Q : ℕ} (hy : ∀ i j, i < j → j < Q → y i ≠ y j) (a b : ℕ) (hb : b ≤ Q)
    (hab : r < b - a) (h : ∀ i, a ≤ i → i < b → y i ∈ L ∧ y i ∈ L') : L = L' := by
  by_contra hne
  have h1 := F2 hF hL hL' hne
  have h2 : (Ico a b).image y ⊆ L ∩ L' := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [mem_Ico] at hi
    exact mem_inter.2 (h i hi.1 hi.2)
  have h3 := card_le_card h2
  rw [card_Ico_image hb hy] at h3
  omega

/-- (F3). -/
theorem F3 (hF : KF G r) (x : ℕ → ℕ → V) (hne : x 0 0 ≠ x 0 1) (h0 : ¬ G.Adj (x 0 0) (x 0 1))
    (h : ∀ a b, a < b → b < r + 2 → ∀ s t, s < 2 → t < 2 → G.Adj (x a s) (x b t)) : False :=
  hF (kme_of (fun i => x (i + 1) 0) hne h0
    (fun i hi => h 0 (i + 1) (by omega) (by omega) 0 0 (by omega) (by omega))
    (fun i hi => h 0 (i + 1) (by omega) (by omega) 1 0 (by omega) (by omega))
    fun i j hij hj => h (i + 1) (j + 1) (by omega) (by omega) 0 0 (by omega) (by omega))

/-! ### The final step: an induced `mP_8` from two symmetric halves -/

/-- `m` paths, each made of two halves `g a 0`, `g a 1` joined at their first vertices. -/
theorem finish0 {m : ℕ} (g : ℕ → ℕ → ℕ → V)
    (h1 : ∀ a p i j, a < m → p < 2 → i < 4 → j < 4 →
      (G.Adj (g a p i) (g a p j) ↔ i + 1 = j ∨ j + 1 = i))
    (h2 : ∀ a p q i j, a < m → p < 2 → q < 2 → p ≠ q → i < 4 → j < 4 →
      (G.Adj (g a p i) (g a q j) ↔ i = 0 ∧ j = 0))
    (h3 : ∀ a b p q i j, a < m → b < m → a ≠ b → p < 2 → q < 2 → i < 4 → j < 4 →
      ¬ G.Adj (g a p i) (g b q j)) : (eightPaths m).IsIndContained G := by
  let f : ℕ → ℕ → V := fun a i => if i < 4 then g a 0 (3 - i) else g a 1 (i - 4)
  have key : ∀ a b i j, a < m → b < m → i < 8 → j < 8 →
      (G.Adj (f a i) (f b j) ↔ a = b ∧ (i + 1 = j ∨ j + 1 = i)) := by
    intro a b i j ha hb hi hj
    by_cases hab : a = b
    · subst hab
      by_cases hi4 : i < 4 <;> by_cases hj4 : j < 4 <;> simp only [f, hi4, hj4, ite_true, ite_false, true_and]
      · rw [h1 a 0 (3 - i) (3 - j) ha (by omega) (by omega) (by omega)]; omega
      · rw [h2 a 0 1 (3 - i) (j - 4) ha (by omega) (by omega) (by omega) (by omega) (by omega)]
        omega
      · rw [h2 a 1 0 (i - 4) (3 - j) ha (by omega) (by omega) (by omega) (by omega) (by omega)]
        omega
      · rw [h1 a 1 (i - 4) (j - 4) ha (by omega) (by omega) (by omega)]; omega
    · simp only [hab, false_and, iff_false]
      by_cases hi4 : i < 4 <;> by_cases hj4 : j < 4 <;> simp only [f, hi4, hj4, ite_true, ite_false]
      all_goals exact h3 _ _ _ _ _ _ ha hb hab (by omega) (by omega) (by omega) (by omega)
  have inj : ∀ a b i j, a < m → b < m → i < 8 → j < 8 → f a i = f b j → a = b ∧ i = j := by
    intro a b i j ha hb hi hj h
    have tw : ∀ c k, c < m → k < 8 → ((a = c ∧ (i + 1 = k ∨ k + 1 = i)) ↔
        (b = c ∧ (j + 1 = k ∨ k + 1 = j))) := fun c k hc hk => by
      rw [← key a c i k ha hc hi hk, ← key b c j k hb hc hj hk, h]
    have t1 := tw a (i + 1) ha
    have t2 := tw a (i - 1) ha (by omega)
    have t3 := tw b (j + 1) hb
    have t4 := tw b (j - 1) hb (by omega)
    omega
  refine ⟨⟨⟨fun x => f x.1 x.2, fun x y hxy => ?_⟩, ?_⟩⟩
  · obtain ⟨a, i⟩ := x
    obtain ⟨b, j⟩ := y
    have := inj a b i j a.2 b.2 i.2 j.2 hxy
    obtain rfl : a = b := Fin.ext this.1
    obtain rfl : i = j := Fin.ext this.2
    rfl
  · intro x y
    change G.Adj (f x.1 x.2) (f y.1 y.2) ↔ _
    rw [key _ _ _ _ x.1.2 y.1.2 x.2.2 y.2.2]
    simp [pathUnion, Fin.ext_iff]

/-- Choose a sequence step by step. -/
theorem greedy {α : Type*} [Nonempty α] (N : ℕ) (A : ℕ → α → Prop) (Q : ℕ → ℕ → α → α → Prop)
    (h : ∀ t < N, ∀ s : ℕ → α, (∀ i < t, A i (s i)) → (∀ i j, i < j → j < t → Q i j (s i) (s j)) →
      ∃ x, A t x ∧ ∀ i < t, Q i t (s i) x) :
    ∃ s : ℕ → α, (∀ i < N, A i (s i)) ∧ ∀ i j, i < j → j < N → Q i j (s i) (s j) := by
  have main : ∀ t ≤ N, ∃ s : ℕ → α, (∀ i < t, A i (s i)) ∧
      ∀ i j, i < j → j < t → Q i j (s i) (s j) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨fun _ => Classical.arbitrary α, by simp, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨s, s1, s2⟩ := ih (by omega)
      obtain ⟨x, x1, x2⟩ := h t (by omega) s s1 s2
      refine ⟨fun i => if i < t then s i else x, ?_, ?_⟩
      · intro i hi
        by_cases h' : i < t
        · simpa [h'] using s1 i h'
        · obtain rfl : i = t := by omega
          simpa using x1
      · intro i j hij hj
        have hi : i < t := by omega
        by_cases h' : j < t
        · simpa [hi, h'] using s2 i j hij h'
        · obtain rfl : j = t := by omega
          simpa [hi] using x2 i hi
  exact main N le_rfl

theorem avoid (hF : KF G r) {L P : Finset V} (hL : IsLine G L) (hP : ∀ w ∈ P, w ∉ L) (b : V)
    (hc : #P * r + 1 < #L) : ∃ x ∈ L, x ≠ b ∧ ∀ w ∈ P, ¬ G.Adj w x := by
  by_contra hno
  push Not at hno
  have : L ⊆ insert b (P.biUnion fun w => L.filter (G.Adj w)) := by
    intro x hx
    by_cases hxb : x = b
    · simp [hxb]
    · obtain ⟨w, hw, h⟩ := hno x hx hxb
      exact mem_insert_of_mem (mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨hx, h⟩⟩)
  have h1 := (card_le_card this).trans (card_insert_le _ _)
  have h2 := card_biUnion_le_card_mul P (fun w => L.filter (G.Adj w)) r
    fun w hw => F1 hF hL (hP w hw)
  omega

/-- The same with free ends: the last vertex of each half is chosen in a large line. -/
theorem finish1 {m : ℕ} (hF : KF G r) (g : ℕ → ℕ → ℕ → V) (Λ : ℕ → ℕ → Finset V)
    (hΛ : ∀ a p, a < m → p < 2 → IsLine G (Λ a p) ∧ 8 * m * r + 1 < #(Λ a p) ∧
      g a p 2 ∈ Λ a p ∧ g a p 1 ∉ Λ a p)
    (h1 : ∀ a p i j, a < m → p < 2 → i < 3 → j < 3 →
      (G.Adj (g a p i) (g a p j) ↔ i + 1 = j ∨ j + 1 = i))
    (h2 : ∀ a p q i j, a < m → p < 2 → q < 2 → p ≠ q → i < 3 → j < 3 →
      (G.Adj (g a p i) (g a q j) ↔ i = 0 ∧ j = 0))
    (h3 : ∀ a b p q i j, a < m → b < m → a ≠ b → p < 2 → q < 2 → i < 3 → j < 3 →
      ¬ G.Adj (g a p i) (g b q j)) : (eightPaths m).IsIndContained G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact finish0 g (by simp) (by simp) (by simp)
  have : Nonempty V := ⟨g 0 0 0⟩
  -- core vertices other than the second one lie outside the line
  have out : ∀ a p b q i, a < m → p < 2 → b < m → q < 2 → i < 3 → ¬ (b = a ∧ q = p ∧ i = 2) →
      g b q i ∉ Λ a p := by
    intro a p b q i ha hp hb hq hi hne hmem
    obtain ⟨l1, -, l3, l4⟩ := hΛ a p ha hp
    have e : g b q i = g a p 2 := by
      by_contra hn
      have hadj := l1.1 _ hmem _ l3 hn
      by_cases hab : b = a
      · subst hab
        by_cases hpq : q = p
        · subst hpq
          have := (h1 _ _ _ _ hb hq hi (by omega)).1 hadj
          obtain rfl : i = 1 := by omega
          exact l4 hmem
        · have := (h2 _ _ _ _ _ hb hq hp hpq hi (by omega)).1 hadj; omega
      · exact h3 _ _ _ _ _ _ hb ha hab hq hp hi (by omega) hadj
    have hadj : G.Adj (g b q i) (g a p 1) := by
      rw [e]; exact (h1 _ _ _ _ ha hp (by omega) (by omega)).2 (by omega)
    by_cases hab : b = a
    · subst hab
      by_cases hpq : q = p
      · subst hpq
        have := (h1 _ _ _ _ hb hq hi (by omega)).1 hadj
        obtain rfl : i = 0 := by omega
        have h5 := (h2 b q (1 - q) 0 0 hb hq (by omega) (by omega) (by omega) (by omega)).2
          ⟨rfl, rfl⟩
        rw [e] at h5
        have := (h2 b q (1 - q) 2 0 hb hq (by omega) (by omega) (by omega) (by omega)).1 h5
        omega
      · have := (h2 _ _ _ _ _ hb hq hp hpq hi (by omega)).1 hadj; omega
    · exact h3 _ _ _ _ _ _ hb ha hab hq hp hi (by omega) hadj
  obtain ⟨s, s1, s2⟩ := greedy (α := V) (2 * m)
    (fun t x => x ∈ Λ (t / 2) (t % 2) ∧ x ≠ g (t / 2) (t % 2) 2 ∧
      ∀ b q i, b < m → q < 2 → i < 3 → ¬ (b = t / 2 ∧ q = t % 2 ∧ i = 2) → ¬ G.Adj (g b q i) x)
    (fun _ _ x y => ¬ G.Adj x y) (by
      intro t ht s hs _
      have ha : t / 2 < m := by omega
      have hp : t % 2 < 2 := by omega
      obtain ⟨l1, l2, l3, l4⟩ := hΛ _ _ ha hp
      let P := (((range m ×ˢ range 2 ×ˢ range 3).image fun x => g x.1 x.2.1 x.2.2) ∪
        (range t).image s).filter (· ∉ Λ (t / 2) (t % 2))
      have hPc : #P ≤ 8 * m := by
        refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
        have c1 := card_image_le (s := range m ×ˢ range 2 ×ˢ range 3)
          (f := fun x => g x.1 x.2.1 x.2.2)
        have c2 := card_image_le (s := range t) (f := s)
        simp only [card_product, card_range] at c1 c2
        omega
      obtain ⟨x, x1, x2, x3⟩ := avoid hF l1 (P := P) (fun w hw => (mem_filter.1 hw).2)
        (g (t / 2) (t % 2) 2) (by
          have := Nat.mul_le_mul_right r hPc; omega)
      refine ⟨x, ⟨x1, x2, ?_⟩, ?_⟩
      · intro b q i hb hq hi hne
        apply x3
        refine mem_filter.2 ⟨mem_union_left _ (mem_image.2 ⟨(b, q, i), by simp [hb, hq, hi], rfl⟩),
          out _ _ _ _ _ ha hp hb hq hi hne⟩
      · intro i hi
        apply x3
        refine mem_filter.2 ⟨mem_union_right _ (mem_image.2 ⟨i, by simpa using hi, rfl⟩), ?_⟩
        intro hmem
        obtain ⟨-, -, h6⟩ := hs i hi
        have n1 : ¬ G.Adj (g (t / 2) (t % 2) 2) (s i) := h6 _ _ _ ha hp (by omega) (by omega)
        have n2 : ¬ G.Adj (g (t / 2) (t % 2) 1) (s i) := h6 _ _ _ ha hp (by omega) (by omega)
        by_cases e : g (t / 2) (t % 2) 2 = s i
        · exact n2 (e ▸ (h1 _ _ _ _ ha hp (by omega) (by omega)).2 (by omega))
        · exact n1 (l1.1 _ l3 _ hmem e))
  have s1' : ∀ a p, a < m → p < 2 → s (2 * a + p) ∈ Λ a p ∧ s (2 * a + p) ≠ g a p 2 ∧
      ∀ b q i, b < m → q < 2 → i < 3 → ¬ (b = a ∧ q = p ∧ i = 2) →
        ¬ G.Adj (g b q i) (s (2 * a + p)) := by
    intro a p ha hp
    have := s1 (2 * a + p) (by omega)
    rwa [show (2 * a + p) / 2 = a by omega, show (2 * a + p) % 2 = p by omega] at this
  have s2' : ∀ a p b q, a < m → p < 2 → b < m → q < 2 →
      ¬ G.Adj (s (2 * a + p)) (s (2 * b + q)) := by
    intro a p b q ha hp hb hq
    rcases lt_trichotomy (2 * a + p) (2 * b + q) with h | h | h
    · exact s2 _ _ h (by omega)
    · rw [h]; exact G.loopless.irrefl _
    · exact fun h' => s2 _ _ h (by omega) h'.symm
  have s3 : ∀ a p, a < m → p < 2 → G.Adj (g a p 2) (s (2 * a + p)) := fun a p ha hp =>
    (hΛ a p ha hp).1.1 _ (hΛ a p ha hp).2.2.1 _ (s1' a p ha hp).1 (s1' a p ha hp).2.1.symm
  refine finish0 (fun a p i => if i < 3 then g a p i else s (2 * a + p)) ?_ ?_ ?_
  · intro a p i j ha hp hi hj
    by_cases hi3 : i < 3 <;> by_cases hj3 : j < 3 <;> simp only [hi3, hj3, ite_true, ite_false]
    · exact h1 _ _ _ _ ha hp hi3 hj3
    · by_cases h : i = 2
      · subst h; exact iff_of_true (s3 a p ha hp) (by omega)
      · exact iff_of_false ((s1' a p ha hp).2.2 _ _ _ ha hp hi3 (by omega)) (by omega)
    · rw [G.adj_comm]
      by_cases h : j = 2
      · subst h; exact iff_of_true (s3 a p ha hp) (by omega)
      · exact iff_of_false ((s1' a p ha hp).2.2 _ _ _ ha hp hj3 (by omega)) (by omega)
    · exact iff_of_false (s2' _ _ _ _ ha hp ha hp) (by omega)
  · intro a p q i j ha hp hq hpq hi hj
    by_cases hi3 : i < 3 <;> by_cases hj3 : j < 3 <;> simp only [hi3, hj3, ite_true, ite_false]
    · exact h2 _ _ _ _ _ ha hp hq hpq hi3 hj3
    · exact iff_of_false ((s1' a q ha hq).2.2 _ _ _ ha hp hi3 (by omega)) (by omega)
    · rw [G.adj_comm]
      exact iff_of_false ((s1' a p ha hp).2.2 _ _ _ ha hq hj3 (by omega)) (by omega)
    · exact iff_of_false (s2' _ _ _ _ ha hp ha hq) (by omega)
  · intro a b p q i j ha hb hab hp hq hi hj
    by_cases hi3 : i < 3 <;> by_cases hj3 : j < 3 <;> simp only [hi3, hj3, ite_true, ite_false]
    · exact h3 _ _ _ _ _ _ ha hb hab hp hq hi3 hj3
    · exact (s1' b q hb hq).2.2 _ _ _ ha hp hi3 (by omega)
    · rw [G.adj_comm]; exact (s1' a p ha hp).2.2 _ _ _ hb hq hj3 (by omega)
    · exact s2' _ _ _ _ ha hp hb hq

end PTDMAXP
