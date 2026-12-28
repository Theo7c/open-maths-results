import PTD.Defs

/-! # Lines, sparse sets, peelable sets, low sets -/

namespace PTD
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- The way diamond-freeness is used: two adjacent vertices `a b` with common neighbours `x c`
force `x = c` or `x ~ c`. -/
def DF (G : SimpleGraph V) : Prop :=
  ∀ x c a b, G.Adj a b → G.Adj x a → G.Adj x b → G.Adj c a → G.Adj c b → x = c ∨ G.Adj x c

theorem df_of_indFree (h : IndFree diamond G) : DF G := by
  intro x c a b hab hxa hxb hca hcb
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hnadj⟩ := hcon
  have h1 := hab.ne
  have h2 := hxa.ne
  have h3 := hxb.ne
  have h4 := hca.ne
  have h5 := hcb.ne
  apply h
  refine ⟨⟨⟨![x, c, a, b], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i j
    change G.Adj (![x, c, a, b] i) (![x, c, a, b] j) ↔ _
    rw [diamond_adj]
    have h6 := hab.symm
    have h7 := hxa.symm
    have h8 := hxb.symm
    have h9 := hca.symm
    have h10 := hcb.symm
    have h11 : ¬ G.Adj c x := fun h => hnadj h.symm
    fin_cases i <;> fin_cases j <;> simp [*]

/-- A line is a maximal clique. -/
def IsLine (G : SimpleGraph V) (L : Finset V) : Prop :=
  G.IsClique (L : Set V) ∧ ∀ x, (∀ a ∈ L, x ≠ a → G.Adj x a) → x ∈ L

theorem IsLine.adj {L : Finset V} (hL : IsLine G L) {a b : V} (ha : a ∈ L) (hb : b ∈ L)
    (h : a ≠ b) : G.Adj a b := hL.1 ha hb h

/-- Every clique lies in a line. -/
theorem exists_line [Fintype V] {Q : Finset V} (hQ : G.IsClique (Q : Set V)) :
    ∃ L, IsLine G L ∧ Q ⊆ L := by
  let S := (univ : Finset (Finset V)).filter fun L : Finset V => G.IsClique (L : Set V) ∧ Q ⊆ L
  obtain ⟨L, hL, hmax⟩ := S.exists_max_image card ⟨Q, by simp [S, hQ]⟩
  simp only [S, mem_filter, mem_univ, true_and] at hL hmax
  refine ⟨L, ⟨hL.1, fun x hx => ?_⟩, hL.2⟩
  by_contra hxL
  have := hmax (insert x L) ⟨by
    rw [coe_insert, isClique_insert]
    exact ⟨hL.1, fun b hb hne => hx b hb hne⟩, hL.2.trans (subset_insert _ _)⟩
  rw [card_insert_of_notMem hxL] at this
  omega

theorem exists_line_adj [Fintype V] {a b : V} (h : G.Adj a b) : ∃ L, IsLine G L ∧ a ∈ L ∧ b ∈ L := by
  obtain ⟨L, hL, hs⟩ := exists_line (G := G) (Q := {a, b}) (by
    rw [coe_pair, isClique_pair]; exact fun _ => h)
  exact ⟨L, hL, hs (by simp), hs (by simp)⟩

/-- (F1) -/
theorem F1 (hG : DF G) {L : Finset V} (hL : IsLine G L) {x a b : V} (hx : x ∉ L) (ha : a ∈ L)
    (hb : b ∈ L) (hxa : G.Adj x a) (hxb : G.Adj x b) : a = b := by
  by_contra hab
  apply hx
  apply hL.2
  intro c hc hxc
  by_cases hca : c = a
  · exact hca ▸ hxa
  by_cases hcb : c = b
  · exact hcb ▸ hxb
  exact (hG x c a b (hL.adj ha hb hab) hxa hxb (hL.adj hc ha hca) (hL.adj hc hb hcb)).resolve_left
    hxc

/-- (F2) -/
theorem F2 (hG : DF G) {L M : Finset V} (hL : IsLine G L) (hM : IsLine G M) {a b : V}
    (hab : a ≠ b) (haL : a ∈ L) (hbL : b ∈ L) (haM : a ∈ M) (hbM : b ∈ M) : L = M := by
  have key : ∀ {L M : Finset V}, IsLine G L → IsLine G M → a ∈ L → b ∈ L → a ∈ M → b ∈ M →
      L ⊆ M := by
    intro L M hL hM haL hbL haM hbM x hx
    by_contra hxM
    have hxa : x ≠ a := fun e => hxM (e ▸ haM)
    have hxb : x ≠ b := fun e => hxM (e ▸ hbM)
    exact hab (F1 hG hM hxM haM hbM (hL.adj hx haL hxa) (hL.adj hx hbL hxb))
  exact (key hL hM haL hbL haM hbM).antisymm (key hM hL haM hbM haL hbL)

/-- `ω(Z) < N`. -/
def Sparse (G : SimpleGraph V) (N : ℕ) (Z : Finset V) : Prop :=
  ∀ Q ⊆ Z, G.IsClique (Q : Set V) → #Q < N

theorem Sparse.mono {N : ℕ} {Y Z : Finset V} (h : Sparse G N Z) (hY : Y ⊆ Z) : Sparse G N Y :=
  fun Q hQ => h Q (hQ.trans hY)

/-- (F3): common neighbourhoods are sparse or lie in a line. -/
theorem F3 [Fintype V] (hG : DF G) {N : ℕ} (hN : 2 ≤ N) {p q : V} (hpq : p ≠ q) (W : Finset V)
    (hW : ∀ v ∈ W, G.Adj p v ∧ G.Adj q v) : Sparse G N W ∨ ∃ L, IsLine G L ∧ W ⊆ L := by
  by_cases h : G.Adj p q
  · right
    obtain ⟨L, hL, hpL, hqL⟩ := exists_line_adj h
    refine ⟨L, hL, fun v hv => ?_⟩
    by_contra hvL
    exact hpq (F1 hG hL hvL hpL hqL (hW v hv).1.symm (hW v hv).2.symm)
  · left
    intro Q hQ hcl
    refine lt_of_le_of_lt (card_le_one.2 fun a ha b hb => ?_) (by omega : 1 < N)
    by_contra hab
    have ha' := hW a (hQ ha)
    have hb' := hW b (hQ hb)
    rcases hG p q a b (hcl ha hb hab) ha'.1 hb'.1 ha'.2 hb'.2 with e | e
    · exact hpq e
    · exact h e

/-- `m`-peelable. -/
def Peel (G : SimpleGraph V) (m : ℕ) (Y : Finset V) : Prop :=
  ∀ Y' ⊆ Y, Y'.Nonempty → ∃ v ∈ Y', ∃ L, IsLine G L ∧ v ∈ L ∧
    #(Y'.filter fun w => G.Adj v w ∧ w ∉ L) ≤ m

theorem Peel.mono {m n : ℕ} {Y Z : Finset V} (h : Peel G m Z) (hY : Y ⊆ Z) (hmn : m ≤ n) :
    Peel G n Y := by
  intro Y' hY' hn
  obtain ⟨v, hv, L, hL, hvL, hc⟩ := h Y' (hY'.trans hY) hn
  exact ⟨v, hv, L, hL, hvL, hc.trans hmn⟩

/-- `(m,k)`-low: label `0` is the peelable part, labels `1..k` are the sparse parts. -/
def Low (G : SimpleGraph V) (N m k : ℕ) (X : Finset V) : Prop :=
  ∃ f : V → ℕ, (∀ v ∈ X, f v ≤ k) ∧ Peel G m (X.filter fun v => f v = 0) ∧
    ∀ i, Sparse G N (X.filter fun v => f v = i + 1)

variable {N : ℕ}

theorem Low.mono {m k m' k' : ℕ} {X Y : Finset V} (h : Low G N m k X) (hY : Y ⊆ X) (hm : m ≤ m')
    (hk : k ≤ k') : Low G N m' k' Y := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨f, fun v hv => (h1 v (hY hv)).trans hk, h2.mono (filter_subset_filter _ hY) hm,
    fun i => (h3 i).mono (filter_subset_filter _ hY)⟩

theorem Low.empty (hN : 1 ≤ N) (m k : ℕ) : Low G N m k ∅ := by
  refine ⟨fun _ => 0, by simp, ?_, ?_⟩
  · intro Y' hY' hn
    obtain ⟨x, hx⟩ := hn
    simpa using hY' hx
  · intro i Q hQ _
    have : Q = ∅ := by simpa using hQ
    subst this; rw [card_empty]; omega

/-- (L1) for two sets. -/
theorem Low.union_anti {m k : ℕ} {A B : Finset V}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ ¬ G.Adj a b) (hA : Low G N m k A)
    (hB : Low G N m k B) : Low G N m k (A ∪ B) := by
  obtain ⟨f, f1, f2, f3⟩ := hA
  obtain ⟨g, g1, g2, g3⟩ := hB
  have hnot : ∀ b ∈ B, b ∉ A := fun b hb ha => (hAB b ha b hb).1 rfl
  refine ⟨fun v => if v ∈ A then f v else g v, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_union.1 hv with h | h
    · simpa [h] using f1 v h
    · simpa [hnot v h] using g1 v h
  · intro Y' hY' hn
    by_cases hc : (Y'.filter fun v => v ∈ A).Nonempty
    · obtain ⟨v, hv, L, hL, hvL, hcard⟩ := f2 (Y'.filter fun v => v ∈ A) (by
        intro v hv
        obtain ⟨h1, h2⟩ := mem_filter.1 hv
        have := (mem_filter.1 (hY' h1)).2
        simp only [h2, ite_true] at this
        exact mem_filter.2 ⟨h2, this⟩) hc
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      refine ⟨v, hv1, L, hL, hvL, (card_le_card ?_).trans hcard⟩
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨mem_filter.2 ⟨hw1, ?_⟩, hw2⟩
      by_contra hwA
      have hwB := (mem_union.1 (mem_filter.1 (hY' hw1)).1).resolve_left hwA
      exact (hAB v hv2 w hwB).2 hw2.1
    · have hno : ∀ v ∈ Y', v ∉ A := fun v hv hA => hc ⟨v, mem_filter.2 ⟨hv, hA⟩⟩
      refine g2 Y' (fun v hv => ?_) hn
      obtain ⟨h1, h2⟩ := mem_filter.1 (hY' hv)
      simp only [hno v hv, ite_false] at h2
      exact mem_filter.2 ⟨(mem_union.1 h1).resolve_left (hno v hv), h2⟩
  · intro i Q hQ hcl
    by_cases hc : ∃ a ∈ Q, a ∈ A
    · obtain ⟨a, haQ, haA⟩ := hc
      refine f3 i Q (fun v hv => ?_) hcl
      obtain ⟨h1, h2⟩ := mem_filter.1 (hQ hv)
      have hvA : v ∈ A := by
        by_contra hvA
        have hvB := (mem_union.1 h1).resolve_left hvA
        exact (hAB a haA v hvB).2 (hcl haQ hv (hAB a haA v hvB).1)
      simp only [hvA, ite_true] at h2
      exact mem_filter.2 ⟨hvA, h2⟩
    · push Not at hc
      refine g3 i Q (fun v hv => ?_) hcl
      obtain ⟨h1, h2⟩ := mem_filter.1 (hQ hv)
      simp only [hc v hv, ite_false] at h2
      exact mem_filter.2 ⟨(mem_union.1 h1).resolve_left (hc v hv), h2⟩

/-- (L2), many sparse sets at once: `g` labels the removed sparse sets by `1..r`. -/
theorem Low.add_sparse {m k r : ℕ} {X : Finset V} (g : V → ℕ) (hg : ∀ v ∈ X, g v ≤ r)
    (hs : ∀ i, Sparse G N (X.filter fun v => g v = i + 1))
    (h : Low G N m k (X.filter fun v => g v = 0)) : Low G N m (k + r) X := by
  obtain ⟨f, f1, f2, f3⟩ := h
  refine ⟨fun v => if g v = 0 then f v else k + g v, ?_, ?_, ?_⟩
  · intro v hv
    by_cases h : g v = 0
    · have := f1 v (mem_filter.2 ⟨hv, h⟩); simp only [h, ite_true]; omega
    · have := hg v hv; simp only [h, ite_false]; omega
  · refine f2.mono (fun v hv => ?_) le_rfl
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    by_cases h : g v = 0
    · simp only [h, ite_true] at h2; exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h⟩, h2⟩
    · simp only [h, ite_false] at h2; omega
  · intro i
    rcases Nat.lt_or_ge i k with hi | hi
    · refine (f3 i).mono fun v hv => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      by_cases h : g v = 0
      · simp only [h, ite_true] at h2; exact mem_filter.2 ⟨mem_filter.2 ⟨h1, h⟩, h2⟩
      · simp only [h, ite_false] at h2; omega
    · refine (hs (i - k)).mono fun v hv => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      by_cases h : g v = 0
      · have := f1 v (mem_filter.2 ⟨h1, h⟩)
        simp only [h, ite_true] at h2; omega
      · simp only [h, ite_false] at h2
        exact mem_filter.2 ⟨h1, by omega⟩

/-- (L2) -/
theorem Low.add_one {m k : ℕ} {X Z : Finset V} (hN : 1 ≤ N) (hZ : Sparse G N Z)
    (h : Low G N m k (X \ Z)) : Low G N m (k + 1) X := by
  refine Low.add_sparse (r := 1) (fun v => if v ∈ Z then 1 else 0) (fun v _ => by
    split_ifs <;> omega) (fun i => ?_)
    (h.mono (fun v hv => ?_) le_rfl le_rfl)
  · refine hZ.mono fun v hv => ?_
    by_contra h
    simp [h] at hv
  · obtain ⟨h1, h2⟩ := mem_filter.1 hv
    refine mem_sdiff.2 ⟨h1, fun h => ?_⟩
    simp [h] at h2

/-- (L3) -/
theorem Low.add_line (hG : DF G) {m k : ℕ} {X W L : Finset V} (hL : IsLine G L) (hW : W ⊆ L)
    (h : Low G N m k (X \ W)) : Low G N (m + 1) k X := by
  obtain ⟨f, f1, f2, f3⟩ := h
  refine ⟨fun v => if v ∈ L then 0 else f v, ?_, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ L
    · simp [h]
    · simpa [h] using f1 v (mem_sdiff.2 ⟨hv, fun h' => h (hW h')⟩)
  · intro Y' hY' hn
    by_cases hc : (Y' \ L).Nonempty
    · obtain ⟨v, hv, M, hM, hvM, hcard⟩ := f2 (Y' \ L) (by
        intro v hv
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
        obtain ⟨h3, h4⟩ := mem_filter.1 (hY' h1)
        simp only [h2, ite_false] at h4
        exact mem_filter.2 ⟨mem_sdiff.2 ⟨h3, fun h' => h2 (hW h')⟩, h4⟩) hc
      obtain ⟨hvY, hvL⟩ := mem_sdiff.1 hv
      refine ⟨v, hvY, M, hM, hvM, ?_⟩
      have h1 : #(L.filter fun w => G.Adj v w) ≤ 1 := card_le_one.2 fun a ha b hb =>
        F1 hG hL hvL (mem_filter.1 ha).1 (mem_filter.1 hb).1 (mem_filter.1 ha).2 (mem_filter.1 hb).2
      refine (card_le_card (t := ((Y' \ L).filter fun w => G.Adj v w ∧ w ∉ M) ∪
        L.filter fun w => G.Adj v w) ?_).trans ((card_union_le _ _).trans (by omega))
      intro w hw
      obtain ⟨h2, h3, h4⟩ := mem_filter.1 hw
      by_cases hwL : w ∈ L
      · exact mem_union_right _ (mem_filter.2 ⟨hwL, h3⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h2, hwL⟩, h3, h4⟩)
    · have hsub : ∀ v ∈ Y', v ∈ L := fun v hv => by
        by_contra h; exact hc ⟨v, mem_sdiff.2 ⟨hv, h⟩⟩
      obtain ⟨v, hv⟩ := hn
      refine ⟨v, hv, L, hL, hsub v hv, ?_⟩
      rw [filter_eq_empty_iff.2 fun w hw h => h.2 (hsub w hw)]
      simp
  · intro i
    refine (f3 i).mono fun v hv => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    by_cases h : v ∈ L
    · simp [h] at h2
    · simp only [h, ite_false] at h2
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨h1, fun h' => h (hW h')⟩, h2⟩

/-- (L5) Core. -/
theorem core [Fintype V] (hN : 1 ≤ N) (m : ℕ) (X : Finset V) (hX : ¬ Low G N m 1 X) :
    ∃ K ⊆ X, K.Nonempty ∧ ∀ v ∈ K, (∃ L, IsLine G L ∧ v ∈ L ∧ N ≤ #(L ∩ K)) ∧
      ∀ L, IsLine G L → v ∈ L → m < #(K.filter fun w => G.Adj v w ∧ w ∉ L) := by
  induction X using Finset.strongInduction with
  | H X ih =>
  by_contra hcon
  have hne : X.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; exact hX (Low.empty hN _ _)
  have hbad : ∃ v ∈ X, (∀ L, IsLine G L → v ∈ L → #(L ∩ X) < N) ∨
      ∃ L, IsLine G L ∧ v ∈ L ∧ #(X.filter fun w => G.Adj v w ∧ w ∉ L) ≤ m := by
    by_contra h
    push Not at h
    exact hcon ⟨X, Subset.rfl, hne, h⟩
  obtain ⟨v, hv, hbad⟩ := hbad
  have hlow : Low G N m 1 (X.erase v) := by
    by_contra h
    obtain ⟨K, hK, h'⟩ := ih _ (erase_ssubset hv) h
    exact hcon ⟨K, hK.trans (erase_subset _ _), h'⟩
  obtain ⟨f, f1, f2, f3⟩ := hlow
  apply hX
  rcases hbad with hbad | ⟨L, hL, hvL, hcard⟩
  · refine ⟨fun w => if w = v then 1 else f w, ?_, ?_, ?_⟩
    · intro w hw
      by_cases h : w = v
      · simp [h]
      · simpa [h] using f1 w (mem_erase.2 ⟨h, hw⟩)
    · refine f2.mono (fun w hw => ?_) le_rfl
      obtain ⟨h1, h2⟩ := mem_filter.1 hw
      by_cases h : w = v
      · simp [h] at h2
      · simp only [h, ite_false] at h2
        exact mem_filter.2 ⟨mem_erase.2 ⟨h, h1⟩, h2⟩
    · intro i Q hQ hcl
      by_cases hvQ : v ∈ Q
      · obtain ⟨L, hL, hQL⟩ := exists_line hcl
        exact (card_le_card (subset_inter hQL (hQ.trans (filter_subset _ _)))).trans_lt
          (hbad L hL (hQL hvQ))
      · refine f3 i Q (fun w hw => ?_) hcl
        obtain ⟨h1, h2⟩ := mem_filter.1 (hQ hw)
        have h : w ≠ v := fun e => hvQ (e ▸ hw)
        simp only [h, ite_false] at h2
        exact mem_filter.2 ⟨mem_erase.2 ⟨h, h1⟩, h2⟩
  · refine ⟨fun w => if w = v then 0 else f w, ?_, ?_, ?_⟩
    · intro w hw
      by_cases h : w = v
      · simp [h]
      · simpa [h] using f1 w (mem_erase.2 ⟨h, hw⟩)
    · intro Y' hY' hn
      by_cases hvY : v ∈ Y'
      · exact ⟨v, hvY, L, hL, hvL, (card_le_card (filter_subset_filter _
          (hY'.trans (filter_subset _ _)))).trans hcard⟩
      · refine f2 Y' (fun w hw => ?_) hn
        obtain ⟨h1, h2⟩ := mem_filter.1 (hY' hw)
        have h : w ≠ v := fun e => hvY (e ▸ hw)
        simp only [h, ite_false] at h2
        exact mem_filter.2 ⟨mem_erase.2 ⟨h, h1⟩, h2⟩
    · intro i
      refine (f3 i).mono fun w hw => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hw
      by_cases h : w = v
      · simp [h] at h2
      · simp only [h, ite_false] at h2
        exact mem_filter.2 ⟨mem_erase.2 ⟨h, h1⟩, h2⟩

end PTD
