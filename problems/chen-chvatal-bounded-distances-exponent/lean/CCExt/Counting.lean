import CCExt.Matching

/-! # Corollaries 4 and 5 and Lemma 6: counting -/

open Finset

namespace CCExt

universe u
variable {V : Type u} [MetricSpace V] [Fintype V]

/-- A set of pairwise disjoint pairs inside `X`, all at distance `l` and generating `L`. -/
structure IsMatching (X : Finset V) (l : ℝ) (L : Set V) (M : Finset (V × V)) : Prop where
  edge : ∀ e ∈ M, e.1 ∈ X ∧ e.2 ∈ X ∧ dist e.1 e.2 = l ∧ line e.1 e.2 = L
  disj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

/-- Corollary 4 in the form used below: matchings of generators have at most `q` members. -/
def MatchBound (X : Finset V) (l q : ℝ) : Prop :=
  ∀ L M, IsMatching X l L M → (M.card : ℝ) ≤ q

/-- Corollary 4. -/
lemma cor4 {D : Finset ℝ} (hD : ∀ a b : V, a ≠ b → dist a b ∈ D) {m q : ℝ}
    (hm : ((lines V).ncard : ℝ) ≤ m) (hq0 : 0 ≤ q) (hq : q ^ 2 = 9 * m)
    (hk : (2 * D.card + 2 : ℝ) ≤ q)
    {X : Finset V} {l : ℝ} (hl : 0 < l) (hX : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * l) :
    MatchBound X l q := by
  intro L M hM
  by_contra hc
  push Not at hc
  let p : M → Bool → V := fun e s => if s then e.1.2 else e.1.1
  have hp : ∀ e s, p e s ∈ X := by
    intro e s
    obtain ⟨h1, h2, _⟩ := hM.edge e.1 e.2
    cases s <;> simp [p, h1, h2]
  have hF : Family p l L := by
    refine ⟨hl, ?_, ?_, ?_, fun i j s t => hX _ (hp i s) _ (hp j t)⟩
    · intro e; simpa [p] using (hM.edge e.1 e.2).2.2.1
    · intro e; simpa [p] using (hM.edge e.1 e.2).2.2.2
    · intro e f hef s t
      obtain ⟨h1, h2, h3, h4⟩ := hM.disj e.1 e.2 f.1 f.2 (fun h => hef (Subtype.ext h))
      cases s <;> cases t <;> simp [p, h1, h2, h3, h4]
  have hQ : 2 * D.card + 2 ≤ Fintype.card M := by
    rw [Fintype.card_coe]
    have : ((2 * D.card + 2 : ℕ) : ℝ) ≤ (M.card : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h3 := lemma3 hF hD hQ
  rw [Fintype.card_coe] at h3 hQ
  have h1 : 1 ≤ M.card := by omega
  have h3' : (M.card : ℝ) * (M.card - 1) ≤ 2 * (lines V).ncard := by
    have : ((M.card * (M.card - 1) : ℕ) : ℝ) ≤ ((2 * (lines V).ncard : ℕ) : ℝ) := by
      exact_mod_cast h3
    push_cast [Nat.cast_sub h1] at this; exact this
  have h2 : (2 : ℝ) ≤ M.card := by
    have : 2 ≤ M.card := by omega
    exact_mod_cast this
  nlinarith

/-- A maximal matching covers all edges. -/
lemma exists_cover {X : Finset V} {l q : ℝ} (hq : MatchBound X l q) (hl : 0 < l) (L : Set V) :
    ∃ K : Finset V, (K.card : ℝ) ≤ 2 * q ∧
      ∀ a ∈ X, ∀ b ∈ X, dist a b = l → line a b = L → a ∈ K ∨ b ∈ K := by
  classical
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
    ((univ : Finset (Finset (V × V))).filter (IsMatching X l L)) card
    ⟨∅, by simp only [mem_filter, mem_univ, true_and]; constructor <;> simp⟩
  have hM := (mem_filter.1 hM).2
  refine ⟨M.image Prod.fst ∪ M.image Prod.snd, ?_, ?_⟩
  · have h1 := hq L M hM
    have h2 : (M.image Prod.fst ∪ M.image Prod.snd).card ≤ M.card + M.card :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    have : ((M.image Prod.fst ∪ M.image Prod.snd).card : ℝ) ≤ M.card + M.card := by
      exact_mod_cast h2
    linarith
  · intro a ha b hb hab hL
    by_contra hc
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    have hnot : (a, b) ∉ M := fun h => h1 _ h rfl
    have hM' : IsMatching X l L (insert (a, b) M) := by
      constructor
      · intro e he
        rcases mem_insert.1 he with rfl | he
        · exact ⟨ha, hb, hab, hL⟩
        · exact hM.edge e he
      · intro e he f hf hef
        rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 hf with rfl | hf
        · exact absurd rfl hef
        · exact ⟨fun h => h1 f hf h.symm, fun h => h2 f hf h.symm,
            fun h => h3 f hf h.symm, fun h => h4 f hf h.symm⟩
        · exact ⟨h1 e he, h3 e he, h2 e he, h4 e he⟩
        · exact hM.disj e he f hf hef
    have := hmax _ (mem_filter.2 ⟨mem_univ _, hM'⟩)
    rw [card_insert_of_notMem hnot] at this
    omega

/-- Ordered pairs of `X` at distance `d`. -/
noncomputable def pairsAt (X : Finset V) (d : ℝ) : Finset (V × V) :=
  open Classical in (X ×ˢ X).filter fun e => dist e.1 e.2 = d

lemma mem_pairsAt {X : Finset V} {d : ℝ} {e : V × V} :
    e ∈ pairsAt X d ↔ e.1 ∈ X ∧ e.2 ∈ X ∧ dist e.1 e.2 = d := by
  simp [pairsAt, and_assoc]

/-- The finite set of lines. -/
noncomputable def linesF (V : Type u) [MetricSpace V] [Fintype V] : Finset (Set V) :=
  (Set.toFinite (lines V)).toFinset

lemma mem_linesF {a b : V} (h : a ≠ b) : line a b ∈ linesF V := by
  rw [linesF, Set.Finite.mem_toFinset]; exact ⟨a, b, h, rfl⟩

lemma card_linesF : (linesF V).card = (lines V).ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

/-- two generators at a common point, of equal length `d`, are at distance `2 d` -/
lemma two_gen {b a a' : V} {d : ℝ} (hd : 0 < d) (h1 : dist b a = d) (h2 : dist b a' = d)
    (hL : line b a = line b a') (hne : a ≠ a') : dist a a' = 2 * d := by
  have h : a' ∈ line b a := hL ▸ right_mem b a'
  rw [mem_line, h1, h2] at h
  have := dist_pos.2 hne
  rcases h with h | h | h <;> linarith

/-- Corollary 5 (ordered pairs). -/
lemma cor5 {X : Finset V} {d d' q m : ℝ} (hd : 0 < d) (hdd : d < d')
    (hX : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ 2 * d) (hq : MatchBound X d' q) (hq0 : 0 ≤ q)
    (hm : ((lines V).ncard : ℝ) ≤ m) : ((pairsAt X d').card : ℝ) ≤ 4 * q * m := by
  classical
  have hd' : 0 < d' := hd.trans hdd
  choose K hK hcov using exists_cover hq hd'
  have hmaps : ∀ e ∈ pairsAt X d', line e.1 e.2 ∈ linesF V := by
    intro e he
    apply mem_linesF; rintro h
    have := (mem_pairsAt.1 he).2.2
    rw [h, dist_self] at this; linarith
  have uniq : ∀ b ∈ X, ∀ a ∈ X, ∀ a' ∈ X, dist b a = d' → dist b a' = d' →
      line b a = line b a' → a = a' := by
    intro b _ a ha a' ha' h1 h2 h3
    by_contra hne
    have := two_gen hd' h1 h2 h3 hne
    have := hX a ha a' ha'
    linarith
  have hfib : ∀ L ∈ linesF V,
      (((pairsAt X d').filter fun e => line e.1 e.2 = L).card : ℝ) ≤ 4 * q := by
    intro L _
    set F := (pairsAt X d').filter fun e => line e.1 e.2 = L with hF
    have hsub : F ⊆ (F.filter fun e => e.1 ∈ K L) ∪ (F.filter fun e => e.2 ∈ K L) := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      obtain ⟨h3, h4, h5⟩ := mem_pairsAt.1 h1
      rcases hcov L e.1 h3 e.2 h4 h5 h2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨he, h⟩)
    have c1 : (F.filter fun e => e.1 ∈ K L).card ≤ (K L).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro e he; exact (mem_filter.1 he).2
      · intro e he f hf hef
        obtain ⟨e1, e2⟩ := mem_filter.1 (mem_filter.1 he).1
        obtain ⟨f1, f2⟩ := mem_filter.1 (mem_filter.1 hf).1
        obtain ⟨e3, e4, e5⟩ := mem_pairsAt.1 e1
        obtain ⟨f3, f4, f5⟩ := mem_pairsAt.1 f1
        obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := f
        simp only at *
        subst hef
        rw [uniq a e3 b e4 b' f4 e5 f5 (e2.trans f2.symm)]
    have c2 : (F.filter fun e => e.2 ∈ K L).card ≤ (K L).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro e he; exact (mem_filter.1 he).2
      · intro e he f hf hef
        obtain ⟨e1, e2⟩ := mem_filter.1 (mem_filter.1 he).1
        obtain ⟨f1, f2⟩ := mem_filter.1 (mem_filter.1 hf).1
        obtain ⟨e3, e4, e5⟩ := mem_pairsAt.1 e1
        obtain ⟨f3, f4, f5⟩ := mem_pairsAt.1 f1
        obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := f
        simp only at *
        subst hef
        rw [dist_comm] at e5 f5
        rw [line_comm] at e2 f2
        rw [uniq b e4 a e3 a' f3 e5 f5 (e2.trans f2.symm)]
    have c3 : F.card ≤ (K L).card + (K L).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add c1 c2))
    have c4 : (F.card : ℝ) ≤ (K L).card + (K L).card := by exact_mod_cast c3
    have := hK L
    linarith
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc _ ≤ ∑ L ∈ linesF V, 4 * q := sum_le_sum hfib
    _ = (lines V).ncard * (4 * q) := by rw [sum_const, card_linesF, nsmul_eq_mul]
    _ ≤ m * (4 * q) := by gcongr
    _ = 4 * q * m := by ring

/-- pigeonhole with real bounds -/
lemma card_le_real {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β} {f : α → β}
    {c : ℝ} (hf : ∀ x ∈ s, f x ∈ t) (hc : ∀ y ∈ t, ((s.filter fun x => f x = y).card : ℝ) ≤ c) :
    (s.card : ℝ) ≤ t.card * c := by
  rw [card_eq_sum_card_fiberwise hf]
  push_cast
  calc _ ≤ ∑ y ∈ t, c := sum_le_sum hc
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The class of `a` at `b`: points of `Y` at distance `d` from `b` giving the same line. -/
noncomputable def cls (Y : Finset V) (d : ℝ) (b a : V) : Finset V :=
  open Classical in Y.filter fun x => dist b x = d ∧ line b x = line b a

lemma mem_cls {Y : Finset V} {d : ℝ} {b a x : V} :
    x ∈ cls Y d b a ↔ x ∈ Y ∧ dist b x = d ∧ line b x = line b a := by
  simp [cls]

/-- Points of `Y` other than `c` whose distance to `c` is not `d`. -/
noncomputable def bad (Y : Finset V) (d : ℝ) (c : V) : Finset V :=
  open Classical in Y.filter fun x => x ≠ c ∧ dist x c ≠ d

lemma mem_bad {Y : Finset V} {d : ℝ} {c x : V} :
    x ∈ bad Y d c ↔ x ∈ Y ∧ x ≠ c ∧ dist x c ≠ d := by
  simp [bad]

/-- There are many pairs in large classes. -/
lemma large_classes {Y : Finset V} {d q m s z : ℝ} (hd : 0 < d) (hq : MatchBound Y d q)
    (hq0 : 0 < q) (hm0 : 0 < m) (hm : ((lines V).ncard : ℝ) ≤ m)
    (hz : ∀ c ∈ Y, ((bad Y d c).card : ℝ) ≤ z)
    (hN : (Y.card : ℝ) / 2 ≤ Y.card - 1 - z) (hs0 : 0 ≤ s) (hs : 16 * m * q * s ≤ Y.card ^ 2) :
    ∃ B : Finset (V × V), (∀ e ∈ B, e ∈ pairsAt Y d ∧ s ≤ (cls Y d e.1 e.2).card) ∧
      (Y.card : ℝ) ^ 2 / 8 ≤ B.card := by
  classical
  choose K hK hcov using exists_cover hq hd
  set E := pairsAt Y d with hE
  -- number of ordered pairs at distance `d`
  have hEcard : (Y.card : ℝ) ^ 2 / 2 ≤ E.card := by
    have h1 : E.card = ∑ b ∈ Y, (E.filter fun e => e.1 = b).card :=
      card_eq_sum_card_fiberwise fun e he => (mem_pairsAt.1 he).1
    have h2 : ∀ b ∈ Y, (Y.card : ℝ) / 2 ≤ ((E.filter fun e => e.1 = b).card : ℝ) := by
      intro b hb
      have h3 : Y ⊆ insert b (bad Y d b ∪ (E.filter fun e => e.1 = b).image Prod.snd) := by
        intro x hx
        by_cases h : x = b
        · simp [h]
        · apply mem_insert_of_mem
          by_cases h' : dist x b = d
          · apply mem_union_right
            refine mem_image.2 ⟨(b, x), mem_filter.2 ⟨mem_pairsAt.2 ⟨hb, hx, ?_⟩, rfl⟩, rfl⟩
            rw [dist_comm]; exact h'
          · exact mem_union_left _ (mem_bad.2 ⟨hx, h, h'⟩)
      have h4 : Y.card ≤ (bad Y d b).card + (E.filter fun e => e.1 = b).card + 1 :=
        (card_le_card h3).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
      have h5 : (Y.card : ℝ) ≤ (bad Y d b).card + (E.filter fun e => e.1 = b).card + 1 := by
        exact_mod_cast h4
      have := hz b hb
      linarith
    rw [h1]; push_cast
    calc (Y.card : ℝ) ^ 2 / 2 = ∑ b ∈ Y, (Y.card : ℝ) / 2 := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum h2
  have hne : ∀ e ∈ E, e.1 ≠ e.2 := by
    intro e he h
    have := (mem_pairsAt.1 he).2.2
    rw [h, dist_self] at this; linarith
  set E1 := E.filter fun e => e.1 ∈ K (line e.1 e.2) with hE1
  have hhalf : E.card ≤ E1.card + E1.card := by
    have : E ⊆ E1 ∪ E1.image Prod.swap := by
      intro e he
      obtain ⟨h1, h2, h3⟩ := mem_pairsAt.1 he
      rcases hcov _ e.1 h1 e.2 h2 h3 rfl with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
      · apply mem_union_right
        refine mem_image.2 ⟨e.swap, mem_filter.2 ⟨mem_pairsAt.2 ⟨h2, h1, ?_⟩, ?_⟩, by simp⟩
        · rw [Prod.fst_swap, Prod.snd_swap, dist_comm]; exact h3
        · rw [Prod.fst_swap, Prod.snd_swap, line_comm]; exact h
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  refine ⟨E1.filter fun e => s ≤ (cls Y d e.1 e.2).card, ?_, ?_⟩
  · intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact ⟨(mem_filter.1 h1).1, h2⟩
  · have hsmall : ((E1.filter fun e => ¬ s ≤ (cls Y d e.1 e.2).card).card : ℝ) ≤
        (linesF V).card * (2 * q * s) := by
      apply card_le_real (f := fun e : V × V => line e.1 e.2)
      · intro e he
        exact mem_linesF (hne e (mem_filter.1 (mem_filter.1 he).1).1)
      · intro L _
        refine (card_le_real (t := K L) (f := fun e : V × V => e.1) (c := s) ?_ ?_).trans ?_
        · intro e he
          obtain ⟨h1, h2⟩ := mem_filter.1 he
          have := (mem_filter.1 (mem_filter.1 h1).1).2
          rwa [h2] at this
        · intro b _
          set F := ((E1.filter fun e => ¬ s ≤ (cls Y d e.1 e.2).card).filter
            fun e => line e.1 e.2 = L).filter fun e => e.1 = b with hF
          rcases F.eq_empty_or_nonempty with h0 | ⟨f, hf⟩
          · rw [h0]; simpa using hs0
          · have hf' := hf
            simp only [hF, mem_filter, not_le] at hf'
            obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := hf'
            have : F.card ≤ (cls Y d f.1 f.2).card := by
              apply card_le_card_of_injOn Prod.snd
              · intro e he
                have he' : e ∈ F := he
                simp only [hF, hE1, mem_filter] at he'
                obtain ⟨⟨⟨⟨k1, _⟩, _⟩, k2⟩, k3⟩ := he'
                obtain ⟨k4, k5, k6⟩ := mem_pairsAt.1 k1
                refine mem_cls.2 ⟨k5, ?_, ?_⟩
                · rw [h3, ← k3]; exact k6
                · rw [h2, h3, ← k3]; exact k2
              · intro e he g hg heg
                have k1 := (mem_filter.1 he).2
                have k2 := (mem_filter.1 hg).2
                exact Prod.ext (k1.trans k2.symm) heg
            have : (F.card : ℝ) ≤ (cls Y d f.1 f.2).card := by exact_mod_cast this
            linarith
        · exact mul_le_mul_of_nonneg_right (hK L) hs0
    have hsplit := card_filter_add_card_filter_not (s := E1)
      (fun e => s ≤ ((cls Y d e.1 e.2).card : ℝ))
    have hsplit : (((E1.filter fun e => s ≤ (cls Y d e.1 e.2).card).card : ℝ)) +
        (E1.filter fun e => ¬ s ≤ (cls Y d e.1 e.2).card).card = E1.card := by
      exact_mod_cast hsplit
    have hhalf : (E.card : ℝ) ≤ E1.card + E1.card := by exact_mod_cast hhalf
    rw [card_linesF] at hsmall
    have : ((lines V).ncard : ℝ) * (2 * q * s) ≤ m * (2 * q * s) := by gcongr
    nlinarith

set_option maxHeartbeats 1000000 in
/-- Lemma 6. -/
lemma lemma6 {Y : Finset V} {d q m s z : ℝ} (hd : 0 < d)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ 2 * d) (hq : MatchBound Y d q)
    (hq0 : 0 < q) (hm0 : 0 < m) (hm : ((lines V).ncard : ℝ) ≤ m)
    (hz : ∀ c ∈ Y, ((bad Y d c).card : ℝ) ≤ z)
    (hY0 : 0 < Y.card)
    (hN : (Y.card : ℝ) / 2 ≤ Y.card - 1 - z) (hs4 : 4 ≤ s) (hs : 16 * m * q * s ≤ Y.card ^ 2) :
    Y.card * ((s - 1) * (s - 2)) ≤ 32 * m * z := by
  classical
  obtain ⟨B, hB, hBcard⟩ := large_classes hd hq hq0 hm0 hm hz hN (by linarith) hs
  have hY0' : (0 : ℝ) < Y.card := by exact_mod_cast hY0
  -- triples `((b, c), c')` with `c ≠ c'` in one large class at `b`
  let T : Finset ((_ : V × V) × V) := B.sigma fun e => (cls Y d e.1 e.2).erase e.2
  have hself : ∀ e ∈ B, e.2 ∈ cls Y d e.1 e.2 := by
    intro e he
    obtain ⟨_, h2, h3⟩ := mem_pairsAt.1 (hB e he).1
    exact mem_cls.2 ⟨h2, h3, rfl⟩
  have hTcard : (Y.card : ℝ) ^ 2 / 8 * (s - 1) ≤ T.card := by
    rw [card_sigma]; push_cast
    calc (Y.card : ℝ) ^ 2 / 8 * (s - 1) ≤ B.card * (s - 1) := by
          apply mul_le_mul_of_nonneg_right hBcard; linarith
      _ = ∑ e ∈ B, (s - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply sum_le_sum
          intro e he
          have h1 := card_erase_add_one (hself e he)
          have h1 : (((cls Y d e.1 e.2).erase e.2).card : ℝ) + 1 = (cls Y d e.1 e.2).card := by
            exact_mod_cast h1
          have := (hB e he).2
          linarith
  have hT : ∀ x ∈ T, x.1 ∈ B ∧ x.2 ≠ x.1.2 ∧ x.2 ∈ cls Y d x.1.1 x.1.2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    exact ⟨h1, mem_erase.1 h2⟩
  -- pigeonhole
  have hmaps : ∀ x ∈ T, (x.1.1, line x.1.2 x.2) ∈ Y ×ˢ linesF V := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hT x hx
    exact mem_product.2 ⟨(mem_pairsAt.1 (hB _ h1).1).1, mem_linesF h2.symm⟩
  have hTpos : (0 : ℝ) < T.card := by
    have : 0 < (Y.card : ℝ) ^ 2 / 8 * (s - 1) := mul_pos (by positivity) (by linarith)
    linarith
  obtain ⟨x₀, hx₀⟩ := card_pos.1 (show 0 < T.card by exact_mod_cast hTpos)
  obtain ⟨⟨b, M⟩, -, hmax⟩ := exists_max_image (Y ×ˢ linesF V)
    (fun y => (T.filter fun x => (x.1.1, line x.1.2 x.2) = y).card) ⟨_, hmaps x₀ hx₀⟩
  have hbM : (Y.card : ℝ) * (s - 1) ≤
      8 * m * (T.filter fun x => (x.1.1, line x.1.2 x.2) = (b, M)).card := by
    have h1 := card_le_real (c := ((T.filter fun x => (x.1.1, line x.1.2 x.2) = (b, M)).card : ℝ))
      hmaps (fun y hy => by exact_mod_cast hmax y hy)
    rw [card_product, card_linesF] at h1
    push_cast at h1
    set w : ℝ := ((T.filter fun x => (x.1.1, line x.1.2 x.2) = (b, M)).card : ℝ) with hw
    have hw0 : 0 ≤ w := Nat.cast_nonneg _
    have h2 : (Y.card : ℝ) * (lines V).ncard * w ≤ Y.card * m * w := by gcongr
    have h3 : (Y.card : ℝ) * (Y.card * (s - 1)) ≤ Y.card * (8 * m * w) := by nlinarith
    exact le_of_mul_le_mul_left h3 hY0'
  -- the pairs `(c, c')`
  set R : Finset (V × V) := (T.filter fun x => (x.1.1, line x.1.2 x.2) = (b, M)).image
    fun x => (x.1.2, x.2) with hR
  have hRcard : R.card = (T.filter fun x => (x.1.1, line x.1.2 x.2) = (b, M)).card := by
    apply card_image_of_injOn
    rintro ⟨⟨a1, a2⟩, a3⟩ ha ⟨⟨b1, b2⟩, b3⟩ hb hab
    have ha := (mem_filter.1 ha).2
    have hb := (mem_filter.1 hb).2
    simp only [Prod.mk.injEq] at *
    obtain ⟨rfl, rfl⟩ := hab
    rw [ha.1, hb.1]
  have hRm : ∀ r ∈ R, r.1 ∈ Y ∧ r.2 ∈ Y ∧ dist b r.1 = d ∧ dist b r.2 = d ∧ r.1 ≠ r.2 ∧
      line b r.2 = line b r.1 ∧ line r.1 r.2 = M ∧ s ≤ (cls Y d b r.1).card := by
    intro r hr
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, hx, rfl⟩ := mem_image.1 hr
    obtain ⟨hx, he⟩ := mem_filter.1 hx
    obtain ⟨h1, h2, h3⟩ := hT _ hx
    obtain ⟨h4, h5⟩ := hB _ h1
    obtain ⟨_, h6, h7⟩ := mem_pairsAt.1 h4
    obtain ⟨h8, h9, h10⟩ := mem_cls.1 h3
    simp only [Prod.mk.injEq] at *
    obtain ⟨rfl, e2⟩ := he
    exact ⟨h6, h8, h7, h9, h2.symm, h10, e2, h5⟩
  -- a point at distance `d` from both `c`, `c'` lies on `M`
  have hM2 : ∀ r ∈ R, dist r.1 r.2 = 2 * d := by
    intro r hr
    obtain ⟨_, _, h3, h4, h5, h6, _, _⟩ := hRm r hr
    exact two_gen hd h3 h4 h6.symm h5
  -- `M` meets a class only in the pair itself
  have hmeet : ∀ r ∈ R, ∀ x ∈ cls Y d b r.1, x ∈ M → x = r.1 ∨ x = r.2 := by
    intro r hr x hx hxM
    obtain ⟨_, _, h3, h4, h5, h6, h7, _⟩ := hRm r hr
    obtain ⟨_, x2, x3⟩ := mem_cls.1 hx
    by_contra hc
    push Not at hc
    have d1 := two_gen hd h3 x2 x3.symm hc.1.symm
    have d2 := two_gen hd h4 x2 (h6.trans x3.symm) hc.2.symm
    rw [← h7, mem_line, d1, d2, hM2 r hr] at hxM
    rcases hxM with h | h | h <;> linarith
  have hinM : ∀ r ∈ R, r.1 ∈ M ∧ r.2 ∈ M := by
    intro r hr
    obtain ⟨_, _, _, _, _, _, h7, _⟩ := hRm r hr
    rw [← h7]; exact ⟨left_mem _ _, right_mem _ _⟩
  let U : Finset V := Y.filter fun v => v ∉ M ∧ ∃ r ∈ R, v ∈ cls Y d b r.1
  -- lower bound for `U`
  have hU1 : (R.card : ℝ) * (s - 2) ≤ 2 * U.card := by
    let W : Finset ((_ : V × V) × V) := R.sigma fun r => (cls Y d b r.1).filter fun x => x ∉ M
    have w1 : (R.card : ℝ) * (s - 2) ≤ W.card := by
      rw [card_sigma]; push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro r hr
      have h1 : cls Y d b r.1 ⊆ ((cls Y d b r.1).filter fun x => x ∉ M) ∪ {r.1, r.2} := by
        intro x hx
        by_cases h : x ∈ M
        · apply mem_union_right
          rcases hmeet r hr x hx h with h | h <;> simp [h]
        · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_le_two _))
      have h2 : ((cls Y d b r.1).card : ℝ) ≤
          ((cls Y d b r.1).filter fun x => x ∉ M).card + 2 := by exact_mod_cast h2
      have := (hRm r hr).2.2.2.2.2.2.2
      linarith
    have w2 : (W.card : ℝ) ≤ U.card * 2 := by
      apply card_le_real (f := fun x => x.2)
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_sigma.1 hx
        obtain ⟨h2, h3⟩ := mem_filter.1 h2
        exact mem_filter.2 ⟨(mem_cls.1 h2).1, h3, x.1, h1, h2⟩
      · intro v _
        set F := W.filter fun x => x.2 = v with hF
        rcases F.eq_empty_or_nonempty with h0 | ⟨f, hf⟩
        · rw [h0]; simp
        · have key : F ⊆ {⟨f.1, v⟩, ⟨(f.1.2, f.1.1), v⟩} := by
            intro g hg
            obtain ⟨f1, f2⟩ := mem_filter.1 hf
            obtain ⟨g1, g2⟩ := mem_filter.1 hg
            obtain ⟨f3, f4⟩ := mem_sigma.1 f1
            obtain ⟨g3, g4⟩ := mem_sigma.1 g1
            have f5 := mem_cls.1 (mem_filter.1 f4).1
            have g5 := mem_cls.1 (mem_filter.1 g4).1
            rw [f2] at f5
            rw [g2] at g5
            have hL : line b g.1.1 = line b f.1.1 := g5.2.2.symm.trans f5.2.2
            obtain ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := hRm _ g3
            have m1 := hmeet _ f3 g.1.1 (mem_cls.2 ⟨a1, a3, hL⟩) (hinM _ g3).1
            have m2 := hmeet _ f3 g.1.2 (mem_cls.2 ⟨a2, a4, a6.trans hL⟩) (hinM _ g3).2
            have k : g.1 = f.1 ∨ g.1 = (f.1.2, f.1.1) := by
              rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
              · exact absurd (m1.trans m2.symm) a5
              · exact Or.inl (Prod.ext m1 m2)
              · exact Or.inr (Prod.ext m1 m2)
              · exact absurd (m1.trans m2.symm) a5
            rcases k with k | k
            · exact mem_insert.2 (Or.inl (Sigma.ext k (heq_of_eq g2)))
            · exact mem_insert.2 (Or.inr (mem_singleton.2 (Sigma.ext k (heq_of_eq g2))))
          have := (card_le_card key).trans card_le_two
          exact_mod_cast this
    linarith
  -- upper bound for `U`
  have hU2 : (R.card : ℝ) * U.card ≤ R.card * (2 * z) := by
    have h1 : ∀ r ∈ R, (U.card : ℝ) ≤ 2 * z := by
      intro r hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hRm r hr
      have hsub : U ⊆ bad Y d r.1 ∪ bad Y d r.2 := by
        intro v hv
        obtain ⟨v1, v2, _⟩ := mem_filter.1 hv
        have n1 : v ≠ r.1 := fun h => v2 (h ▸ (hinM r hr).1)
        have n2 : v ≠ r.2 := fun h => v2 (h ▸ (hinM r hr).2)
        by_cases e1 : dist v r.1 = d
        · by_cases e2 : dist v r.2 = d
          · exfalso; apply v2
            rw [← h7, mem_line, dist_comm r.1 v, dist_comm r.2 v, e1, e2, hM2 r hr]
            left; ring
          · exact mem_union_right _ (mem_bad.2 ⟨v1, n2, e2⟩)
        · exact mem_union_left _ (mem_bad.2 ⟨v1, n1, e1⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have : (U.card : ℝ) ≤ (bad Y d r.1).card + (bad Y d r.2).card := by exact_mod_cast this
      have := hz _ h1
      have := hz _ h2
      linarith
    rcases R.eq_empty_or_nonempty with h0 | ⟨r, hr⟩
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (h1 r hr) (Nat.cast_nonneg _)
  rw [← hRcard] at hbM
  have hRpos : (0 : ℝ) < R.card := by
    have : 0 < (Y.card : ℝ) * (s - 1) := mul_pos hY0' (by linarith)
    by_contra hc
    have : (R.card : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [this] at hbM; linarith
  have hU3 : (U.card : ℝ) ≤ 2 * z := le_of_mul_le_mul_left hU2 hRpos
  calc (Y.card : ℝ) * ((s - 1) * (s - 2)) = Y.card * (s - 1) * (s - 2) := by ring
    _ ≤ 8 * m * R.card * (s - 2) := mul_le_mul_of_nonneg_right hbM (by linarith)
    _ = 8 * m * (R.card * (s - 2)) := by ring
    _ ≤ 8 * m * (4 * z) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = 32 * m * z := by ring

end CCExt
