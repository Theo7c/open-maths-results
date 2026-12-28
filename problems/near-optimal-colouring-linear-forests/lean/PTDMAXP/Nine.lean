import PTDMAXP.NineDefs

/-! # Proof of Theorem 1 and Corollary 2 -/

namespace PTDMAX
open SimpleGraph

variable {q : ℕ}

instance : Finite (Leaf q) := (List.finite_length_eq (Fin q) q).to_subtype

instance : Finite (Node q) :=
  ((List.finite_length_le (Fin q) q).subset fun _ h => h.2).to_subtype

theorem adj_lr {x : Leaf q} {c : Node q} : (treeGraph q).Adj (.inl x) (.inr c) ↔ c.1 <:+ x.1 :=
  Iff.rfl
theorem adj_rl {x : Leaf q} {c : Node q} : (treeGraph q).Adj (.inr c) (.inl x) ↔ c.1 <:+ x.1 :=
  Iff.rfl
theorem adj_ll {x y : Leaf q} : ¬ (treeGraph q).Adj (.inl x) (.inl y) := id
theorem adj_rr {c d : Node q} :
    (treeGraph q).Adj (.inr c) (.inr d) ↔ c ≠ d ∧ c.1.tail = d.1.tail := Iff.rfl

/-- Siblings have the same depth. -/
theorem length_eq {c d : Node q} (h : c.1.tail = d.1.tail) : c.1.length = d.1.length := by
  have h1 := congrArg List.length h
  have h2 := List.length_pos_iff.2 c.2.1
  have h3 := List.length_pos_iff.2 d.2.1
  simp only [List.length_tail] at h1
  omega

/-- No leaf is below two different siblings. -/
theorem no_common_leaf {c d : Node q} {x : Leaf q} (h : c.1.tail = d.1.tail)
    (hc : c.1 <:+ x.1) (hd : d.1 <:+ x.1) : c = d :=
  Subtype.ext ((List.suffix_of_suffix_length_le hc hd (length_eq h).le).eq_of_length (length_eq h))

/-- A triangle consists of `y`-vertices of siblings. -/
theorem triangle {a b c : Leaf q ⊕ Node q} (hab : (treeGraph q).Adj a b)
    (hac : (treeGraph q).Adj a c) (hbc : (treeGraph q).Adj b c) :
    ∃ a' b' : Node q, a = .inr a' ∧ b = .inr b' ∧ a'.1.tail = b'.1.tail := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact (adj_ll hab).elim
  · exact (adj_ll hab).elim
  · exact (adj_ll hac).elim
  · exact (hbc.1 (no_common_leaf hbc.2 hab hac)).elim
  · exact (adj_ll hbc).elim
  · exact (hac.1 (no_common_leaf hac.2 hab hbc)).elim
  · exact (hab.1 (no_common_leaf hab.2 hac hbc)).elim
  · exact ⟨a, b, rfl, rfl, hab.2⟩

theorem diamondFree (q : ℕ) : IndFree diamond (treeGraph q) := by
  rintro ⟨f⟩
  have h : ∀ i j, (treeGraph q).Adj (f i) (f j) ↔ diamond.Adj i j := fun i j => f.map_adj_iff
  have e : ∀ i j, diamond.Adj i j ↔ (i ≠ j ∧ ¬ (i.val = 0 ∧ j.val = 1) ∧
    ¬ (i.val = 1 ∧ j.val = 0)) := by rw [diamond_eq]; exact fun _ _ => Iff.rfl
  obtain ⟨a, c, ha, hc, hac⟩ := triangle (a := f 0) (b := f 2) (c := f 3)
    ((h _ _).2 ((e _ _).2 (by decide))) ((h _ _).2 ((e _ _).2 (by decide)))
    ((h _ _).2 ((e _ _).2 (by decide)))
  obtain ⟨b, c', hb, hc', hbc⟩ := triangle (a := f 1) (b := f 2) (c := f 3)
    ((h _ _).2 ((e _ _).2 (by decide))) ((h _ _).2 ((e _ _).2 (by decide)))
    ((h _ _).2 ((e _ _).2 (by decide)))
  obtain rfl : c = c' := Sum.inr_injective (hc.symm.trans hc')
  have hne : a ≠ b := by
    rintro rfl
    exact absurd (f.injective (ha.trans hb.symm)) (by decide)
  have : (treeGraph q).Adj (f 0) (f 1) := by
    rw [ha, hb]; exact ⟨hne, hac.trans hbc.symm⟩
  exact ((e 0 1).1 ((h _ _).1 this)).2.1 ⟨rfl, rfl⟩

/-! ### Clique number -/

/-- The child `i` of the node `v`. -/
def child (v : List (Fin q)) (hv : v.length < q) (i : Fin q) : Node q :=
  ⟨i :: v, by simp, by simpa using hv⟩

theorem child_inj {v : List (Fin q)} {hv : v.length < q} {i j : Fin q}
    (h : child v hv i = child v hv j) : i = j := by
  have := congrArg Subtype.val h
  simpa [child] using this

theorem cliqueNum_eq (hq : 2 ≤ q) : (treeGraph q).cliqueNum = q := by
  classical
  have := Fintype.ofFinite (Leaf q ⊕ Node q)
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (treeGraph q).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_contra hlt
    push Not at hlt
    have key : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        ∃ a' b' : Node q, a = .inr a' ∧ b = .inr b' ∧ a'.1.tail = b'.1.tail := by
      intro a ha b hb hab
      obtain ⟨c, hc, hca⟩ : ∃ c ∈ s, c ∉ ({a, b} : Finset _) :=
        Finset.exists_mem_notMem_of_card_lt_card
          (lt_of_le_of_lt (Finset.card_le_two) (lt_of_le_of_lt hq hlt))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hca
      exact triangle (hs.isClique ha hb hab) (hs.isClique ha hc (Ne.symm hca.1))
        (hs.isClique hb hc (Ne.symm hca.2))
    let g : Leaf q ⊕ Node q → Fin q := fun a => match a with
      | .inl _ => ⟨0, by omega⟩
      | .inr c => c.1.head c.2.1
    have hle : s.card ≤ (Finset.univ : Finset (Fin q)).card := by
      refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
      intro a ha b hb hg
      by_contra hab
      obtain ⟨a', b', rfl, rfl, ht⟩ := key a ha b hb hab
      apply hab
      congr 1
      apply Subtype.ext
      rw [← List.cons_head_tail a'.2.1, ← List.cons_head_tail b'.2.1, ht]
      exact congrArg (· :: _) hg
    simp at hle
    omega
  · have h0 : ([] : List (Fin q)).length < q := by simp; omega
    let s : Finset (Leaf q ⊕ Node q) := Finset.univ.image fun i => .inr (child [] h0 i)
    have hc : s.card = q := by
      rw [Finset.card_image_of_injective _ fun i j h => child_inj (Sum.inr_injective h)]
      simp
    calc q = s.card := hc.symm
      _ ≤ _ := IsClique.card_le_cliqueNum (by
        intro a ha b hb hab
        simp only [s, Finset.coe_image, Set.mem_image] at ha hb
        obtain ⟨i, -, rfl⟩ := ha
        obtain ⟨j, -, rfl⟩ := hb
        exact ⟨fun h => hab (congrArg _ h), rfl⟩)

/-! ### Chromatic number -/

theorem colorable_succ (q : ℕ) : (treeGraph q).Colorable (q + 1) := by
  refine ⟨Coloring.mk (fun a => match a with
    | .inl _ => Fin.last q
    | .inr c => (c.1.head c.2.1).castSucc) ?_⟩
  rintro (x | c) (y | d) h
  · exact (adj_ll h).elim
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · intro he
    apply h.1
    apply Subtype.ext
    rw [← List.cons_head_tail c.2.1, ← List.cons_head_tail d.2.1, h.2]
    exact congrArg (· :: _) (Fin.castSucc_injective _ he)

open scoped Classical in
/-- The colours on the leaf vertices below the node `v`. -/
noncomputable def below (f : (treeGraph q).Coloring (Fin q)) (v : List (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter fun b => ∃ x : Leaf q, v <:+ x.1 ∧ f (.inl x) = b

theorem mem_below {f : (treeGraph q).Coloring (Fin q)} {v : List (Fin q)} {b : Fin q} :
    b ∈ below f v ↔ ∃ x : Leaf q, v <:+ x.1 ∧ f (.inl x) = b := by simp [below]

theorem below_card (f : (treeGraph q).Coloring (Fin q)) (h : ℕ) :
    ∀ v : List (Fin q), v.length + h = q → h + 1 ≤ (below f v).card := by
  induction h with
  | zero =>
    intro v hv
    exact Finset.card_pos.2 ⟨f (.inl ⟨v, hv⟩), mem_below.2 ⟨_, List.suffix_rfl, rfl⟩⟩
  | succ h ih =>
    intro v hv
    have hv' : v.length < q := by omega
    by_contra hlt
    have hchild : ∀ i : Fin q, below f (i :: v) = below f v := by
      intro i
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨x, hx, rfl⟩ := mem_below.1 hb
        exact mem_below.2 ⟨x, (List.suffix_cons i v).trans hx, rfl⟩
      · have := ih (i :: v) (by simp; omega)
        omega
    have hinj : Function.Injective fun i : Fin q => f (.inr (child v hv' i)) := by
      intro i j hij
      by_contra hne
      exact f.valid (v := .inr (child v hv' i)) (w := .inr (child v hv' j))
        ⟨fun h => hne (child_inj h), rfl⟩ hij
    have hne : (below f (⟨0, by omega⟩ :: v)).Nonempty :=
      Finset.card_pos.1 (lt_of_lt_of_le (Nat.succ_pos h) (ih _ (by simp; omega)))
    obtain ⟨b, hb⟩ := hne
    rw [hchild] at hb
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.1 hinj b
    rw [← hchild i] at hb
    obtain ⟨x, hx, hxb⟩ := mem_below.1 hb
    exact f.valid (v := .inl x) (w := .inr (child v hv' i)) hx (hxb.trans hi.symm)

theorem not_colorable (q : ℕ) : ¬ (treeGraph q).Colorable q := by
  rintro ⟨f⟩
  have h1 := below_card f q [] (by simp)
  have h2 := Finset.card_le_univ (below f [])
  simp at h2
  omega

theorem chromaticNumber_eq (q : ℕ) :
    (treeGraph q).chromaticNumber = ((q + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm (colorable_succ q).chromaticNumber_le
  by_contra hlt
  rw [not_le] at hlt
  apply not_colorable q
  apply chromaticNumber_le_iff_colorable.1
  exact Order.le_of_lt_add_one (by exact_mod_cast hlt)

/-! ### No induced `P_9` -/

/-- Paper (A): after `y_c, x, y_d` with `d` strictly below `c`, an induced path has at most one
further vertex. -/
theorem stepA {c d : Node q} {u w : Leaf q ⊕ Node q} (hcd : c.1 <:+ d.1) (hne : c ≠ d)
    (hbu : (treeGraph q).Adj (.inr d) u) (huw : (treeGraph q).Adj u w)
    (hau : ¬ (treeGraph q).Adj (.inr c) u) (haw : ¬ (treeGraph q).Adj (.inr c) w)
    (hbw : ¬ (treeGraph q).Adj (.inr d) w) (hbw' : (.inr d : Leaf q ⊕ Node q) ≠ w) : False := by
  rcases u with u | e
  · exact hau (hcd.trans hbu)
  · have hce : c.1 <:+ e.1 := by
      have h1 : c.1 <:+ d.1.tail := by
        rcases d with ⟨_ | ⟨i, l⟩, h⟩
        · exact (h.1 rfl).elim
        · rcases List.suffix_cons_iff.1 hcd with h2 | h2
          · exact (hne (Subtype.ext h2)).elim
          · exact h2
      rw [hbu.2] at h1
      exact h1.trans (List.tail_suffix _)
    rcases w with w | g
    · exact haw (hce.trans huw)
    · exact hbw ⟨fun h => hbw' (congrArg _ h), hbu.2.trans huw.2⟩

theorem pathFree (q : ℕ) : IndFree (pathGraph 9) (treeGraph q) := by
  rintro ⟨f⟩
  have adj : ∀ i j : Fin 9, (treeGraph q).Adj (f i) (f j) ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := fun i j => by
    rw [← pathGraph_adj]; exact f.map_adj_iff
  have inj : ∀ i j : Fin 9, f i = f j → i = j := fun i j h => f.injective h
  -- positions `s, i, t, u, w` along the path, in either direction
  have fwd : ∀ (s i t u w : Fin 9) (x : Leaf q) (c d : Node q), f i = .inl x → f s = .inr c →
      f t = .inr d → c.1 <:+ d.1 →
      (s ≠ t ∧ t ≠ w ∧ (t.val + 1 = u.val ∨ u.val + 1 = t.val) ∧
        (u.val + 1 = w.val ∨ w.val + 1 = u.val) ∧ ¬ (s.val + 1 = u.val ∨ u.val + 1 = s.val) ∧
        ¬ (s.val + 1 = w.val ∨ w.val + 1 = s.val) ∧
        ¬ (t.val + 1 = w.val ∨ w.val + 1 = t.val)) → False := by
    rintro s i t u w x c d - hs ht hcd ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine stepA (u := f u) (w := f w) hcd ?_ ?_ ((adj _ _).2 h4) ?_ ?_ ?_ ?_
    · rintro rfl; exact h1 (inj _ _ (hs.trans ht.symm))
    · rw [← ht]; exact (adj _ _).2 h3
    · rw [← hs]; exact fun h => h5 ((adj _ _).1 h)
    · rw [← hs]; exact fun h => h6 ((adj _ _).1 h)
    · rw [← ht]; exact fun h => h7 ((adj _ _).1 h)
    · rw [← ht]; exact fun h => h2 (inj _ _ h)
  -- an interior leaf vertex with two further vertices on each side is impossible
  have mid : ∀ s0 s1 s i t t1 t2 : Fin 9, s0.val + 1 = s1.val → s1.val + 1 = s.val →
      s.val + 1 = i.val → i.val + 1 = t.val → t.val + 1 = t1.val → t1.val + 1 = t2.val →
      ∃ c : Node q, f i = .inr c := by
    intro s0 s1 s i t t1 t2 h1 h2 h3 h4 h5 h6
    rcases hi : f i with x | c
    swap
    · exact ⟨c, rfl⟩
    exfalso
    have hs := (adj i s).2 (by omega)
    have ht := (adj i t).2 (by omega)
    rw [hi] at hs ht
    rcases hs' : f s with y | c
    · rw [hs'] at hs; exact adj_ll hs
    rcases ht' : f t with y | d
    · rw [ht'] at ht; exact adj_ll ht
    rw [hs'] at hs
    rw [ht'] at ht
    have hst : s ≠ t := fun h => by have := congrArg Fin.val h; omega
    rcases List.suffix_or_suffix_of_suffix hs ht with h | h
    · refine fwd s i t t1 t2 x c d hi hs' ht' h ⟨hst, fun h => ?_, ?_⟩
      · have := congrArg Fin.val h; omega
      · omega
    · refine fwd t i s s1 s0 x d c hi ht' hs' h ⟨hst.symm, fun h => ?_, ?_⟩
      · have := congrArg Fin.val h; omega
      · omega
  obtain ⟨a, ha⟩ := mid 0 1 2 3 4 5 6 rfl rfl rfl rfl rfl rfl
  obtain ⟨b, hb⟩ := mid 1 2 3 4 5 6 7 rfl rfl rfl rfl rfl rfl
  obtain ⟨c, hc⟩ := mid 2 3 4 5 6 7 8 rfl rfl rfl rfl rfl rfl
  have hab := (adj 3 4).2 (by decide)
  have hbc := (adj 4 5).2 (by decide)
  have hac : ¬ (treeGraph q).Adj (f 3) (f 5) := fun h => absurd ((adj 3 5).1 h) (by decide)
  rw [ha, hb] at hab
  rw [hb, hc] at hbc
  rw [ha, hc] at hac
  refine hac ⟨?_, hab.2.trans hbc.2⟩
  rintro rfl
  exact absurd (inj 3 5 (ha.trans hc.symm)) (by decide)

/-! ### The theorems -/

theorem theorem1Explicit : Theorem1Explicit := fun q hq =>
  ⟨inferInstance, pathFree q, diamondFree q, cliqueNum_eq hq, chromaticNumber_eq q⟩

theorem theorem1 : Theorem1 := fun q hq => ⟨_, inferInstance, treeGraph q, (theorem1Explicit q hq).2⟩

theorem diamond_isIndContained {n : ℕ} (hn : 4 ≤ n) :
    diamond.IsIndContained (cliqueMinusEdge n) := by
  rw [diamond_eq]
  refine ⟨⟨Fin.castLEEmb hn, ?_⟩⟩
  intro a b
  simp [cliqueMinusEdge]

theorem corollary2General : Corollary2General := by
  rintro n hn W H hH ⟨c, hc⟩
  obtain ⟨V, hV, G, h9, hd, hω, hχ⟩ := theorem1 (max c 2) (le_max_right _ _)
  have h := hc V G ⟨fun h => h9 (hH.trans h), fun h => hd ((diamond_isIndContained hn).trans h)⟩
  rw [hω, hχ, Nat.cast_le] at h
  omega

theorem path_isIndContained {s t : ℕ} (h : s ≤ t) : (pathGraph s).IsIndContained (pathGraph t) := by
  refine ⟨⟨Fin.castLEEmb h, ?_⟩⟩
  intro a b
  simp [pathGraph_adj]

theorem corollary2 : Corollary2 := by
  intro t ht
  have h := corollary2General 4 le_rfl _ (pathGraph t) (path_isIndContained ht)
  rwa [← diamond_eq] at h

theorem corollary2Forest : Corollary2Forest := by
  rintro n hn W H k m ⟨e⟩ ⟨i, hi⟩
  refine corollary2General n hn W H (IsIndContained.trans ?_ ⟨e.symm.toEmbedding⟩)
  refine (path_isIndContained hi).trans ⟨⟨⟨fun a => ⟨i, a⟩, fun a b h => ?_⟩, ?_⟩⟩
  · simpa using h
  · intro a b
    change (i = i ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ↔ _
    simp [pathGraph_adj]

end PTDMAX

#print axioms PTDMAX.theorem1Explicit
#print axioms PTDMAX.theorem1
#print axioms PTDMAX.corollary2
#print axioms PTDMAX.corollary2General
#print axioms PTDMAX.corollary2Forest
