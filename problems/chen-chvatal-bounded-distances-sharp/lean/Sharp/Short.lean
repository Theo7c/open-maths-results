import Sharp.Cross

/-! Counting the positive-short-degree part of the near-equilateral set.
The minimum used for heads and the minimum used for leaves can be different. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u
variable {V : Type u} [MetricSpace V]
variable {D : Finset ℝ} {X T : Finset V} {d r : ℝ} {L : Set V}

variable {U : Finset V}

def Plenty (T : Finset V) (d : ℝ) (u a : V) :=
  sz (short T d u) / 2 ≤ sz (wit T d u a)

def Directed (T : Finset V) (d : ℝ) (L : Set V) (u a : V) :=
  Active T d L u a ∧ Plenty T d u a ∧ Plenty T d a u ∧
    sz (short T d a) ≤ sz (short T d u)

structure Positive (T U : Finset V) (d r : ℝ) : Prop where
  sub : U ⊆ T
  pos : ∀ u ∈ U, 0 < sz (short T d u)
  good : ∀ u ∈ U, Good T d r u

lemma Positive.inter (H : Positive T U d r) (hr : 1 ≤ r) {u : V} (hu : u ∈ U) :
    sz (mid T d u) ≤ 2 * r * sz (short T d u) := by
  have h1 := H.pos u hu
  have hn : 1 ≤ (short T d u).card := card_pos.mpr (card_pos.mp (Nat.cast_pos.mp h1))
  have h : 1 ≤ sz (short T d u) := by unfold sz; exact_mod_cast hn
  have h2 := H.good u hu
  unfold Good at h2
  nlinarith

lemma plentiful {u : V} (H : Positive T U d r) (hu : u ∈ U)
    (hmiss : ∀ x ∈ T, sz (miss T d x) ≤ 3*r^3) :
    sz (U.filter fun a => ¬ Plenty T d u a) ≤ 6*r^3 := by
  let S := short T d u
  let P : V → V → Prop := fun a x => dist a x ≠ d
  have hsum : ∑ a ∈ U, sz (row S P a) ≤ 6*r^3 * (sz S/2) := by
    rw [row_flip]
    have he : ∀ x ∈ S, sz (row U (fun x a => P a x) x) ≤ 3*r^3 := by
      intro x hx
      refine (sz_mono ?_).trans (hmiss x (mem_short.mp hx).1)
      intro a ha
      obtain ⟨ha,he⟩ := mem_row.mp ha
      exact mem_miss.mpr ⟨H.sub ha,by rw [dist_comm]; exact he⟩
    exact (total he).trans (by apply le_of_eq; ring)
  apply count_high (f := fun a => sz (row S P a)) (fun _ _ => sz0 _)
    (half_pos (H.pos u hu)) hsum
  intro a _ ha
  have hsub : S ⊆ wit T d u a ∪ row S P a := by
    intro x hx
    by_cases h : dist a x = d
    · exact mem_union_left _ (mem_wit.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_row.mpr ⟨hx,h⟩)
  have h1 := (sz_mono hsub).trans (sz_union _ _)
  have h2 : sz (wit T d u a) < sz S/2 := not_le.mp ha
  linarith

variable [Fintype V]

lemma incoming (H : Positive T U d r) (hr : 1 ≤ r) (hd : 0 < d)
    (hT : Dia T d) {a : V} (ha : a ∈ U) :
    sz (row U (Directed T d L) a) ≤ 5*r := by
  let A := row U (Directed T d L) a
  rcases A.eq_empty_or_nonempty with h0 | h0
  · change sz A ≤ _
    rw [h0]
    simp only [sz,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨v,hv,hmin⟩ := exists_min_image A (fun u => sz (short T d u)) h0
  obtain ⟨hvU,ev⟩ := mem_row.mp hv
  have ht := H.pos v hvU
  have hp : sz (A.erase v) * (sz (short T d v) / 2) ≤ sz (mid T d v) := by
    apply packing (W := fun u => wit T d u a)
    · intro u hu
      obtain ⟨hn,hu⟩ := mem_erase.mp hu
      exact wit_leaf hd hT (H.sub hvU) (mem_row.mp hu).2.1.1.rev ev.1.1.rev hn
    · intro u hu
      have h := (mem_erase.mp hu).2
      exact (div_le_div_of_nonneg_right (hmin u h) (by norm_num : (0:ℝ) ≤ 2)).trans
        (mem_row.mp h).2.2.2.1
    · intro u hu w hw x hx hy
      obtain ⟨huU,eu⟩ := mem_row.mp (mem_erase.mp hu).2
      obtain ⟨hwU,ew⟩ := mem_row.mp (mem_erase.mp hw).2
      exact wit_disjoint hd hT (H.sub huU) (H.sub ha) (H.sub hwU) (H.sub ha)
        eu.1.rev ew.1.rev hx hy
  have hc : sz (A.erase v) ≤ 4*r := by
    apply le_of_mul_le_mul_right _ (half_pos ht)
    exact (hp.trans (H.inter hr hvU)).trans (by apply le_of_eq; ring)
  have hadd : sz (A.erase v) + 1 = sz A := by
    unfold sz
    exact_mod_cast card_erase_add_one hv
  change sz A ≤ _
  linarith

def heads (U T : Finset V) (d : ℝ) (L : Set V) :=
  U.filter fun u => ∃ a ∈ U, Directed T d L u a

omit [Fintype V] in
lemma mem_heads {u : V} : u ∈ heads U T d L ↔
    u ∈ U ∧ ∃ a ∈ U, Directed T d L u a := mem_filter

lemma head_count (H : Positive T U d r) (hr : 1 ≤ r) (hd : 0 < d)
    (hT : Dia T d) (L : Set V) :
    sz (heads U T d L) ≤ 10*r := by
  let A := heads U T d L
  rcases A.eq_empty_or_nonempty with h0 | h0
  · change sz A ≤ _
    rw [h0]
    simp only [sz,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨p,hp,hmin⟩ := exists_min_image A (fun u => sz (short T d u)) h0
  have : Nonempty V := ⟨p⟩
  have Hpick : ∀ u ∈ A, ∃ a ∈ U, Directed T d L u a :=
    fun _ h => (mem_heads.mp h).2
  choose! pick hU he using Hpick
  let q := pick p
  have hpU := (mem_heads.mp hp).1
  have hqU : q ∈ U := hU p hp
  have ep : Directed T d L p q := he p hp
  let Z := A \ {p,q}
  have hpack : sz Z * (sz (short T d p)/2) ≤ sz (mid T d p ∪ mid T d q) := by
    apply packing (W := fun u => wit T d u (pick u))
    · intro u hu
      obtain ⟨hu,hne⟩ := mem_sdiff.mp hu
      simp only [mem_insert,mem_singleton,not_or] at hne
      exact wit_cover hd hT (he u hu).1 (H.sub (mem_heads.mp hu).1) (H.sub (hU u hu))
        (H.sub hpU) (H.sub hqU) ep.1.1 hne.1 hne.2
    · intro u hu
      have h := (mem_sdiff.mp hu).1
      exact (div_le_div_of_nonneg_right (hmin u h) (by norm_num : (0:ℝ) ≤ 2)).trans
        (he u h).2.1
    · intro u hu v hv x hx hy
      have hu' := (mem_sdiff.mp hu).1
      have hv' := (mem_sdiff.mp hv).1
      exact wit_disjoint hd hT (H.sub (mem_heads.mp hu').1) (H.sub (hU u hu'))
        (H.sub (mem_heads.mp hv').1) (H.sub (hU v hv')) (he u hu').1 (he v hv').1 hx hy
  have hq : sz (mid T d q) ≤ 2*r * sz (short T d p) :=
    (H.inter hr hqU).trans (mul_le_mul_of_nonneg_left ep.2.2.2 (by linarith))
  have hZ : sz Z ≤ 8*r := by
    apply le_of_mul_le_mul_right _ (half_pos (H.pos p hpU))
    refine ((hpack.trans (sz_union _ _)).trans (add_le_add (H.inter hr hpU) hq)).trans ?_
    apply le_of_eq; ring
  have hsub : A ⊆ Z ∪ {p,q} := by
    intro u hu
    by_cases hm : u ∈ ({p,q} : Finset V)
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hm⟩)
  change sz A ≤ _
  exact ((sz_mono hsub).trans (sz_union _ _)).trans
    ((add_le_add hZ (sz_two p q)).trans (by linarith))

lemma directed_count (H : Positive T U d r) (hr : 1 ≤ r) (hd : 0 < d)
    (hT : Dia T d) (L : Set V) :
    sz (arcs U U (Directed T d L)) ≤ 50*r^2 := by
  have hs : arcs U U (Directed T d L) ⊆ arcs (heads U T d L) U (Directed T d L) := by
    intro e he
    obtain ⟨hu,ha,h⟩ := mem_arcs.mp he
    exact mem_arcs.mpr ⟨mem_heads.mpr ⟨hu,_,ha,h⟩,ha,h⟩
  refine ((sz_mono hs).trans (row_bound fun u hu =>
    incoming H hr hd hT (mem_heads.mp hu).1)).trans ?_
  exact (mul_le_mul_of_nonneg_right (head_count H hr hd hT L)
    (by linarith : (0:ℝ) ≤ 5*r)).trans (by apply le_of_eq; ring)


lemma positive_line (B : Budget V D r) (H : Positive T U d r) (hd : 0 < d)
    (hT : Dia T d) (L : Set V) :
    sz (arcs U U fun u a => keep d (Plenty T d) u a ∧ line u a = L) ≤ 148*r^2 := by
  let P : V → V → Prop := fun u a => Same d L u a ∧ ¬ Star T d L u ∧ ¬ Star T d L a
  let Q : V → V → Prop := fun u a => Active T d L u a ∧ Plenty T d u a ∧ Plenty T d a u
  have hp : sz (arcs U U P) ≤ 24 * 2 * r^2 := by
    refine same_cover (L := L) B hd (hT.sub H.sub) (by norm_num)
      (fun _ _ h => ⟨h.1.rev,h.2.2,h.2.1⟩) (fun _ _ h => h.1) ?_
    intro u _
    by_cases h : Star T d L u
    · have he : row U P u = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        exact (mem_row.mp hx).2.2.1 h
      simp [he,sz]
    · refine (sz_mono ?_).trans (le_of_not_gt h)
      intro x hx
      obtain ⟨hx,hp⟩ := mem_row.mp hx
      exact mem_row.mpr ⟨H.sub hx,hp.1⟩
  have hq : sz (arcs U U Q) ≤ 2 * (50*r^2) := by
    refine (split_pairs (Q := Directed T d L) ?_).trans
      (mul_le_mul_of_nonneg_left (directed_count H B.one hd hT L) (by norm_num))
    intro u _ a _ h
    rcases le_total (sz (short T d a)) (sz (short T d u)) with hle | hle
    · exact .inl ⟨h.1,h.2.1,h.2.2,hle⟩
    · exact .inr ⟨h.1.rev,h.2.2,h.2.1,hle⟩
  have hsub : (arcs U U fun u a => keep d (Plenty T d) u a ∧ line u a = L) ⊆
      arcs U U P ∪ arcs U U Q := by
    intro e he
    obtain ⟨hu,ha,hk,hl⟩ := mem_arcs.mp he
    by_cases h : Star T d L e.1 ∨ Star T d L e.2
    · exact mem_union_right _ (mem_arcs.mpr ⟨hu,ha,⟨⟨hk.1,hl⟩,h⟩,hk.2⟩)
    · exact mem_union_left _ (mem_arcs.mpr ⟨hu,ha,⟨hk.1,hl⟩,not_or.mp h⟩)
  exact ((sz_mono hsub).trans (sz_union _ _)).trans ((add_le_add hp hq).trans (by
    apply le_of_eq; ring))

lemma positive_count (B : Budget V D r) (H : Positive T U d r) (hd : 0 < d)
    (hT : Dia T d) (hm : ∀ x ∈ T, sz (miss T d x) ≤ 3*r^3) :
    sz U ≤ 24*r^3 := by
  have hl := keep_lower (d := d) (test := Plenty T d) (X := U)
    (fun u hu => (sz_mono (miss_sub H.sub)).trans (hm u (H.sub hu)))
    (fun _ hu => plentiful H hu hm)
  have hu := B.line_bound (by norm_num : (0:ℝ) ≤ 148)
    (fun _ _ _ _ h => dist_pos.mp (hd.trans_eq h.1.symm)) (positive_line B H hd hT)
  have hpos := B.pos
  exact quadratic (b := 15) (c := 148) (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [hl.trans hu])

end Sharp
