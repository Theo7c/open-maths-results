import SwitchQ.Defs

/-! # Edge strengths (Benczúr–Karger), section 1 of the written proof -/

open Finset

namespace SwitchQ
section
variable {ι V : Type} [Fintype ι] [Fintype V] [DecidableEq V]

/-- Edge `i` has both ends in `U`. -/
def Ins (l r : ι → V) (U : Finset V) (i : ι) : Prop := l i ∈ U ∧ r i ∈ U
/-- Edge `i` crosses the cut `S`. -/
def Cr (l r : ι → V) (S : Finset V) (i : ι) : Prop := ¬(l i ∈ S ↔ r i ∈ S)

instance (l r : ι → V) (U : Finset V) : DecidablePred (Ins l r U) := fun _ => by
  unfold Ins; infer_instance
instance (l r : ι → V) (U : Finset V) : DecidablePred (Cr l r U) := fun _ => by
  unfold Cr; infer_instance

/-- Every nontrivial cut of the graph induced on `U` weighs at least `κ`. -/
def Strong (l r : ι → V) (w : ι → ℝ) (κ : ℝ) (U : Finset V) : Prop :=
  ∀ S ⊆ U, S.Nonempty → S ≠ U → κ ≤ ∑ i with Ins l r U i ∧ Cr l r S i, w i

variable {l r : ι → V} {w : ι → ℝ}

omit [Fintype V] in
lemma Strong.mono {κ κ' : ℝ} {U : Finset V} (h : Strong l r w κ U) (hk : κ' ≤ κ) :
    Strong l r w κ' U := fun S a b c => hk.trans (h S a b c)

lemma exists_strength (i : ι) (hi : l i ≠ r i) :
    ∃ k : ℝ, (∃ U, Ins l r U i ∧ Strong l r w k U) ∧
      ∀ κ U, Ins l r U i → Strong l r w κ U → κ ≤ k := by
  let T : Finset V → Finset (Finset V) := fun U => U.powerset.filter fun S => S.Nonempty ∧ S ≠ U
  let c : Finset V → Finset V → ℝ := fun U S => ∑ i with Ins l r U i ∧ Cr l r S i, w i
  have hT : ∀ U, Ins l r U i → {l i} ∈ T U := by
    intro U hU
    simp only [T, mem_filter, mem_powerset, singleton_subset_iff, singleton_nonempty, true_and]
    refine ⟨hU.1, fun h => hi ?_⟩
    have := hU.2; rw [← h, mem_singleton] at this; exact this.symm
  have hmin : ∀ U, ∃ S, Ins l r U i → S ∈ T U ∧ ∀ S' ∈ T U, c U S ≤ c U S' := by
    intro U
    by_cases hU : Ins l r U i
    · obtain ⟨S, h1, h2⟩ := exists_min_image (T U) (c U) ⟨_, hT U hU⟩
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hU⟩
  choose m hm using hmin
  obtain ⟨U, hU, hmax⟩ := exists_max_image ({U | Ins l r U i} : Finset (Finset V))
    (fun U => c U (m U)) ⟨univ, mem_filter.2 ⟨mem_univ _, mem_univ _, mem_univ _⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hU hmax
  refine ⟨c U (m U), ⟨U, hU, fun S h1 h2 h3 => (hm U hU).2 S (by simp [T, h1, h2, h3])⟩, ?_⟩
  intro κ U' hU' hs
  refine le_trans ?_ (hmax U' hU')
  have := (hm U' hU').1
  simp only [T, mem_filter, mem_powerset] at this
  exact hs _ this.1 this.2.1 this.2.2

open Classical in
/-- The strength of an edge: the largest `κ` such that the edge lies in a `κ`-strong set. -/
noncomputable def strength (l r : ι → V) (w : ι → ℝ) (i : ι) : ℝ :=
  if h : l i ≠ r i then (exists_strength (w := w) i h).choose else 0

lemma strength_spec (i : ι) (hi : l i ≠ r i) :
    ∃ U, Ins l r U i ∧ Strong l r w (strength l r w i) U := by
  unfold strength; rw [dite_eq_left hi]; exact (exists_strength (w := w) i hi).choose_spec.1

lemma le_strength {i : ι} (hi : l i ≠ r i) {κ : ℝ} {U : Finset V} (h : Ins l r U i)
    (hs : Strong l r w κ U) : κ ≤ strength l r w i := by
  unfold strength; rw [dite_eq_left hi]; exact (exists_strength (w := w) i hi).choose_spec.2 κ U h hs

/-- (S2) -/
lemma sum_div_strength (hlr : ∀ i, l i ≠ r i) (hw : ∀ i, 0 ≤ w i) :
    ∀ (m : ℕ) (U : Finset V), #U = m → U.Nonempty →
      ∑ i with Ins l r U i, w i / strength l r w i ≤ (#U : ℝ) - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro U hU hne
  by_cases h1 : #U = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    rw [filter_eq_empty_iff.2]
    · simp
    · intro i _ hi
      simp only [Ins, mem_singleton] at hi
      exact hlr i (hi.1.trans hi.2.symm)
  let T := U.powerset.filter fun S => S.Nonempty ∧ S ≠ U
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨{x}, ?_⟩
    simp only [T, mem_filter, mem_powerset, singleton_subset_iff, hx, singleton_nonempty, true_and]
    rintro rfl; simp at h1
  obtain ⟨S, hS, hmin⟩ := exists_min_image T (fun S => ∑ i with Ins l r U i ∧ Cr l r S i, w i) hT
  simp only [T, mem_filter, mem_powerset] at hS hmin
  obtain ⟨hSU, hSne, hSn⟩ := hS
  set c0 := ∑ i with Ins l r U i ∧ Cr l r S i, w i with hc0
  have hstr : Strong l r w c0 U := fun S' a b c => hmin S' ⟨a, b, c⟩
  have hc0' : 0 ≤ c0 := sum_nonneg fun i _ => hw i
  have hcross : ∑ i with Ins l r U i ∧ Cr l r S i, w i / strength l r w i ≤ 1 := by
    rcases hc0'.eq_or_lt with h0 | h0
    · have := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).1 (hc0.symm.trans h0.symm)
      rw [sum_eq_zero fun i hi => by rw [this i hi, zero_div]]
      norm_num
    · calc _ ≤ ∑ i with Ins l r U i ∧ Cr l r S i, w i / c0 := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_univ, true_and] at hi
            exact div_le_div_of_nonneg_left (hw i) h0 (le_strength (hlr i) hi.1 hstr)
        _ = 1 := by rw [← sum_div, ← hc0, div_self h0.ne']
  have hlt : #S < #U := card_lt_card (hSU.ssubset_of_ne hSn)
  have hD : (U \ S).Nonempty := sdiff_nonempty.2 fun h => hSn (hSU.antisymm h)
  have hcard : #(U \ S) + #S = #U := card_sdiff_add_card_eq_card hSU
  have hpos : 0 < #S := card_pos.2 hSne
  have i1 := ih #S (hU ▸ hlt) S rfl hSne
  have i2 := ih #(U \ S) (by omega) (U \ S) rfl hD
  classical
  have hsplit : ({i | Ins l r U i} : Finset ι) ⊆ ({i | Ins l r S i} : Finset ι) ∪
      ({i | Ins l r (U \ S) i} : Finset ι) ∪ ({i | Ins l r U i ∧ Cr l r S i} : Finset ι) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
    simp only [Ins, Cr, mem_sdiff] at hi ⊢
    tauto
  have hnn : ∀ i, 0 ≤ w i / strength l r w i := by
    intro i
    refine div_nonneg (hw i) (le_strength (hlr i) (U := univ) (by simp [Ins]) ?_)
    exact fun S _ _ _ => sum_nonneg fun i _ => hw i
  have hle := (sum_le_sum_of_subset_of_nonneg hsplit fun i _ _ => hnn i).trans
    ((sum_union_le_of_nonneg' hnn _ _).trans (add_le_add_left (sum_union_le_of_nonneg' hnn _ _) _))
  have hcard' : (#(U \ S) : ℝ) + #S = #U := by exact_mod_cast hcard
  linarith
where
  sum_union_le_of_nonneg' {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) [DecidableEq ι] (A B : Finset ι) :
      ∑ i ∈ A ∪ B, f i ≤ ∑ i ∈ A, f i + ∑ i ∈ B, f i := by
    rw [← sum_union_inter]; linarith [sum_nonneg (s := A ∩ B) fun i _ => hf i]

/-- (S3) -/
lemma cut_ge_one (hlr : ∀ i, l i ≠ r i) (hw : ∀ i, 0 ≤ w i) {κ : ℝ} (hκ : 0 < κ) {K : Finset V}
    (hK : Strong l r w κ K) (hmax : ∀ U, Strong l r w κ U → (U ∩ K).Nonempty → U ⊆ K)
    {S : Finset V} (hS : S ⊆ K) (hne : S.Nonempty) (hn : S ≠ K) :
    1 ≤ ∑ i with Ins l r K i ∧ Cr l r S i, w i / strength l r w i := by
  have h0 := hK S hS hne hn
  have hT : ({i | Ins l r K i ∧ Cr l r S i} : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at h0
    linarith
  obtain ⟨i, hi, hm⟩ := exists_max_image _ (strength l r w) hT
  simp only [mem_filter, mem_univ, true_and] at hi hm
  obtain ⟨U, hU, hUs⟩ := strength_spec (w := w) i (hlr i)
  have hki : κ ≤ strength l r w i := le_strength (hlr i) hi.1 hK
  have hUK : U ⊆ K := hmax U (hUs.mono hki) ⟨l i, mem_inter.2 ⟨hU.1, hi.1.1⟩⟩
  have hpos : 0 < strength l r w i := hκ.trans_le hki
  have hcr := hi.2
  have h1 := hUs (S ∩ U) inter_subset_right (by
    by_cases h : l i ∈ S
    · exact ⟨l i, mem_inter.2 ⟨h, hU.1⟩⟩
    · refine ⟨r i, mem_inter.2 ⟨?_, hU.2⟩⟩
      unfold Cr at hcr; tauto) (by
    intro h
    have h' : U ⊆ S := by rw [← h]; exact inter_subset_left
    exact hcr ⟨fun _ => h' hU.2, fun _ => h' hU.1⟩)
  have h2 : ({j | Ins l r U j ∧ Cr l r (S ∩ U) j} : Finset ι) ⊆
      ({j | Ins l r K j ∧ Cr l r S j} : Finset ι) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    simp only [Ins, Cr, mem_inter] at hj ⊢
    refine ⟨⟨hUK hj.1.1, hUK hj.1.2⟩, ?_⟩
    have := hj.1; have := hj.2; tauto
  have hnn : ∀ i, 0 ≤ w i / strength l r w i := by
    intro i
    refine div_nonneg (hw i) (le_strength (hlr i) (U := univ) (by simp [Ins]) ?_)
    exact fun S _ _ _ => sum_nonneg fun i _ => hw i
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h2 fun i _ _ => hnn i)
  calc (1 : ℝ) ≤ (∑ j with Ins l r U j ∧ Cr l r (S ∩ U) j, w j) / strength l r w i := by
        rwa [le_div_iff₀ hpos, one_mul]
    _ = _ := by
        rw [sum_div]
        refine sum_congr rfl fun j hj => ?_
        have hj' := h2 hj
        simp only [mem_filter, mem_univ, true_and] at hj hj'
        rw [le_antisymm (hm j hj') (le_strength (hlr j) hj.1 hUs)]

omit [Fintype V] in
lemma Strong.union (hw : ∀ i, 0 ≤ w i) {κ : ℝ} {U U' : Finset V} (h : Strong l r w κ U)
    (h' : Strong l r w κ U') (hi : (U ∩ U').Nonempty) : Strong l r w κ (U ∪ U') := by
  have aux : ∀ (A : Finset V), Strong l r w κ A → A ⊆ U ∪ U' → ∀ S : Finset V,
      (S ∩ A).Nonempty → S ∩ A ≠ A → κ ≤ ∑ i with Ins l r (U ∪ U') i ∧ Cr l r S i, w i := by
    intro A hA hAU S h1 h2
    refine (hA _ inter_subset_right h1 h2).trans (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hw i)
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    simp only [Ins, Cr, mem_inter] at hj ⊢
    refine ⟨⟨hAU hj.1.1, hAU hj.1.2⟩, ?_⟩
    have := hj.1; have := hj.2; tauto
  intro S hS hne hn
  by_cases a1 : (S ∩ U).Nonempty ∧ S ∩ U ≠ U
  · exact aux U h subset_union_left S a1.1 a1.2
  by_cases a2 : (S ∩ U').Nonempty ∧ S ∩ U' ≠ U'
  · exact aux U' h' subset_union_right S a2.1 a2.2
  exfalso
  obtain ⟨x, hx⟩ := hi
  rw [mem_inter] at hx
  by_cases hxS : x ∈ S
  · have b1 : S ∩ U = U := by by_contra hh; exact a1 ⟨⟨x, by simp [hxS, hx.1]⟩, hh⟩
    have b2 : S ∩ U' = U' := by by_contra hh; exact a2 ⟨⟨x, by simp [hxS, hx.2]⟩, hh⟩
    exact hn (hS.antisymm (union_subset (inter_eq_right.1 b1) (inter_eq_right.1 b2)))
  · have b1 : ¬(S ∩ U).Nonempty := fun hh => a1 ⟨hh, fun e => hxS (inter_eq_right.1 e hx.1)⟩
    have b2 : ¬(S ∩ U').Nonempty := fun hh => a2 ⟨hh, fun e => hxS (inter_eq_right.1 e hx.2)⟩
    obtain ⟨y, hy⟩ := hne
    rcases mem_union.1 (hS hy) with h3 | h3
    · exact b1 ⟨y, mem_inter.2 ⟨hy, h3⟩⟩
    · exact b2 ⟨y, mem_inter.2 ⟨hy, h3⟩⟩

lemma exists_comp (hw : ∀ i, 0 ≤ w i) (κ : ℝ) (v : V) :
    ∃ K : Finset V, v ∈ K ∧ Strong l r w κ K ∧
      ∀ U, Strong l r w κ U → (U ∩ K).Nonempty → U ⊆ K := by
  classical
  obtain ⟨K, hK, hm⟩ := exists_max_image ({U | v ∈ U ∧ Strong l r w κ U} : Finset (Finset V)) card
    ⟨{v}, by
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      intro S hS hne hn
      exact absurd (hne.subset_singleton_iff.1 hS) hn⟩
  simp only [mem_filter, mem_univ, true_and] at hK hm
  refine ⟨K, hK.1, hK.2, fun U hU hi => ?_⟩
  have := hm (U ∪ K) ⟨mem_union_right _ hK.1, hU.union hw hK.2 hi⟩
  have h2 : K = U ∪ K := eq_of_subset_of_card_le subset_union_right this
  rw [h2]; exact subset_union_left

end
end SwitchQ
