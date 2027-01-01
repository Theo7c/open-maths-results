import Sharp.Local

/-! Remove a bounded number of points per distance, working downwards.
The remaining vertices need not form a smaller copy of the line system. -/

open Finset CCExt
open scoped Classical
noncomputable section
namespace Sharp
universe u
variable {V : Type u} [MetricSpace V] [Fintype V]
variable {D : Finset ℝ} {X T : Finset V} {d r : ℝ} {L : Set V}

/-- One scale costs at most 176 r³ points. -/
lemma trim (B : Budget V D r) (hd : 0 < d) (hX : Dia X d) :
    ∃ Y ⊆ X, sz X ≤ sz Y + 176*r^3 ∧ ∀ u ∈ Y, sz (atLeast Y d u) ≤ 2*r^3 := by
  have hr := B.pos
  have hsum : ∑ u ∈ X, sz (above X d u) ≤ 24*r^3 * r^3 := by
    have h := sparse_lengths B hd hX (fun b => d < b) (fun _ hb => hb.le)
      (by intro b hb x hx y hy; linarith [hX x hx y hy])
    exact h.trans (by apply le_of_eq; ring)
  let W := X.filter fun u => sz (above X d u) ≤ r^3
  have hw : W ⊆ X := filter_subset _ _
  have hwc : sz X ≤ sz W + 24*r^3 :=
    discard (fun _ _ => sz0 _) (by positivity) hsum
      (P := fun u => sz (above X d u) ≤ r^3) (fun _ _ h => le_of_not_ge h)
  have hwm : ∀ u ∈ W, sz (above W d u) ≤ r^3 := by
    intro u hu
    refine (sz_mono ?_).trans (mem_filter.mp hu).2
    intro x hx
    exact mem_row.mpr ⟨hw (mem_row.mp hx).1,(mem_row.mp hx).2⟩
  have hends := ends_bound B hd (hX.sub hw) hwm
  let Z := W \ ends W d
  have hz : Z ⊆ W := sdiff_subset
  have hwz : W ⊆ Z ∪ ends W d := by
    intro u hu
    by_cases he : u ∈ ends W d
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,he⟩)
  have hzc := ((sz_mono hwz).trans (sz_union _ _)).trans (add_le_add le_rfl hends)
  have hno : ∀ x ∈ Z, ∀ y ∈ Z, dist x y ≠ 2*d := by
    intro x hx y hy he
    exact (mem_sdiff.mp hx).2 (mem_ends.mpr ⟨hz hx,y,hz hy,he⟩)
  let R := row Z (fun u v => dist u v = d)
  have heq : ∑ u ∈ Z, sz (R u) ≤ 24*r^3 * r^3 := by
    have h := sparse_lengths B hd (hX.sub (hz.trans hw)) (fun b => b = d)
      (fun _ hb => hb.ge) (by intro b hb; rw [hb]; exact hno)
    exact h.trans (by apply le_of_eq; ring)
  let Y := Z.filter fun u => sz (R u) ≤ r^3
  have hy : Y ⊆ Z := filter_subset _ _
  have hyc : sz Z ≤ sz Y + 24*r^3 :=
    discard (fun _ _ => sz0 _) (by positivity) heq
      (P := fun u => sz (R u) ≤ r^3) (fun _ _ h => le_of_not_ge h)
  refine ⟨Y,(hy.trans hz).trans hw,by linarith only [hwc,hzc,hyc],?_⟩
  intro u hu
  have hs : atLeast Y d u ⊆ above W d u ∪ R u := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_row.mp hx
    rcases h.eq_or_lt with h|h
    · exact mem_union_right _ (mem_row.mpr ⟨hy hx,h.symm⟩)
    · exact mem_union_left _ (mem_row.mpr ⟨hz (hy hx),h⟩)
  exact ((sz_mono hs).trans (sz_union _ _)).trans
    ((add_le_add (hwm _ (hz (hy hu))) (mem_filter.mp hu).2).trans (by linarith))

omit [Fintype V] in
lemma common_point (h : ∀ u ∈ X, sz (atLeast X d u) ≤ 2*r^3) (hn : 4*r^3 < sz X)
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    ∃ z ∈ X, dist x z < d ∧ dist y z < d := by
  by_contra! he
  have hs : X ⊆ atLeast X d x ∪ atLeast X d y := by
    intro z hz
    by_cases hzx : d ≤ dist x z
    · exact mem_union_left _ (mem_row.mpr ⟨hz,hzx⟩)
    · exact mem_union_right _ (mem_row.mpr ⟨hz,he z hz (lt_of_not_ge hzx)⟩)
  have ht := ((sz_mono hs).trans (sz_union _ _)).trans (add_le_add (h x hx) (h y hy))
  linarith

/-- S is the set of unprocessed positive distances. The covering radius
condition is vacuous on a singleton and so also handles the very last scale. -/
lemma descend (B : Budget V D r) (S : Finset ℝ) :
    (∀ e ∈ S, 0 < e) →
    (∀ e ∈ D, ∀ b ∈ S, e < b → e ∈ S) →
    ∀ X : Finset V, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ e ∈ S, dist x y ≤ 2*e) →
    sz X ≤ (176 * sz S + 4) * r^3 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hpos hdown X hcov
    have hr := B.one
    have h3 : 1 ≤ r^3 := one_le_pow₀ hr
    rcases S.eq_empty_or_nonempty with h0 | h0
    · have h1 : sz X ≤ 1 := by
        apply sz_le_one
        intro x hx y hy
        by_contra hn
        obtain ⟨e,he,_⟩ := hcov x hx y hy hn
        simp [h0] at he
      rw [h0]
      simp only [sz,card_empty,Nat.cast_zero,mul_zero,zero_add]
      unfold sz at h1
      linarith
    let d := S.max' h0
    have hdS : d ∈ S := max'_mem S h0
    have hd := hpos _ hdS
    have hX : Dia X d := by
      intro x hx y hy
      by_cases hn : x = y
      · rw [hn,dist_self]; linarith
      obtain ⟨e,he,h⟩ := hcov x hx y hy hn
      have he' : e ≤ d := le_max' _ _ he
      linarith
    obtain ⟨Y,_,hcost,hY⟩ := trim B hd hX
    have heq : sz (S.erase d) + 1 = sz S := by
      unfold sz
      exact_mod_cast card_erase_add_one hdS
    have hstep : (176 * sz S + 4) * r^3 =
        (176 * sz (S.erase d) + 4) * r^3 + 176*r^3 := by rw [← heq]; ring
    rw [hstep]
    refine hcost.trans (add_le_add ?_ le_rfl)
    by_cases hn : sz Y ≤ 4*r^3
    · exact hn.trans (mul_le_mul_of_nonneg_right
        (by linarith [sz0 (S.erase d)]) (by linarith))
    have hlow : ∀ e ∈ D, e < d → e ∈ S.erase d :=
      fun e he h => mem_erase.mpr ⟨h.ne,hdown e he d hdS h⟩
    apply ih (S.erase d) (erase_ssubset hdS) (fun _ he => hpos _ (mem_erase.mp he).2)
    · intro e he b hb heb
      exact hlow e he (heb.trans_le (le_max' S b (mem_erase.mp hb).2))
    · intro x hx y hy hne
      obtain ⟨z,_,h1,h2⟩ := common_point hY (lt_of_not_ge hn) hx hy
      have ht := dist_triangle_right x y z
      have hp := dist_pos.mpr hne
      rcases le_total (dist x z) (dist y z) with he|he
      · have hyz : y ≠ z := dist_pos.mp (by linarith)
        exact ⟨_,hlow _ (B.values y z hyz) h2,by linarith⟩
      · have hxz : x ≠ z := dist_pos.mp (by linarith)
        exact ⟨_,hlow _ (B.values x z hxz) h1,by linarith⟩

lemma bounded (B : Budget V D r) (hpos : ∀ e ∈ D, 0 < e) :
    (Fintype.card V : ℝ) ≤ (176 * sz D + 4) * r^3 := by
  rw [← card_univ]
  apply descend B D hpos (fun _ he _ _ _ => he)
  intro x _ y _ h
  exact ⟨_,B.values x y h,by linarith [dist_pos.mpr h]⟩

end Sharp
