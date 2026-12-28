import GAM.Generic
import GAM.Tight

/-! # Generic rows are tight. -/

namespace GAM
open Submodule Module

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Gen (adj : V → V → Prop) (x : V → V → ℝ) : Prop where
  zero : ∀ u z, ¬ adj u z → x u z = 0
  det : ∀ (S : Finset V) (f g : V → V), Set.InjOn f S → Set.InjOn g S → (∀ s ∈ S, adj (f s) (g s)) →
    (subm x S f g).det ≠ 0

omit [DecidableEq V] in
/-- Hall's theorem for a relation on a finite set. -/
theorem hall (T : Finset V) (r : V → V → Prop) [DecidableRel r] :
    (∃ m : V → V, Set.InjOn m T ∧ ∀ u ∈ T, r u (m u)) ∨
      ∃ B ⊆ T, (Finset.univ.filter fun z => ∃ u ∈ B, r u z).card < B.card := by
  classical
  by_cases h : ∀ s : Finset T, s.card ≤ (s.biUnion fun u => Finset.univ.filter (r u)).card
  · left
    obtain ⟨m, hm, hm'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 h
    refine ⟨fun u => if hu : u ∈ T then m ⟨u, hu⟩ else u, ?_, ?_⟩
    · intro u hu v hv huv
      have hu : u ∈ T := hu
      have hv : v ∈ T := hv
      simp only [hu, hv, dite_true] at huv
      exact congrArg Subtype.val (hm huv)
    · intro u hu
      simpa [hu] using hm' ⟨u, hu⟩
  · right
    push Not at h
    obtain ⟨s, hs⟩ := h
    refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_⟩
    · intro u hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hu
      exact v.2
    · rw [Finset.card_map]
      refine lt_of_le_of_lt (Finset.card_le_card ?_) hs
      intro z hz
      obtain ⟨u, hu, hr⟩ := (Finset.mem_filter.1 hz).2
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
      exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩

variable {adj : V → V → Prop} {x : V → V → ℝ}

theorem Gen.ne (h : Gen adj x) {u z : V} (ha : adj u z) : x u z ≠ 0 := by
  intro h0
  have := comb_zero (h.det {u} (fun _ => u) (fun _ => z) (by simp) (by simp) (by simpa using ha))
    (fun _ => 1) (by simp [h0]) u (by simp)
  exact one_ne_zero this

theorem Gen.comb (h : Gen adj x) (hr : ∀ u, adj u u) (S : Finset V) (c : V → ℝ)
    (hc : ∀ z, ∑ u ∈ S, c u * x u z = 0) : ∀ u ∈ S, c u = 0 :=
  comb_zero (h.det S id id (Set.injOn_id _) (Set.injOn_id _) (fun s _ => hr s)) c fun s _ => hc s

theorem Gen.tight (h : Gen adj x) (hr : ∀ u, adj u u) (U : Finset V) : Tight (rows x U) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := h.comb hr U (fun u => if hu : u ∈ U then g ⟨u, hu⟩ else 0) (fun z => by
      have := congrFun hg z
      rw [Finset.sum_apply] at this
      rw [← Finset.sum_coe_sort U, ← this.trans (Pi.zero_apply _)]
      exact Finset.sum_congr rfl fun u _ => by simp [rows]) i i.2
    simpa using this
  intro L c hc hsupp
  obtain ⟨a, ha⟩ := (mem_rows x U c).1 hc
  suffices H : ∀ u ∈ U, a u ≠ 0 → ∀ z, x u z ≠ 0 → vec (rows x U) z ∈ L by
    refine ⟨fun u => a u, ?_, fun u hu z hz => H u u.2 hu z hz⟩
    ext z
    rw [ha, ← Finset.sum_coe_sort U, Finset.sum_apply]
    rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨u₀, hu₀, hau₀, z₀, hz₀, hzL₀⟩ := hcon
  let T : Finset V := U.filter fun u => a u ≠ 0 ∧ ∃ z, x u z ≠ 0 ∧ vec (rows x U) z ∉ L
  have hTU : T ⊆ U := Finset.filter_subset _ _
  let r : V → V → Prop := fun u z => adj u z ∧ vec (rows x U) z ∉ L
  let N : Finset V → Finset V := fun B => Finset.univ.filter fun z => ∃ u ∈ B, r u z
  have hNm : ∀ B z, z ∈ N B ↔ ∃ u ∈ B, r u z := fun B z => by simp [N]
  obtain ⟨m, hm, hm'⟩ | ⟨B₁, hB₁, hc₁⟩ := hall T r
  · have := comb_zero (h.det T id m (Set.injOn_id _) hm (fun s hs => (hm' s hs).1)) a (fun s hs => by
      have hcz : c (m s) = 0 := by
        by_contra hne
        exact (hm' s hs).2 (hsupp _ hne)
      rw [ha] at hcz
      rw [← hcz]
      refine Finset.sum_subset hTU fun u hu huT => ?_
      by_contra hne
      refine huT (Finset.mem_filter.2 ⟨hu, fun h0 => hne (by simp [h0]), m s, fun h0 => hne (by simp [h0]),
        (hm' s hs).2⟩)) u₀ (Finset.mem_filter.2 ⟨hu₀, hau₀, z₀, hz₀, hzL₀⟩)
    exact hau₀ this
  · obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image T.powerset (fun B => ((N B).card : ℤ) - B.card)
      ⟨B₁, Finset.mem_powerset.2 hB₁⟩
    rw [Finset.mem_powerset] at hB
    have hneg : ((N B).card : ℤ) - B.card < 0 := by
      have := hmin B₁ (Finset.mem_powerset.2 hB₁)
      have : ((N B₁).card : ℤ) < B₁.card := by exact_mod_cast hc₁
      omega
    have hBne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hneg
      omega
    obtain ⟨u₁, hu₁⟩ := hBne
    obtain ⟨-, -, z₁, hz₁, hzL₁⟩ := Finset.mem_filter.1 (hB hu₁)
    have hz₁N : z₁ ∈ N B := (hNm _ _).2 ⟨u₁, hu₁, by_contra fun h' => hz₁ (h.zero _ _ h'),
      hzL₁⟩
    obtain ⟨m, hm, hm'⟩ | ⟨B₂, hB₂, hc₂⟩ := hall (N B) (fun z u => u ∈ B ∧ adj u z)
    · obtain ⟨d, hd⟩ := comb_unit (h.det (N B) m id hm (Set.injOn_id _) (fun s hs => (hm' s hs).2)) hz₁N
      let e : V → ℝ := fun w => ∑ u ∈ N B, d u * x (m u) w
      have he : e ∈ rel (rows x U) := by
        have : e = ∑ u ∈ N B, d u • x (m u) := by ext w; simp [e, Finset.sum_apply]
        rw [this]
        exact sum_mem fun u hu => smul_mem _ _ (subset_span ⟨⟨m u, hTU (hB (hm' u hu).1)⟩, rfl⟩)
      have h1 : e z₁ = 1 := by simpa using hd z₁ hz₁N
      have h2 : ∀ w, w ≠ z₁ → e w ≠ 0 → vec (rows x U) w ∈ L := by
        intro w hw hne
        by_contra hwL
        by_cases hwN : w ∈ N B
        · exact hne (by simpa [hw] using hd w hwN)
        · refine hne (Finset.sum_eq_zero fun u hu => ?_)
          by_cases hadj : adj (m u) w
          · exact (hwN ((hNm _ _).2 ⟨m u, (hm' u hu).1, hadj, hwL⟩)).elim
          · rw [h.zero _ _ hadj, mul_zero]
      have h3 := (mem_rel_iff _ _).1 he
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₁), h1, one_smul] at h3
      apply hzL₁
      rw [eq_neg_of_add_eq_zero_left h3]
      refine neg_mem (sum_mem fun w hw => ?_)
      by_cases hne : e w = 0
      · rw [hne, zero_smul]; exact zero_mem _
      · exact smul_mem _ _ (h2 w (Finset.ne_of_mem_erase hw) hne)
    · let D := Finset.univ.filter fun u => ∃ z ∈ B₂, u ∈ B ∧ adj u z
      have hDB : D ⊆ B := fun u hu => by
        obtain ⟨z, _, h1, _⟩ := (Finset.mem_filter.1 hu).2
        exact h1
      have hsub : N (B \ D) ⊆ N B \ B₂ := by
        intro z hz
        obtain ⟨u, hu, hr'⟩ := (hNm _ _).1 hz
        rw [Finset.mem_sdiff] at hu ⊢
        exact ⟨(hNm _ _).2 ⟨u, hu.1, hr'⟩, fun hz2 => hu.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, z, hz2, hu.1, hr'.1⟩)⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hB₂] at h1
      have h2 := Finset.card_sdiff_of_subset hDB
      have h3 := Finset.card_le_card hDB
      have h4 := Finset.card_le_card hB₂
      have h5 := hmin (B \ D) (Finset.mem_powerset.2 (Finset.sdiff_subset.trans hB))
      have h6 : D.card < B₂.card := hc₂
      omega

end GAM
