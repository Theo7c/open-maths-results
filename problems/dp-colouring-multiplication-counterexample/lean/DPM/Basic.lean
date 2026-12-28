import DPM.Defs

namespace DPM
open Finset

/-- If every element of `K` forbids at most one element of `F`, at most `|K|` are lost. -/
theorem keep {ι W : Type*} (F : Finset W) (K : Finset ι) (R : ι → W → Prop)
    (h : ∀ k ∈ K, ∀ w ∈ F, ∀ w' ∈ F, R k w → R k w' → w = w') :
    ∃ F' ⊆ F, F.card ≤ F'.card + K.card ∧ ∀ w ∈ F', ∀ k ∈ K, ¬ R k w := by
  classical
  refine ⟨F.filter (fun w => ∀ k ∈ K, ¬ R k w), filter_subset _ _, ?_,
    fun w hw => (mem_filter.1 hw).2⟩
  rw [← card_filter_add_card_filter_not (s := F) (fun w => ∀ k ∈ K, ¬ R k w)]
  gcongr
  calc _ ≤ (K.biUnion (fun k => F.filter (R k))).card := by
        apply card_le_card
        intro w hw
        simp only [mem_filter, not_forall, not_not, mem_biUnion] at hw ⊢
        obtain ⟨hF, k, hk, hR⟩ := hw
        exact ⟨k, hk, hF, hR⟩
    _ ≤ K.card * 1 := by
        apply card_biUnion_le_card_mul
        intro k hk
        rw [card_le_one]
        intro a ha b hb
        rw [mem_filter] at ha hb
        exact h k hk a ha.1 b hb.1 ha.2 hb.2
    _ = K.card := mul_one _

theorem colorable_of_choice {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {L : V → Set W}
    (hc : IsCover G H L) {b : ℕ} (hfin : ∀ v, (L v).Finite) (C : V → Finset W)
    (hsub : ∀ v, ∀ a ∈ C v, a ∈ L v) (hcard : ∀ v, b ≤ (C v).card)
    (hadj : ∀ u v, G.Adj u v → ∀ a ∈ C u, ∀ a' ∈ C v, ¬ H.Adj a a') : CoverColorable H L b := by
  refine ⟨⋃ v, (C v : Set W), ?_, fun v => ?_⟩
  · intro x hx y hy hne h
    obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hy
    by_cases huv : u = v
    · subst huv
      exact hc.indep u (hsub u x hu) (hsub u y hv) hne h
    · exact hadj u v (hc.edge u v huv ⟨x, hsub u x hu, y, hsub v y hv, h⟩) x hu y hv h
  · refine (hcard v).trans ?_
    rw [← Set.ncard_coe_finset (C v)]
    refine Set.ncard_le_ncard (fun a ha => ⟨Set.mem_iUnion.2 ⟨v, ha⟩, hsub v a ha⟩) ?_
    exact (hfin v).subset Set.inter_subset_right

/-- Finite version of the fibres of an `a`-fold cover, `a ≥ 1`. -/
theorem fibres {V W : Type} {L : V → Set W} {a : ℕ} (ha : 1 ≤ a) (h : ∀ u, (L u).ncard = a) :
    (∀ v, (L v).Finite) ∧ ∃ F : V → Finset W, (∀ v w, w ∈ F v ↔ w ∈ L v) ∧ ∀ v, (F v).card = a := by
  have hf : ∀ v, (L v).Finite := fun v => Set.finite_of_ncard_pos (by rw [h v]; omega)
  refine ⟨hf, fun v => (hf v).toFinset, fun v w => (hf v).mem_toFinset, fun v => ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ (hf v), h v]

/-- The source's remark: `|S ∩ L v| ≥ b` may be replaced by `|S ∩ L v| = b`. -/
theorem coverColorable_iff_exact {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {L : V → Set W} (hc : IsCover G H L) (b : ℕ) :
    CoverColorable H L b ↔ ∃ S : Set W, H.IsIndepSet S ∧ ∀ v, (S ∩ L v).ncard = b := by
  constructor
  · rintro ⟨S, hS, h⟩
    choose T hT hTc using fun v => Set.exists_subset_card_eq (h v)
    refine ⟨⋃ v, T v, ?_, fun v => ?_⟩
    · refine hS.mono (Set.iUnion_subset fun v => (hT v).trans Set.inter_subset_left)
    · rw [← hTc v]
      congr 1
      ext a
      constructor
      · rintro ⟨ha, hav⟩
        obtain ⟨u, hu⟩ := Set.mem_iUnion.1 ha
        by_cases huv : u = v
        · exact huv ▸ hu
        · exact absurd hav (Set.disjoint_left.1 (hc.disjoint u v huv) (hT u hu).2)
      · exact fun ha => ⟨Set.mem_iUnion.2 ⟨v, ha⟩, (hT v ha).2⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨S, hS, fun v => (h v).ge⟩

end DPM
