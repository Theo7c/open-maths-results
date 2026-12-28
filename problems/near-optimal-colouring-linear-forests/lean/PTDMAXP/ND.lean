import PTDMAXP.Split
import PTDMAXP.Hub
import PTDMAXP.Combinat

/-! # Lemma ND for one stable set -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

/-- One of the sets of indices without arcs inside. -/
theorem ndT (r h m N1 : ℕ) : ∃ k, ∀ σ, ∃ D, ∀ (V : Type) (G : SimpleGraph V), KF G r →
    IndFree (eightPaths m) G → ∀ 𝒯 L F Q S (I : Finset V), PD G (8 * m * r + 1) h 𝒯 L F Q S →
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → ∀ H : ℕ → Finset V, (∀ l ∈ 𝒯, #(H l) ≤ N1) →
      (∀ l ∈ 𝒯, ∀ i ∈ 𝒯, i ≠ l → ∀ a ∈ F l \ H l, ¬ HubV G I L F Q N1 l i a) →
      (∀ i ∈ 𝒯, D ≤ #(F i)) → Split G F Q I σ 𝒯 k := by
  obtain ⟨N, hN⟩ := coreExc r h m N1
  refine ⟨(N * r + 1) * (r + 1) ^ N, fun σ => ⟨N1 + (N * r + 1) * σ + (r * N + 1) + (r + 1) * σ,
    fun V G hF hm 𝒯 L F Q S I P hI H hH hnh hD => ?_⟩⟩
  obtain rfl | ⟨i0, hi0⟩ := 𝒯.eq_empty_or_nonempty
  · exact Split.empty _ (by positivity)
  obtain ⟨x0, -⟩ := card_pos.1 (show 0 < #(F i0) by have := hD i0 hi0; omega)
  have hr : ∀ i ∈ 𝒯, ∀ z ∈ I, z ∈ Q i → #((F i).filter (G.Adj z)) ≤ r := fun i hi z _ hz =>
    (card_le_card (filter_subset_filter _ (P.FL i hi))).trans
      (F1 hF (P.line i hi).1 (P.QL i hi z hz))
  obtain ⟨𝒩, h1, A, h2, h3, h4⟩ := choice (G := G) 𝒯 F Q H I N ((N * r + 1) * σ) 𝒯 subset_rfl
  have hex : #(𝒯 \ 𝒩) ≤ N := by
    by_contra hge
    obtain ⟨i, i1, i2⟩ := exists_seq (𝒯 \ 𝒩) N (by omega) 0
    have : ∀ f, ∃ (y z : ℕ → V) (l : ℕ → ℕ → ℕ) (w : ℕ → ℕ → V), f < N →
        (∀ j < N, y j ∈ F (i f) ∧ (z j ∈ I ∧ z j ∈ Q (i f) ∧ G.Adj (y j) (z j)) ∧
          (∀ k < N, l j k ∈ 𝒯 ∧ i f < l j k ∧ w j k ∈ F (l j k) \ H (l j k) ∧
            G.Adj (z j) (w j k) ∧ z j ∈ Q (l j k)) ∧ ∀ k t, k < t → t < N → l j k ≠ l j t) ∧
        ∀ j k, j < k → k < N → z j ≠ z k ∧ y j ≠ y k := by
      intro f
      by_cases hf : f < N
      swap
      · exact ⟨fun _ => x0, fun _ => x0, fun _ _ => 0, fun _ _ => x0, fun h => absurd h hf⟩
      obtain ⟨a1, a2⟩ := mem_sdiff.1 (i1 f hf)
      have a3 := h4 _ a1 a2
      let g : V → V → Prop := fun y z => z ∈ I ∧ z ∈ Q (i f) ∧ G.Adj z y ∧ Wit G 𝒯 F Q H N (i f) z
      set E := (F (i f) \ H (i f)).filter fun y => ∃ z, g y z with hE
      have hEc : r * N + 1 ≤ #E := by
        have b1 := card_filter_add_card_filter_not (s := F (i f) \ H (i f)) fun y => ∃ z, g y z
        rw [← hE] at b1
        have b2 := le_card_sdiff (H (i f)) (F (i f))
        have b3 := hH _ a1
        have b4 := hD _ a1
        have b5 : #((F (i f) \ H (i f)).filter fun y => ¬ ∃ z, g y z) < (N * r + 1) * σ := a3
        omega
      have : ∀ y, ∃ z, y ∈ E → g y z := fun y => by
        by_cases hy : y ∈ E
        · obtain ⟨z, hz⟩ := (mem_filter.1 hy).2; exact ⟨z, fun _ => hz⟩
        · exact ⟨x0, fun h => absurd h hy⟩
      choose ζ hζ using this
      have hc : N ≤ #(E.image ζ) := by
        have b1 := card_le_mul_card_image (f := ζ) E r fun u hu => by
          obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hu
          have b2 := hζ y0 hy0
          refine (card_le_card fun y hy => ?_).trans (hr _ a1 _ b2.1 b2.2.1)
          obtain ⟨hy, hyz⟩ := mem_filter.1 hy
          exact mem_filter.2 ⟨(mem_sdiff.1 (mem_filter.1 hy).1).1, hyz ▸ (hζ y hy).2.2.1⟩
        by_contra hlt
        have := Nat.mul_le_mul_left r (show #(E.image ζ) ≤ N by omega)
        omega
      obtain ⟨z, z1, z2⟩ := exists_seq _ N hc x0
      have : ∀ j, ∃ (y : V) (l : ℕ → ℕ) (w : ℕ → V), j < N → y ∈ E ∧ ζ y = z j ∧
          (∀ k < N, l k ∈ 𝒯 ∧ i f < l k ∧ w k ∈ F (l k) \ H (l k) ∧ G.Adj (z j) (w k) ∧
            z j ∈ Q (l k)) ∧ ∀ k t, k < t → t < N → l k ≠ l t := fun j => by
        by_cases hj : j < N
        · obtain ⟨y, hy, hyz⟩ := mem_image.1 (z1 j hj)
          obtain ⟨l, w, hlw⟩ := (hζ y hy).2.2.2
          rw [hyz] at hlw
          exact ⟨y, l, w, fun _ => ⟨hy, hyz, hlw⟩⟩
        · exact ⟨x0, fun _ => 0, fun _ => x0, fun h => absurd h hj⟩
      choose y l w hy using this
      refine ⟨y, z, l, w, fun _ => ⟨fun j hj => ?_, fun j k hjk hk => ⟨z2 j k hjk hk, fun h => z2 j k hjk hk ?_⟩⟩⟩
      swap
      · rw [← (hy j (by omega)).2.1, ← (hy k hk).2.1, h]
      obtain ⟨b1, b2, b3, b4⟩ := hy j hj
      have b5 := hζ _ b1
      rw [b2] at b5
      exact ⟨(mem_sdiff.1 (mem_filter.1 b1).1).1, ⟨b5.1, b5.2.1, b5.2.2.1.symm⟩, b3, b4⟩
    choose y z l w hyz using this
    refine hm (hN V G hF 𝒯 L F Q S I P hI i y z l w ⟨fun f hf => (mem_sdiff.1 (i1 f hf)).1, i2,
      fun f hf j hj => ((hyz f hf).1 j hj).1, fun f hf j k hjk hk => ((hyz f hf).2 j k hjk hk).2,
      fun f hf j hj => ((hyz f hf).1 j hj).2.1, fun f hf j k hjk hk => ((hyz f hf).2 j k hjk hk).1,
      fun f hf j hj k hk => ?_, fun f hf j hj => ((hyz f hf).1 j hj).2.2.2,
      fun f hf j hj k hk => ?_, fun f hf j hj k hk g hg hne => ?_⟩)
    all_goals obtain ⟨b1, b2, b3, b4, b5⟩ := ((hyz f hf).1 j hj).2.2.1 k hk
    · exact ⟨b1, b2⟩
    · exact ⟨(mem_sdiff.1 b3).1, b4, b5⟩
    · exact hnh _ b1 _ (mem_sdiff.1 (i1 g hg)).1 hne _ b3
  have hsub : 𝒯 ⊆ 𝒩 ∪ (𝒯 \ 𝒩) := fun x hx => by
    by_cases h : x ∈ 𝒩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.2 ⟨hx, h⟩)
  refine Split.mono (Split.union (assign (r := r) N 𝒩 A (fun i hi => ⟨(h2 i hi).1.trans sdiff_subset,
    (h2 i hi).2⟩) (fun i hi => hr i (h1 hi)) fun z hz => ⟨_, filter_subset _ _, h3 z hz,
      fun i hi hi' hzQ y hy hadj => hi' (mem_filter.2 ⟨hi, hzQ, y, hy, hadj⟩)⟩)
    (few (r := r) (𝒯 \ 𝒩) (fun i hi => ?_) (fun i hi => hr i (mem_sdiff.1 hi).1) hex)) hsub le_rfl
  have := hD i (mem_sdiff.1 hi).1
  omega

theorem lemmaND (r h m : ℕ) : ∃ k, ∀ σ, ∃ D, ∀ (V : Type) (G : SimpleGraph V), KF G r →
    IndFree (eightPaths m) G → ∀ 𝒯 L F Q S (I : Finset V), PD G (8 * m * r + 1) h 𝒯 L F Q S →
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → (∀ i ∈ 𝒯, D ≤ #(F i)) → Split G F Q I σ 𝒯 k := by
  obtain ⟨N1, hN1⟩ := hub r m
  obtain ⟨k1, hk1⟩ := ndT r h m N1
  refine ⟨(k1 + 1) ^ (2 * N1 + 1) * (r + 1) ^ N1, fun σ => ?_⟩
  obtain ⟨D, hD⟩ := hk1 σ
  refine ⟨D + (r + 1) * σ, fun V G hF hm 𝒯 L F Q S I P hI hDi => ?_⟩
  have hr : ∀ i ∈ 𝒯, ∀ z ∈ I, z ∈ Q i → #((F i).filter (G.Adj z)) ≤ r := fun i hi z _ hz =>
    (card_le_card (filter_subset_filter _ (P.FL i hi))).trans
      (F1 hF (P.line i hi).1 (P.QL i hi z hz))
  let bad : ℕ → Prop := fun l => ∃ (a : ℕ → V) (i : ℕ → ℕ), (∀ p < N1, a p ∈ F l ∧ i p ∈ 𝒯 ∧
    HubV G I L F Q N1 l (i p) (a p)) ∧ ∀ p q, p < q → q < N1 → a p ≠ a q ∧ i p ≠ i q
  have hbad : #(𝒯.filter bad) ≤ N1 := by
    by_contra hge
    obtain ⟨l, l1, l2⟩ := exists_seq (𝒯.filter bad) N1 (by omega) 0
    have l1' := fun e he => mem_filter.1 (l1 e he)
    rcases isEmpty_or_nonempty V with hV | ⟨⟨x0⟩⟩
    · obtain ⟨l0, hl0⟩ := card_pos.1 (show 0 < #(𝒯.filter bad) by omega)
      obtain ⟨a, -⟩ := (mem_filter.1 hl0).2
      exact hV.elim (a 0)
    have : ∀ e, ∃ (a : ℕ → V) (i : ℕ → ℕ), e < N1 → (∀ p < N1, a p ∈ F (l e) ∧ i p ∈ 𝒯 ∧
        HubV G I L F Q N1 (l e) (i p) (a p)) ∧ ∀ p q, p < q → q < N1 → a p ≠ a q ∧ i p ≠ i q :=
      fun e => by
      by_cases he : e < N1
      · obtain ⟨a, i, h⟩ := (l1' e he).2; exact ⟨a, i, fun _ => h⟩
      · exact ⟨fun _ => x0, fun _ => 0, fun h => absurd h he⟩
    choose a i hai using this
    have : ∀ e p, ∃ ζ b : ℕ → V, e < N1 → p < N1 → (∀ s < N1, ζ s ∈ I ∧ ζ s ∉ L (l e) ∧
        G.Adj (a e p) (ζ s) ∧ ζ s ∈ Q (i e p) ∧ b s ∈ F (i e p) ∧
        G.Adj (ζ s) (b s)) ∧ ∀ s t, s < t → t < N1 → ζ s ≠ ζ t ∧ b s ≠ b t := fun e p => by
      by_cases h : e < N1 ∧ p < N1
      · obtain ⟨ζ, b, h'⟩ := ((hai e h.1).1 p h.2).2.2.2; exact ⟨ζ, b, fun _ _ => h'⟩
      · exact ⟨fun _ => x0, fun _ => x0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose ζ b hζ using this
    have ii := fun e he p hp => ((hai e he).1 p hp).2.1
    refine hm (hN1 V G hF (fun e => L (l e)) a (fun e p => L (i e p)) ζ b
      ⟨fun e he => (P.line _ (l1' e he).1).1,
      fun e f hef hf h => l2 e f hef hf (P.inj _ (l1' e (by omega)).1 _ (l1' f hf).1 h),
      fun e he p hp => P.line _ (ii e he p hp),
      fun e he p q hpq hq h => ((hai e he).2 p q hpq hq).2
        (P.inj _ (ii e he p (by omega)) _ (ii e he q hq) h),
      fun e he p hp => P.FL _ (l1' e he).1 ((hai e he).1 p hp).1,
      fun e he p q hpq hq => ((hai e he).2 p q hpq hq).1,
      fun e he p hp => ((hai e he).1 p hp).2.2.1,
      fun e he p hp s hs => ((hζ e p he hp).1 s hs).2.1,
      fun e he p hp s hs => P.QL _ (ii e he p hp) _ ((hζ e p he hp).1 s hs).2.2.2.1,
      fun e he p hp s hs => P.FL _ (ii e he p hp) ((hζ e p he hp).1 s hs).2.2.2.2.1,
      fun e he p hp s t hst ht => ((hζ e p he hp).2 s t hst ht).2,
      fun e he p hp s t hst ht => ⟨((hζ e p he hp).2 s t hst ht).1,
        hI _ ((hζ e p he hp).1 s (by omega)).1 _ ((hζ e p he hp).1 t ht).1⟩,
      fun e he p hp s hs => ((hζ e p he hp).1 s hs).2.2.1,
      fun e he p hp s hs => ((hζ e p he hp).1 s hs).2.2.2.2.2⟩)
  have : ∀ l, ∃ (H : Finset V) (Y : Finset ℕ), l ∈ 𝒯 \ 𝒯.filter bad → #H ≤ N1 ∧ #Y ≤ N1 ∧
      ∀ a ∈ F l, ∀ i ∈ 𝒯, HubV G I L F Q N1 l i a → a ∈ H ∨ i ∈ Y := fun l => by
    by_cases hl : l ∈ 𝒯 \ 𝒯.filter bad
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hl
      obtain ⟨H, Y, h3⟩ := cover (F l) 𝒯 (fun a i => HubV G I L F Q N1 l i a) N1
        fun hb => h2 (mem_filter.2 ⟨h1, hb⟩)
      exact ⟨H, Y, fun _ => h3⟩
    · exact ⟨∅, ∅, fun h => absurd h hl⟩
  choose H Y hHY using this
  obtain ⟨c, c1, c2⟩ := dicol Y N1 _ (𝒯 \ 𝒯.filter bad) rfl fun l hl => (hHY l hl).2.1
  have hcol : ∀ n, Split G F Q I σ ((𝒯 \ 𝒯.filter bad).filter fun l => c l < n) ((k1 + 1) ^ n) := by
    intro n
    induction n with
    | zero =>
      have : ((𝒯 \ 𝒯.filter bad).filter fun l => c l < 0) = ∅ := by simp
      rw [this]
      exact Split.empty _ (by simp)
    | succ n ih =>
      rw [pow_succ]
      refine (ih.union (Split.mono (hD V G hF hm ((𝒯 \ 𝒯.filter bad).filter fun l => c l = n)
        L F Q S I (P.mono fun l hl => (mem_sdiff.1 (mem_filter.1 hl).1).1) hI H
        (fun l hl => (hHY l (mem_filter.1 hl).1).1) ?_ ?_) subset_rfl (Nat.le_succ _))).mono ?_ le_rfl
      · intro l hl i hi hne a ha hhub
        obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
        obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
        obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
        rcases (hHY l hl1).2.2 a ha1 i (mem_sdiff.1 hi1).1 hhub with h | h
        · exact ha2 h
        · exact c2 l hl1 i hi1 hne.symm h (hl2.trans hi2.symm)
      · intro i hi
        have := hDi i (mem_sdiff.1 (mem_filter.1 hi).1).1
        omega
      · intro l hl
        obtain ⟨h1, h2⟩ := mem_filter.1 hl
        by_cases h3 : c l = n
        · exact mem_union_right _ (mem_filter.2 ⟨h1, h3⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨h1, by omega⟩)
  refine ((hcol (2 * N1 + 1)).union (few (r := r) (𝒯.filter bad) (fun i hi => ?_)
    (fun i hi => hr i (mem_filter.1 hi).1) hbad)).mono (fun l hl => ?_) le_rfl
  · have := hDi i (mem_filter.1 hi).1
    omega
  · by_cases hb : l ∈ 𝒯.filter bad
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hl, hb⟩, c1 l⟩)

end PTDMAXP
