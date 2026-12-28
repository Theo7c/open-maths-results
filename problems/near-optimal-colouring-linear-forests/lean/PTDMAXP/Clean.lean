import PTDMAXP.Contact
import PTDMAXP.Hub
import PTDMAXP.Combinat

/-! # Section 3: a large family of lines without hubs -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

theorem Ct.yne' {𝓛 : Finset (Finset V)} {M L y v} (h : Ct G 𝓛 M L y v) {k l : ℕ} (hk : k < M)
    (hl : l < M) (hkl : k ≠ l) : y k ≠ y l := by
  rcases lt_or_gt_of_ne hkl with h' | h'
  · exact h.yne k l h' hl
  · exact (h.yne l k h' hk).symm

theorem Ct.vne' {𝓛 : Finset (Finset V)} {M L y v} (h : Ct G 𝓛 M L y v) {k l : ℕ} (hk : k < M)
    (hl : l < M) (hkl : k ≠ l) : v k ≠ v l := by
  rcases lt_or_gt_of_ne hkl with h' | h'
  · exact h.vne k l h' hl
  · exact (h.vne l k h' hk).symm

/-- A line contains at most one of the `v k`. -/
theorem Ct.one {𝓛 : Finset (Finset V)} {M L y v} (h : Ct G 𝓛 M L y v) {T : Finset V}
    (hT : IsLine G T) {k l : ℕ} (hk : k < M) (hl : l < M) (h1 : v k ∈ T) (h2 : v l ∈ T) :
    k = l := by
  by_contra hne
  exact h.vv k l hk hl (hT.1 _ h1 _ h2 (h.vne' hk hl hne))

/-- The outcome of Section 3: a family `𝒮` of lines with contacts `(y R k, v R k)`, `k ∈ K R`,
satisfying (H'). -/
structure Clean (G : SimpleGraph V) (𝓛 𝒮 : Finset (Finset V)) (c M m0 : ℕ)
    (y v : Finset V → ℕ → V) (K : Finset V → Finset ℕ) : Prop where
  line : ∀ L ∈ 𝓛, IsLine G L ∧ c < #L
  sub : 𝒮 ⊆ 𝓛
  ct : ∀ R ∈ 𝒮, Ct G 𝓛 M R (y R) (v R)
  K1 : ∀ R ∈ 𝒮, ∀ k ∈ K R, k < M
  K2 : ∀ R ∈ 𝒮, M ≤ #(K R) + m0
  hub : ∀ R ∈ 𝒮, ∀ i ∈ 𝒮, R ≠ i → ∀ k ∈ K R,
    #((range M).filter fun s => G.Adj (y R k) (v i s)) ≤ m0

theorem exists_clean (r m : ℕ) : ∃ N, ∀ (V : Type) (G : SimpleGraph V), KF G r →
    IndFree (eightPaths m) G → ∀ (𝓛 E : Finset (Finset V)) (M : ℕ) (y v : Finset V → ℕ → V),
      (∀ L ∈ 𝓛, IsLine G L ∧ 8 * m * r + 1 < #L) → E ⊆ 𝓛 → #𝓛 ≤ 2 * #E → 4 * N ≤ #𝓛 →
      (∀ R ∈ E, Ct G 𝓛 M R (y R) (v R)) →
      ∃ 𝒮 K, #𝓛 ≤ 4 * (2 * N + 1) * #𝒮 ∧ Clean G 𝓛 𝒮 (8 * m * r + 1) M N y v K := by
  obtain ⟨N, hN⟩ := hub r m
  refine ⟨N, fun V G hF hm 𝓛 E M y v hl hE hE2 hbig hct => ?_⟩
  let Hb : Finset V → V → Finset V → Prop := fun R a i =>
    a ∉ i ∧ N ≤ #((range M).filter fun s => G.Adj a (v i s) ∧ v i s ∉ R)
  let Bd : Finset V → Prop := fun R => ∃ (a : ℕ → V) (i : ℕ → Finset V),
    (∀ p < N, a p ∈ R ∧ i p ∈ E ∧ Hb R (a p) (i p)) ∧ ∀ p q, p < q → q < N → a p ≠ a q ∧ i p ≠ i q
  have hB : #(E.filter Bd) < N := by
    by_contra hge
    obtain ⟨R, R1, R2⟩ := exists_seq (E.filter Bd) N (by omega) ∅
    have : ∀ e, ∃ (a : ℕ → V) (i : ℕ → Finset V), e < N →
        (∀ p < N, a p ∈ R e ∧ i p ∈ E ∧ Hb (R e) (a p) (i p)) ∧
        ∀ p q, p < q → q < N → a p ≠ a q ∧ i p ≠ i q := by
      intro e
      by_cases he : e < N
      · obtain ⟨a, i, h⟩ := (mem_filter.1 (R1 e he)).2
        exact ⟨a, i, fun _ => h⟩
      · exact ⟨fun _ => y ∅ 0, fun _ => ∅, fun h => absurd h he⟩
    choose a i hai using this
    have : ∀ e p, ∃ σ : ℕ → ℕ, e < N → p < N → (∀ s < N, σ s < M ∧
        G.Adj (a e p) (v (i e p) (σ s)) ∧ v (i e p) (σ s) ∉ R e) ∧
        ∀ s t, s < t → t < N → σ s ≠ σ t := by
      intro e p
      by_cases h : e < N ∧ p < N
      · obtain ⟨σ, s1, s2⟩ := exists_seq _ N ((hai e h.1).1 p h.2).2.2.2 0
        exact ⟨σ, fun _ _ => ⟨fun s hs => by simpa using s1 s hs, s2⟩⟩
      · exact ⟨id, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose σ hσ using this
    have cc := fun e (he : e < N) p (hp : p < N) => hct _ ((hai e he).1 p hp).2.1
    refine hm (hN V G hF R a i (fun e p s => v (i e p) (σ e p s)) (fun e p s => y (i e p) (σ e p s))
      ⟨fun e he => (hl _ (hE (mem_filter.1 (R1 e he)).1)).1, R2,
      fun e he p hp => hl _ (hE ((hai e he).1 p hp).2.1),
      fun e he p q hpq hq => ((hai e he).2 p q hpq hq).2,
      fun e he p hp => ((hai e he).1 p hp).1,
      fun e he p q hpq hq => ((hai e he).2 p q hpq hq).1,
      fun e he p hp => ((hai e he).1 p hp).2.2.1,
      fun e he p hp s hs => ((hσ e p he hp).1 s hs).2.2,
      fun e he p hp s hs => (cc e he p hp).vL _ ((hσ e p he hp).1 s hs).1,
      fun e he p hp s hs => (cc e he p hp).yL _ ((hσ e p he hp).1 s hs).1,
      fun e he p hp s t hst ht => (cc e he p hp).yne' ((hσ e p he hp).1 s (by omega)).1
        ((hσ e p he hp).1 t ht).1 ((hσ e p he hp).2 s t hst ht),
      fun e he p hp s t hst ht => ⟨(cc e he p hp).vne' ((hσ e p he hp).1 s (by omega)).1
        ((hσ e p he hp).1 t ht).1 ((hσ e p he hp).2 s t hst ht),
        (cc e he p hp).vv _ _ ((hσ e p he hp).1 s (by omega)).1 ((hσ e p he hp).1 t ht).1⟩,
      fun e he p hp s hs => ((hσ e p he hp).1 s hs).2.1,
      fun e he p hp s hs => ((cc e he p hp).adj _ ((hσ e p he hp).1 s hs).1).symm⟩)
  have : ∀ R : Finset V, ∃ (H : Finset V) (Y : Finset (Finset V)), R ∈ E \ E.filter Bd →
      #H ≤ N ∧ #Y ≤ N ∧ ∀ a ∈ R, ∀ i ∈ E, Hb R a i → a ∈ H ∨ i ∈ Y := by
    intro R
    by_cases hR : R ∈ E \ E.filter Bd
    · obtain ⟨H, Y, h1, h2, h3⟩ := cover R E (Hb R) N (fun h => by
        obtain ⟨hR1, hR2⟩ := mem_sdiff.1 hR
        exact hR2 (mem_filter.2 ⟨hR1, h⟩))
      exact ⟨H, Y, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hR⟩
  choose H Y hHY using this
  obtain ⟨𝒮, S1, S2, S3⟩ := noArc Y N (E \ E.filter Bd) fun R hR => (hHY R hR).2.1
  have SE : ∀ R ∈ 𝒮, R ∈ E := fun R hR => (mem_sdiff.1 (S1 hR)).1
  refine ⟨𝒮, fun R => (range M).filter fun k => y R k ∉ H R, ?_, hl, fun R hR => hE (SE R hR),
    fun R hR => hct R (SE R hR), fun R _ k hk => mem_range.1 (mem_filter.1 hk).1, ?_, ?_⟩
  · have := le_card_sdiff (E.filter Bd) E
    have : 4 * (2 * N + 1) * #𝒮 = 4 * ((2 * N + 1) * #𝒮) := by ring
    omega
  · intro R hR
    have h1 := card_filter_add_card_filter_not (s := range M) fun k => y R k ∉ H R
    have h2 : #((range M).filter fun k => ¬ y R k ∉ H R) ≤ #(H R) := by
      refine card_le_card_of_injOn (y R) (fun k hk => ?_) fun k hk l hl' hkl => ?_
      · simpa using (mem_filter.1 hk).2
      · by_contra hne
        exact (hct R (SE R hR)).yne' (mem_range.1 (mem_filter.1 hk).1)
          (mem_range.1 (mem_filter.1 hl').1) hne hkl
    have := (hHY R (S1 hR)).1
    rw [card_range] at h1
    omega
  · intro R hR i hi hne k hk
    obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    have cR := hct R (SE R hR)
    have hki : y R k ∉ i := fun h => hne (cR.only k (mem_range.1 hk1) i (hE (SE i hi)) h).symm
    have h1 : ¬ Hb R (y R k) i := fun h => by
      rcases (hHY R (S1 hR)).2.2 _ (cR.yL k (mem_range.1 hk1)) i (SE i hi) h with h' | h'
      · exact hk2 h'
      · exact S3 R hR i hi hne h'
    have h2 : #((range M).filter fun s => G.Adj (y R k) (v i s) ∧ v i s ∉ R) < N := by
      by_contra h; exact h1 ⟨hki, by omega⟩
    have h3 : #((range M).filter fun s => v i s ∈ R) ≤ 1 := card_le_one.2 fun s hs t ht =>
      (hct i (SE i hi)).one (hl R (hE (SE R hR))).1 (mem_range.1 (mem_filter.1 hs).1)
        (mem_range.1 (mem_filter.1 ht).1) (mem_filter.1 hs).2 (mem_filter.1 ht).2
    have h4 : ((range M).filter fun s => G.Adj (y R k) (v i s)) ⊆
        ((range M).filter fun s => G.Adj (y R k) (v i s) ∧ v i s ∉ R) ∪
          (range M).filter fun s => v i s ∈ R := by
      intro s hs
      obtain ⟨a1, a2⟩ := mem_filter.1 hs
      by_cases h : v i s ∈ R
      · exact mem_union_right _ (mem_filter.2 ⟨a1, h⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨a1, a2, h⟩)
    have := (card_le_card h4).trans (card_union_le _ _)
    omega

end PTDMAXP
