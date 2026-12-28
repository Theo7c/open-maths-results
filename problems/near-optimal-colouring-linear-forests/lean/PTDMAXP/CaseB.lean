import PTDMAXP.CoreB
import PTDMAXP.Combinat

/-! # Case B: many contacts whose second vertex is popular -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

theorem hub_inj {m0 N M : ℕ} {P : ℕ → Prop} {g : ℕ → ℕ} (g1 : ∀ s < N, g s < M)
    (g2 : ∀ s t, s < t → t < N → g s ≠ g t) (H : #((range M).filter P) ≤ m0) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s < N ∧ P (g s)) : #S ≤ m0 := by
  refine le_trans (card_le_card_of_injOn g (fun i hi => ?_) fun i hi j hj hij => ?_) H
  · obtain ⟨h1, h2⟩ := hS i hi
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (g1 i h1), h2⟩)
  · rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (g2 i j h (hS j hj).1)
    · exact h
    · exact absurd hij.symm (g2 j i h (hS i hi).1)

theorem caseB (r m m0 : ℕ) : ∃ d M0, ∀ M ≥ M0, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    KF G r → IndFree (eightPaths m) G → ∀ 𝓛 𝒮 y v K,
      Clean G 𝓛 𝒮 (8 * m * r + 1) M m0 y v K →
      ∀ E : Finset (Finset V × ℕ), E.Nonempty → (∀ e ∈ E, e.1 ∈ 𝒮 ∧ e.2 ∈ K e.1) →
      (∀ e ∈ E, d ≤ #(E.filter fun e' => v e'.1 e'.2 = v e.1 e.2)) →
      (M - m0) * #𝒮 ≤ 2 * #E → False := by
  obtain ⟨N0, hN0⟩ := coreB r m m0
  obtain ⟨N, hN, hNpos⟩ : ∃ N, N0 ≤ N ∧ 0 < N := ⟨N0 + 1, by omega, by omega⟩
  refine ⟨4 * (2 * N), m0 + 1 + N + 8 * (2 * N),
    fun M hM V _ G hF hm 𝓛 𝒮 y v K C E hE0 hE hd hcard => ?_⟩
  let q : Finset V × ℕ → Finset V × V := fun e => (e.1, v e.1 e.2)
  have qi : Set.InjOn q E := by
    rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
    simp only [q, Prod.mk.injEq] at heq
    obtain ⟨rfl, h2⟩ := heq
    by_contra hne
    exact (C.ct a (hE _ h).1).vne' (C.K1 _ (hE _ h).1 _ (hE _ h).2) (C.K1 _ (hE _ h').1 _ (hE _ h').2)
      (fun h => hne (congrArg (Prod.mk a) h)) h2
  have c0 : #(E.image q) = #E := card_image_of_injOn qi
  have c1 : #((E.image q).image Prod.fst) ≤ #𝒮 := card_le_card fun R hR => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hR
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (hE e he).1
  have c2 : 4 * (2 * N) * #((E.image q).image Prod.snd) ≤ #E := by
    rw [image_image]
    have : ∀ u ∈ E.image (Prod.snd ∘ q), 4 * (2 * N) ≤ #(E.filter fun e => (Prod.snd ∘ q) e = u) := by
      intro u hu
      obtain ⟨e, he, rfl⟩ := mem_image.1 hu
      exact hd e he
    exact mul_card_image_le_card _ _ this
  have c3 : 8 * (2 * N) * #𝒮 ≤ (M - m0) * #𝒮 := Nat.mul_le_mul_right _ (by omega)
  have hpos := card_pos.2 hE0
  obtain ⟨E', hE', ⟨e0, he0⟩, hdeg⟩ := mindeg (2 * N) _ (E.image q) rfl (by
    suffices 2 * N * (#((E.image q).image Prod.fst) + #((E.image q).image Prod.snd)) <
      #(E.image q) by convert this
    rw [c0]
    have c4 := Nat.mul_le_mul_left (2 * N) c1
    have e1 : 8 * (2 * N) * #𝒮 = 8 * (2 * N * #𝒮) := by ring
    have e2 : 4 * (2 * N) * #((E.image q).image Prod.snd) =
      4 * (2 * N * #((E.image q).image Prod.snd)) := by ring
    rw [mul_add]
    omega)
  have : ∀ R u, ∃ k, (R, u) ∈ E' → R ∈ 𝒮 ∧ k ∈ K R ∧ v R k = u := by
    intro R u
    by_cases h : (R, u) ∈ E'
    · obtain ⟨e, he, heq⟩ := mem_image.1 (hE' h)
      simp only [q, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨e.2, fun _ => ⟨(hE e he).1, (hE e he).2, rfl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose κ hκ using this
  have row : ∀ R u, (R, u) ∈ E' → 2 * N ≤ #((E'.filter fun x => x.1 = R).image Prod.snd) := by
    intro R u h
    rw [card_image_of_injOn]
    · convert (hdeg _ h).1
    · intro a ha b hb hab
      exact Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) hab
  have col : ∀ R u, (R, u) ∈ E' → 2 * N ≤ #((E'.filter fun x => x.2 = u).image Prod.fst) := by
    intro R u h
    rw [card_image_of_injOn]
    · convert (hdeg _ h).2
    · intro a ha b hb hab
      exact Prod.ext hab ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have rowm : ∀ R u, u ∈ (E'.filter fun x => x.1 = R).image Prod.snd → (R, u) ∈ E' := by
    intro R u h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    obtain ⟨h1, rfl⟩ := mem_filter.1 hx
    exact h1
  have colm : ∀ R u, R ∈ (E'.filter fun x => x.2 = u).image Prod.fst → (R, u) ∈ E' := by
    intro R u h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    obtain ⟨h1, rfl⟩ := mem_filter.1 hx
    exact h1
  obtain ⟨i, i1, i2⟩ := exists_seq _ N (le_trans (by omega) (col e0.1 e0.2 he0)) e0.1
  have i1' := fun f hf => colm _ _ (i1 f hf)
  have : ∀ f, ∃ z : ℕ → V, f < N → (∀ j < N, (i f, z j) ∈ E') ∧ ∀ j l, j < l → l < N → z j ≠ z l := by
    intro f
    by_cases hf : f < N
    · obtain ⟨z, z1, z2⟩ := exists_seq _ N (le_trans (by omega) (row _ _ (i1' f hf))) e0.2
      exact ⟨z, fun _ => ⟨fun j hj => rowm _ _ (z1 j hj), z2⟩⟩
    · exact ⟨fun _ => e0.2, fun h => absurd h hf⟩
  choose z hz using this
  have : ∀ f j, ∃ R : ℕ → Finset V, f < N → j < N → (∀ k < N, (R k, z f j) ∈ E' ∧
      ∀ g < N, R k ≠ i g) ∧ ∀ k l, k < l → l < N → R k ≠ R l := by
    intro f j
    by_cases h : f < N ∧ j < N
    · have h1 := col _ _ ((hz f h.1).1 j h.2)
      have h2 := le_card_sdiff ((range N).image i) ((E'.filter fun x => x.2 = z f j).image Prod.fst)
      have h3 : #((range N).image i) ≤ N := card_image_le.trans (by simp)
      obtain ⟨R, R1, R2⟩ := exists_seq (((E'.filter fun x => x.2 = z f j).image Prod.fst) \
        (range N).image i) N (by omega) ∅
      refine ⟨R, fun _ _ => ⟨fun k hk => ?_, R2⟩⟩
      obtain ⟨a1, a2⟩ := mem_sdiff.1 (R1 k hk)
      exact ⟨colm _ _ a1, fun g hg e => a2 (mem_image.2 ⟨g, mem_range.2 hg, e.symm⟩)⟩
    · exact ⟨fun _ => ∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose R hR using this
  have zz := fun f hf j hj => hκ _ _ ((hz f hf).1 j hj)
  have RR := fun f hf j hj k hk => hκ _ _ (((hR f j hf hj).1 k hk).1)
  have : ∀ f j k, ∃ σ : ℕ → ℕ, f < N → j < N → k < N →
      (∀ s < N, σ s ∈ (K (R f j k)).erase (κ (R f j k) (z f j))) ∧
        ∀ s t, s < t → t < N → σ s ≠ σ t := by
    intro f j k
    by_cases h : f < N ∧ j < N ∧ k < N
    · obtain ⟨h1, h2, -⟩ := RR f h.1 j h.2.1 k h.2.2
      have h3 := C.K2 _ h1
      obtain ⟨σ, hσ⟩ := exists_seq ((K (R f j k)).erase (κ (R f j k) (z f j))) N
        (by rw [card_erase_of_mem h2]; omega) 0
      exact ⟨σ, fun _ _ _ => hσ⟩
    · exact ⟨id, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose σ hσ using this
  have cz := fun f hf j hj => C.ct _ (zz f hf j hj).1
  have cr := fun f hf j hj k hk => C.ct _ (RR f hf j hj k hk).1
  have kz := fun f hf j hj => C.K1 _ (zz f hf j hj).1 _ (zz f hf j hj).2.1
  have kr := fun f hf j hj k hk => C.K1 _ (RR f hf j hj k hk).1 _ (RR f hf j hj k hk).2.1
  have ss := fun f hf j hj k hk s hs => mem_erase.1 ((hσ f j k hf hj hk).1 s hs)
  have sM := fun f hf j hj k hk s hs => C.K1 _ (RR f hf j hj k hk).1 _ (ss f hf j hj k hk s hs).2
  have κne : ∀ f < N, ∀ j l, j < l → l < N → κ (i f) (z f j) ≠ κ (i f) (z f l) := by
    intro f hf j l hjl hl h
    apply (hz f hf).2 j l hjl hl
    rw [← (zz f hf j (by omega)).2.2, ← (zz f hf l hl).2.2, h]
  refine hm (hN0 N hN V G hF 𝓛 C.line i (fun f j => y (i f) (κ (i f) (z f j)))
    (fun f j => v (i f) (κ (i f) (z f j))) R (fun f j k => y (R f j k) (κ (R f j k) (z f j)))
    (fun f j k s => y (R f j k) (σ f j k s)) (fun f j k s => v (R f j k) (σ f j k s))
    ⟨fun f hf => C.sub (zz f hf 0 hNpos).1, i2,
    fun f hf => (cz f hf 0 hNpos).comp (fun j => κ (i f) (z f j)) (kz f hf) (κne f hf),
    fun f hf j hj k hk => C.sub (RR f hf j hj k hk).1, fun f hf j hj => (hR f j hf hj).2,
    fun f hf j hj k hk => ((hR f j hf hj).1 k hk).2,
    fun f hf j hj k hk => (cr f hf j hj k hk).yL _ (kr f hf j hj k hk),
    fun f hf j hj k hk => (cr f hf j hj k hk).only _ (kr f hf j hj k hk), ?_, ?_, ?_,
    fun f hf j hj k hk => (cr f hf j hj k hk).comp _ (sM f hf j hj k hk) (hσ f j k hf hj hk).2,
    ?_, ?_⟩)
  · intro f hf j hj k hk
    have := (cr f hf j hj k hk).vL _ (kr f hf j hj k hk)
    change v (i f) (κ (i f) (z f j)) ∉ R f j k
    rw [(zz f hf j hj).2.2]
    rwa [(RR f hf j hj k hk).2.2] at this
  · intro f hf j hj k hk
    have := ((cr f hf j hj k hk).adj _ (kr f hf j hj k hk)).symm
    change G.Adj (v (i f) (κ (i f) (z f j))) _
    rw [(zz f hf j hj).2.2]
    rwa [(RR f hf j hj k hk).2.2] at this
  · intro f hf j hj k hk g hg
    exact hub_inj (kz g hg) (κne g hg) (C.hub _ (RR f hf j hj k hk).1 _ (zz g hg 0 hNpos).1
      (((hR f j hf hj).1 k hk).2 g hg) _ (RR f hf j hj k hk).2.1)
  · intro f hf j hj k hk s hs
    have h1 := ss f hf j hj k hk s hs
    exact ⟨(cr f hf j hj k hk).nadj _ _ (kr f hf j hj k hk) (sM f hf j hj k hk s hs) h1.1.symm,
      (cr f hf j hj k hk).yne' (kr f hf j hj k hk) (sM f hf j hj k hk s hs) h1.1.symm⟩
  · intro f hf j hj k hk g hg l hl t ht hne
    exact hub_inj (sM f hf j hj k hk) (hσ f j k hf hj hk).2 (C.hub _ (RR g hg l hl t ht).1 _
      (RR f hf j hj k hk).1 hne.symm _ (RR g hg l hl t ht).2.1)

end PTDMAXP
