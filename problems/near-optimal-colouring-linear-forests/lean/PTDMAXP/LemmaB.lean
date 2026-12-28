import PTDMAXP.CaseA
import PTDMAXP.CaseB

/-! # Lemma B: every family of big lines has a pick -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX PTD
open scoped Classical

theorem no_long_path {V : Type} {G : SimpleGraph V} {m : ℕ}
    (hm : PTDMAX.IndFree (eightPaths m) G) : ∀ p, ¬ IndPath G p (9 * m) := by
  intro p hp
  apply hm
  have hlt : ∀ x : Σ _ : Fin m, Fin 8, 9 * x.1.val + x.2.val < 9 * m := fun ⟨a, i⟩ => by
    have := a.isLt; have := i.isLt; simp only; omega
  have key : ∀ x y : Σ _ : Fin m, Fin 8, 9 * x.1.val + x.2.val < 9 * y.1.val + y.2.val →
      p (9 * x.1.val + x.2.val) ≠ p (9 * y.1.val + y.2.val) ∧
      (G.Adj (p (9 * x.1.val + x.2.val)) (p (9 * y.1.val + y.2.val)) ↔
        (eightPaths m).Adj x y) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    obtain ⟨h1, h2⟩ := hp _ _ h (hlt ⟨b, j⟩)
    refine ⟨h1, h2.trans ?_⟩
    have hi := i.isLt
    have hj := j.isLt
    simp only at h
    simp only [eightPaths, PTDMAX.pathUnion, Fin.ext_iff]
    omega
  have eqv : ∀ x y : Σ _ : Fin m, Fin 8, 9 * x.1.val + x.2.val = 9 * y.1.val + y.2.val →
      x = y := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    have hi := i.isLt
    have hj := j.isLt
    simp only at h
    obtain rfl : a = b := Fin.ext (by omega)
    obtain rfl : i = j := Fin.ext (by omega)
    rfl
  refine ⟨⟨⟨fun x => p (9 * x.1.val + x.2.val), fun x y h => ?_⟩, fun {x y} => ?_⟩⟩
  · by_contra hne
    rcases lt_trichotomy (9 * x.1.val + x.2.val) (9 * y.1.val + y.2.val) with h' | h' | h'
    · exact (key x y h').1 h
    · exact hne (eqv x y h')
    · exact (key y x h').1 h.symm
  · change G.Adj (p _) (p _) ↔ _
    rcases lt_trichotomy (9 * x.1.val + x.2.val) (9 * y.1.val + y.2.val) with h' | h' | h'
    · exact (key x y h').2
    · rw [eqv x y h']; simp
    · rw [G.adj_comm, (eightPaths m).adj_comm]; exact (key y x h').2

theorem NoPick.mono {V : Type} {G : SimpleGraph V} {h c0 h' c0' : ℕ} {𝓛 X}
    (H : NoPick G h' c0' 𝓛 X) (hh : h ≤ h') (hc : c0 ≤ c0') : NoPick G h c0 𝓛 X :=
  fun L hL S hS a b F hF c d => le_trans (by omega) (H L hL S (hS.trans hh) a b F hF c d)

/-- **Lemma B.** -/
theorem lemmaB (r m : ℕ) (hm1 : 1 ≤ m) : ∃ h c0, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    KF G r → PTDMAX.IndFree (eightPaths m) G → ∀ (𝓛 : Finset (Finset V)) (X : Finset V),
      𝓛.Nonempty → (∀ L ∈ 𝓛, IsLine G L) → ¬ NoPick G h c0 𝓛 X := by
  obtain ⟨m0, hm0⟩ := exists_clean r m
  obtain ⟨d, MB, hB⟩ := caseB r m m0
  obtain ⟨MA, hA⟩ := caseA r m m0 d (4 * (2 * m0 + 1))
  let M := MA + MB + m0 + 1
  obtain ⟨h, c0, h3⟩ := lemma3 r M (4 * Dl (9 * m) r r)
  refine ⟨h + 4 * m0, c0 + 8 * m * r + 2 + (h + 4 * m0) * r + 1,
    fun V _ G hF hm 𝓛 X h𝓛 hl hno => ?_⟩
  have big : ∀ L ∈ 𝓛, IsLine G L ∧ 8 * m * r + 1 < #L := fun L hL => by
    have h1 := hno L hL ∅ (by simp) (by simp) (by simp) ∅ (by simp) (by simp) (by simp)
    have h2 := card_le_card (inter_subset_left (s₁ := L) (s₂ := X))
    exact ⟨hl L hL, by rw [card_empty] at h1; omega⟩
  have many : h + 4 * m0 < #𝓛 := by
    by_contra hle
    obtain ⟨L, hL⟩ := h𝓛
    have h1 := hno L hL (𝓛.erase L) ((card_erase_le).trans (by omega)) (by simp)
      (fun T hT => hl T (mem_of_mem_erase hT)) ((L ∩ X) \ (𝓛.erase L).biUnion fun T => L ∩ T)
      sdiff_subset (fun y hy T hT hyT => ?_) fun y _ T hT u hu _ => ?_
    · have h2 := card_biUnion_le_card_mul (𝓛.erase L) (fun T => L ∩ T) r fun T hT =>
        F2 hF (hl L hL) (hl T (mem_of_mem_erase hT)) (ne_of_mem_erase hT).symm
      have h4 := le_card_sdiff ((𝓛.erase L).biUnion fun T => L ∩ T) (L ∩ X)
      have h5 : #(𝓛.erase L) * r ≤ (h + 4 * m0) * r :=
        Nat.mul_le_mul_right _ ((card_erase_le).trans (by omega))
      omega
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      exact h2 (mem_biUnion.2 ⟨T, hT, mem_inter.2 ⟨(mem_inter.1 h1).1, hyT⟩⟩)
    · by_cases hTL : T = L
      · exact .inl (hTL ▸ (mem_inter.1 hu).1)
      · exact .inr ⟨T, mem_erase.2 ⟨hTL, hT⟩, (mem_inter.1 hu).1⟩
  have hhalf := lemma2 hF (by omega) (no_long_path hm) X 𝓛 hl
  have : ∀ L, ∃ (y v : ℕ → V), L ∈ 𝓛.filter (fun R => #(Shared 𝓛 X R) < 4 * Dl (9 * m) r r) →
      Ct G 𝓛 M L y v := fun L => by
    obtain ⟨L0, hL0⟩ := h𝓛
    obtain ⟨x0, -⟩ := card_pos.1 (show 0 < #L0 by have := (big L0 hL0).2; omega)
    by_cases hL : L ∈ 𝓛.filter fun R => #(Shared 𝓛 X R) < 4 * Dl (9 * m) r r
    · obtain ⟨y, v, hyv⟩ := h3 V G hF 𝓛 X hl (hno.mono (by omega) (by omega)) L (mem_filter.1 hL).1
        (mem_filter.1 hL).2
      exact ⟨y, v, fun _ => hyv⟩
    · exact ⟨fun _ => x0, fun _ => x0, fun h => absurd h hL⟩
  choose y v hyv using this
  obtain ⟨𝒮, K, hS, C⟩ := hm0 V G hF hm 𝓛 _ M y v big (filter_subset _ _) hhalf (by omega) hyv
  have hS0 : 𝒮.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hS
    subst hS
    exact absurd h𝓛 (by simp)
  let All := (𝒮 ×ˢ range M).filter fun e => e.2 ∈ K e.1
  have hAll : ∀ e ∈ All, e.1 ∈ 𝒮 ∧ e.2 ∈ K e.1 := fun e he => by
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact ⟨(mem_product.1 h1).1, h2⟩
  have cAll : (M - m0) * #𝒮 ≤ #All := by
    have h1 := card_eq_sum_card_fiberwise (s := All) (t := 𝒮) (f := Prod.fst)
      fun e he => (hAll e he).1
    have h2 : ∀ R ∈ 𝒮, M - m0 ≤ #(All.filter fun e => e.1 = R) := fun R hR => by
      refine le_trans (by have := C.K2 R hR; omega) (card_le_card_of_injOn (s := K R)
        (fun k => (R, k)) (fun k hk => ?_) fun a _ b _ hab => (Prod.mk.inj hab).2)
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hR, mem_range.2 (C.K1 R hR k hk)⟩,
        hk⟩, rfl⟩)
    rw [h1, mul_comm]
    exact card_nsmul_le_sum _ _ _ h2
  let pop : Finset V × ℕ → Prop := fun e => d ≤ #(All.filter fun e' => v e'.1 e'.2 = v e.1 e.2)
  have split := card_filter_add_card_filter_not (s := All) pop
  have hpos := card_pos.2 hS0
  by_cases hc : (M - m0) * #𝒮 ≤ 2 * #(All.filter pop)
  · have p1 : 0 < (M - m0) * #𝒮 := Nat.mul_pos (by simp only [M]; omega) hpos
    refine hB M (by simp only [M]; omega) V G hF hm 𝓛 𝒮 y v K C (All.filter pop)
      (card_pos.1 (by omega)) (fun e he => hAll e (mem_filter.1 he).1) (fun e he => ?_) hc
    refine (mem_filter.1 he).2.trans (card_le_card fun e' he' => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 he'
    refine mem_filter.2 ⟨mem_filter.2 ⟨h1, ?_⟩, h2⟩
    have := (mem_filter.1 he).2
    simp only [pop] at this ⊢
    rwa [h2]
  · refine hA M (by simp only [M]; omega) V G hF hm 𝓛 𝒮 y v K C hS0 hS
      (All.filter fun e => ¬ pop e) (fun e he => hAll e (mem_filter.1 he).1) (fun u => ?_) (by omega)
    by_contra hlt
    obtain ⟨e, he⟩ := card_pos.1 (show 0 < #((All.filter fun e => ¬ pop e).filter
      fun e => v e.1 e.2 = u) by omega)
    obtain ⟨h1, rfl⟩ := mem_filter.1 he
    apply (mem_filter.1 h1).2
    have h2 := card_le_card (filter_subset_filter (fun e' => v e'.1 e'.2 = v e.1 e.2)
      (filter_subset (fun e => ¬ pop e) All))
    simp only [pop]
    omega

end PTDMAXP
