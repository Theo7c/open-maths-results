import WIT32.Lemma12
import WIT32.Num

/-! # Section 1: Lemma 4 (a centre with many star sets)

The proof here differs from the paper's (the statement does not): among any three pairwise disjoint
star sets in "general position" two must share their centre, so counting triples of star sets gives
one centre with a positive proportion of all star sets. -/
namespace WIT32
open Finset
variable {n s : ℕ} {F : Finset (Finset (Fin n))} {w : Finset (Fin n) → Finset (Fin n)}

/-- `Σs` is the family of all star sets, `ctr` a choice of centres. -/
structure Stars (s : ℕ) (F Sg : Finset (Finset (Fin n))) (ctr : Finset (Fin n) → Fin n) : Prop where
  card : ∀ T ∈ Sg, T.card = s
  centre : ∀ T ∈ Sg, IsCentre F T (ctr T)
  all : ∀ T : Finset (Fin n), T.card = s → (∃ x, IsCentre F T x) → T ∈ Sg

lemma exists_stars (hn : 1 ≤ n) (s : ℕ) (F : Finset (Finset (Fin n))) : ∃ Sg ctr, Stars s F Sg ctr := by
  classical
  have : ∀ T, ∃ x : Fin n, (∃ x, IsCentre F T x) → IsCentre F T x := by
    intro T
    by_cases h : ∃ x, IsCentre F T x
    · obtain ⟨x, hx⟩ := h; exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨0, hn⟩, fun h' => absurd h' h⟩
  choose ctr hctr using this
  refine ⟨(powersetCard s univ).filter (fun T => ∃ x, IsCentre F T x), ctr, ?_, ?_, ?_⟩
  · intro T hT; exact (mem_powersetCard.1 (mem_filter.1 hT).1).2
  · intro T hT; exact hctr T (mem_filter.1 hT).2
  · intro T h1 h2; exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h1⟩, h2⟩

/-- `D` lies in a member and contains a star set. -/
def Nice (F Sg : Finset (Finset (Fin n))) (D : Finset (Fin n)) : Prop :=
  (∃ A ∈ F, D ⊆ A) ∧ ∃ T ∈ Sg, T ⊆ D

open Classical in
/-- Lemma 3: few `d`-sets are not nice. -/
lemma lemma3 (C : Ctx s F w) (hn : 1 ≤ n) {Sg ctr} (St : Stars s F Sg ctr)
    (hF : (n - 1).choose (2 * s - 1) ≤ F.card) :
    ((powersetCard (2 * s - 1) (univ : Finset (Fin n))).filter (fun D => ¬ Nice F Sg D)).card ≤
      (s ^ 2 + 1) * n ^ (2 * s - 2) := by
  have hs := C.hs
  let p : Finset (Fin n) → Prop := fun A => ∃ x, IsCentre F (w A) x
  have h1 : (F.filter p).card + (F.filter (fun A => ¬ p A)).card = F.card :=
    card_filter_add_card_filter_not _
  have h2 : ((powersetCard (2 * s - 1) (univ : Finset (Fin n))).filter (fun D => Nice F Sg D)).card +
      ((powersetCard (2 * s - 1) (univ : Finset (Fin n))).filter (fun D => ¬ Nice F Sg D)).card =
      n.choose (2 * s - 1) := by
    rw [card_filter_add_card_filter_not]; simp
  have hst : ∀ A ∈ F.filter p, A ∈ F ∧ w A ∈ Sg := by
    intro A hA
    have hA := mem_filter.1 hA
    exact ⟨hA.1, St.all _ (C.wcard A hA.1) hA.2⟩
  have h3 : (F.filter p).card ≤
      ((powersetCard (2 * s - 1) (univ : Finset (Fin n))).filter (fun D => Nice F Sg D)).card := by
    apply card_le_card_of_injOn (fun A => A.erase (ctr (w A)))
    · intro A hA
      obtain ⟨hA, hw⟩ := hst A hA
      obtain ⟨_, a2, a3, _⟩ := C.private_of_star hA (St.centre _ hw)
      exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, a3⟩, ⟨A, hA, erase_subset _ _⟩, w A, hw, a2⟩
    · intro A hA A' hA' e
      obtain ⟨hA, hw⟩ := hst A hA
      obtain ⟨hA', hw'⟩ := hst A' hA'
      obtain ⟨_, _, _, a4⟩ := C.private_of_star hA (St.centre _ hw)
      simp only at e
      exact (a4 A' hA' (e ▸ erase_subset _ _)).symm
  have h4 : (F.filter (fun A => ¬ p A)).card ≤ s ^ 2 * n ^ (2 * s - 2) := by
    have a : (F.filter (fun A => ¬ p A)).card ≤
        s ^ 2 * n ^ (s - 2) * ((F.filter (fun A => ¬ p A)).image w).card := by
      apply card_le_mul_card_image
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
      apply C.fiber_nonstar (mem_filter.1 hA).2
      intro A' hA'
      have := mem_filter.1 hA'
      exact ⟨(mem_filter.1 this.1).1, this.2⟩
    have b : ((F.filter (fun A => ¬ p A)).image w).card ≤ n ^ s := by
      apply card_family
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
      exact C.wcard A (mem_filter.1 hA).1
    calc _ ≤ s ^ 2 * n ^ (s - 2) * n ^ s := a.trans (Nat.mul_le_mul_left _ b)
      _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have h5 : n.choose (2 * s - 1) ≤ (n - 1).choose (2 * s - 1) + n ^ (2 * s - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, 2 * s - 1 = e + 1 := ⟨2 * s - 2, by omega⟩
    rw [he, show 2 * s - 2 = e by omega, Nat.choose_succ_succ, Nat.add_sub_cancel]
    have := (Nat.choose_le_pow m e).trans (Nat.pow_le_pow_left (Nat.le_succ m) e)
    simp only [Nat.succ_eq_add_one] at *
    omega
  have h6 : (s ^ 2 + 1) * n ^ (2 * s - 2) = s ^ 2 * n ^ (2 * s - 2) + n ^ (2 * s - 2) := by ring
  omega

/-- In a set `R` in general position, star sets that meet have the same centre. -/
lemma same_centre (hs : 2 ≤ s) (hF : Uniform (2 * s) F) {Sg ctr} (St : Stars s F Sg ctr)
    {R : Finset (Fin n)} (hR : 2 * s - 1 ≤ R.card)
    (h1 : ∀ D ⊆ R, D.card = 2 * s - 1 → Nice F Sg D) (h2 : ∀ T ∈ Sg, T ⊆ R → ctr T ∉ R)
    {T T' : Finset (Fin n)} (hT : T ∈ Sg) (hT' : T' ∈ Sg) (hTR : T ⊆ R) (hTR' : T' ⊆ R)
    (hne : (T ∩ T').Nonempty) : ctr T = ctr T' := by
  classical
  have hc : (T ∪ T').card ≤ 2 * s - 1 := by
    have a := card_union_add_card_inter T T'
    rw [St.card T hT, St.card T' hT'] at a
    have := hne.card_pos
    omega
  obtain ⟨D, d1, d2, d3⟩ := exists_subsuperset_card_eq (union_subset hTR hTR') hc hR
  obtain ⟨⟨A, hA, hDA⟩, -⟩ := h1 D d2 d3
  have hone : (A \ D).card = 1 := by
    rw [card_sdiff_of_subset hDA, hF A hA, d3]; omega
  obtain ⟨a, ha⟩ := card_eq_one.1 hone
  have m1 : ctr T ∈ A \ D := mem_sdiff.2
    ⟨(St.centre T hT).2.2 A hA ((subset_union_left.trans d1).trans hDA), fun h => h2 T hT hTR (d2 h)⟩
  have m2 : ctr T' ∈ A \ D := mem_sdiff.2
    ⟨(St.centre T' hT').2.2 A hA ((subset_union_right.trans d1).trans hDA), fun h => h2 T' hT' hTR' (d2 h)⟩
  rw [ha, mem_singleton] at m1 m2
  rw [m1, m2]

/-- Three disjoint star sets in general position do not have three different centres. -/
lemma three_centres (hs : 2 ≤ s) (hF : Uniform (2 * s) F) {Sg ctr} (St : Stars s F Sg ctr)
    {T₁ T₂ T₃ : Finset (Fin n)} (t1 : T₁ ∈ Sg) (t2 : T₂ ∈ Sg) (t3 : T₃ ∈ Sg)
    (hR : (T₁ ∪ T₂ ∪ T₃).card = 3 * s)
    (h1 : ∀ D ⊆ T₁ ∪ T₂ ∪ T₃, D.card = 2 * s - 1 → Nice F Sg D)
    (h2 : ∀ T ∈ Sg, T ⊆ T₁ ∪ T₂ ∪ T₃ → ctr T ∉ T₁ ∪ T₂ ∪ T₃) :
    ctr T₁ = ctr T₂ ∨ ctr T₁ = ctr T₃ ∨ ctr T₂ = ctr T₃ := by
  classical
  have c1 := St.card _ t1
  have c2 := St.card _ t2
  have c3 := St.card _ t3
  have u1 := card_union_add_card_inter (T₁ ∪ T₂) T₃
  have u2 := card_union_add_card_inter T₁ T₂
  have d12 : Disjoint T₁ T₂ := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]; omega
  have s1 : T₁ ⊆ T₁ ∪ T₂ ∪ T₃ := subset_union_left.trans subset_union_left
  have s2 : T₂ ⊆ T₁ ∪ T₂ ∪ T₃ := subset_union_right.trans subset_union_left
  have s3 : T₃ ⊆ T₁ ∪ T₂ ∪ T₃ := subset_union_right
  have d123 : Disjoint (T₁ ∪ T₂) T₃ := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]; omega
  obtain ⟨a1, ha1⟩ : T₁.Nonempty := card_pos.1 (by omega)
  obtain ⟨a2, ha2⟩ : T₂.Nonempty := card_pos.1 (by omega)
  obtain ⟨a3, ha3⟩ : T₃.Nonempty := card_pos.1 (by omega)
  let D := T₁.erase a1 ∪ T₂.erase a2 ∪ {a3}
  have hDR : D ⊆ T₁ ∪ T₂ ∪ T₃ :=
    union_subset_union (union_subset_union (erase_subset _ _) (erase_subset _ _))
      (singleton_subset_iff.2 ha3)
  have hDc : D.card = 2 * s - 1 := by
    rw [card_union_of_disjoint, card_union_of_disjoint, card_erase_of_mem ha1, card_erase_of_mem ha2,
      card_singleton]
    · omega
    · exact disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) d12)
    · exact disjoint_of_subset_left (union_subset_union (erase_subset _ _) (erase_subset _ _))
        (disjoint_of_subset_right (singleton_subset_iff.2 ha3) d123)
  obtain ⟨-, T, hT, hTD⟩ := h1 D hDR hDc
  have hTR := hTD.trans hDR
  have cT := St.card T hT
  have same : ∀ T' ∈ Sg, T' ⊆ T₁ ∪ T₂ ∪ T₃ → (T ∩ T').Nonempty → ctr T = ctr T' :=
    fun T' hT' hR' hne => same_centre hs hF St (by omega) h1 h2 hT hT' hTR hR' hne
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have hD : ∀ x ∈ T, (x ∈ T₁ ∧ x ≠ a1) ∨ (x ∈ T₂ ∧ x ≠ a2) ∨ x = a3 := by
    intro x hx
    have := hTD hx
    simp only [D, mem_union, mem_erase, mem_singleton] at this
    tauto
  by_cases m1 : (T ∩ T₁).Nonempty
  · have e1 := same T₁ t1 s1 m1
    have m2 : ¬ (T ∩ T₂).Nonempty := fun h => n1 (e1 ▸ same T₂ t2 s2 h)
    have m3 : ¬ (T ∩ T₃).Nonempty := fun h => n2 (e1 ▸ same T₃ t3 s3 h)
    have : T ⊆ T₁.erase a1 := by
      intro x hx
      rcases hD x hx with h | h | h
      · exact mem_erase.2 ⟨h.2, h.1⟩
      · exact absurd ⟨x, mem_inter.2 ⟨hx, h.1⟩⟩ m2
      · exact absurd ⟨x, mem_inter.2 ⟨hx, h ▸ ha3⟩⟩ m3
    have := card_le_card this
    rw [card_erase_of_mem ha1] at this
    omega
  · by_cases m2 : (T ∩ T₂).Nonempty
    · have e2 := same T₂ t2 s2 m2
      have m3 : ¬ (T ∩ T₃).Nonempty := fun h => n3 (e2 ▸ same T₃ t3 s3 h)
      have : T ⊆ T₂.erase a2 := by
        intro x hx
        rcases hD x hx with h | h | h
        · exact absurd ⟨x, mem_inter.2 ⟨hx, h.1⟩⟩ m1
        · exact mem_erase.2 ⟨h.2, h.1⟩
        · exact absurd ⟨x, mem_inter.2 ⟨hx, h ▸ ha3⟩⟩ m3
      have := card_le_card this
      rw [card_erase_of_mem ha2] at this
      omega
    · have : T ⊆ {a3} := by
        intro x hx
        rcases hD x hx with h | h | h
        · exact absurd ⟨x, mem_inter.2 ⟨hx, h.1⟩⟩ m1
        · exact absurd ⟨x, mem_inter.2 ⟨hx, h.1⟩⟩ m2
        · exact mem_singleton.2 h
      have := card_le_card this
      rw [card_singleton] at this
      omega

/-- number of `k`-sets that contain some member of a family of `g`-sets -/
lemma card_above {k g : ℕ} (𝓖 𝓡 : Finset (Finset (Fin n))) (hG : ∀ D ∈ 𝓖, D.card = g)
    (hR : ∀ R ∈ 𝓡, R.card = k ∧ ∃ D ∈ 𝓖, D ⊆ R) : 𝓡.card ≤ 𝓖.card * n ^ (k - g) := by
  classical
  calc 𝓡.card ≤ (𝓖.biUnion fun D => 𝓡.filter (D ⊆ ·)).card := by
        apply card_le_card
        intro R h
        obtain ⟨_, D, hD, hDR⟩ := hR R h
        exact mem_biUnion.2 ⟨D, hD, mem_filter.2 ⟨h, hDR⟩⟩
    _ ≤ _ := by
        apply card_biUnion_le_card_mul
        intro D hD
        rw [← hG D hD]
        apply card_family_sup
        intro R h
        have h := mem_filter.1 h
        exact ⟨(hR R h.1).1, h.2⟩

open Classical in
/-- Counting triples of star sets. -/
lemma triples (C : Ctx s F w) (hn : 1 ≤ n) {Sg ctr} (St : Stars s F Sg ctr)
    (hF : (n - 1).choose (2 * s - 1) ≤ F.card) (m : ℕ)
    (hm : ∀ x, (Sg.filter (fun T => ctr T = x)).card ≤ m) :
    Sg.card ^ 3 ≤ 3 * (m * Sg.card ^ 2) +
      (2 ^ (3 * s)) ^ 3 * ((3 * s + (s ^ 2 + 1) + 1) * n ^ (3 * s - 1)) := by
  have hs := C.hs
  let 𝓓 := (powersetCard (2 * s - 1) (univ : Finset (Fin n))).filter (fun D => ¬ Nice F Sg D)
  let 𝓔 := Sg.image (fun T => insert (ctr T) T)
  let Ra := (univ : Finset (Finset (Fin n))).filter (fun R => R.card < 3 * s)
  let Rb := (powersetCard (3 * s) (univ : Finset (Fin n))).filter (fun R => ∃ D ∈ 𝓓, D ⊆ R)
  let Rc := (powersetCard (3 * s) (univ : Finset (Fin n))).filter (fun R => ∃ D ∈ 𝓔, D ⊆ R)
  have ha : Ra.card ≤ 3 * s * n ^ (3 * s - 1) := by
    calc Ra.card ≤ ((range (3 * s)).biUnion
          fun k => powersetCard k (univ : Finset (Fin n))).card := by
          apply card_le_card
          intro R hR
          exact mem_biUnion.2 ⟨R.card, mem_range.2 (mem_filter.1 hR).2, mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
      _ ≤ (range (3 * s)).card * n ^ (3 * s - 1) := by
          apply card_biUnion_le_card_mul
          intro k hk
          have hk := mem_range.1 hk
          exact (card_family (k := k) _ (fun S hS => (mem_powersetCard.1 hS).2)).trans
            (Nat.pow_le_pow_right hn (by omega))
      _ = _ := by rw [card_range]
  have hb : Rb.card ≤ (s ^ 2 + 1) * n ^ (3 * s - 1) := by
    have a := card_above (k := 3 * s) (g := 2 * s - 1) 𝓓 Rb
      (fun D hD => (mem_powersetCard.1 (mem_filter.1 hD).1).2)
      (fun R hR => ⟨(mem_powersetCard.1 (mem_filter.1 hR).1).2, (mem_filter.1 hR).2⟩)
    have b : 𝓓.card ≤ _ := lemma3 C hn St hF
    calc _ ≤ (s ^ 2 + 1) * n ^ (2 * s - 2) * n ^ (3 * s - (2 * s - 1)) :=
          a.trans (Nat.mul_le_mul_right _ b)
      _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have hc : Rc.card ≤ 1 * n ^ (3 * s - 1) := by
    have a := card_above (k := 3 * s) (g := s + 1) 𝓔 Rc (by
        intro D hD
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hD
        rw [card_insert_of_notMem (St.centre T hT).2.1, St.card T hT])
      (fun R hR => ⟨(mem_powersetCard.1 (mem_filter.1 hR).1).2, (mem_filter.1 hR).2⟩)
    have b : 𝓔.card ≤ n ^ s := card_image_le.trans (card_family Sg St.card)
    calc _ ≤ n ^ s * n ^ (3 * s - (s + 1)) := a.trans (Nat.mul_le_mul_right _ b)
      _ = _ := by rw [one_mul, ← pow_add]; congr 1; omega
  let 𝓣 := Sg ×ˢ Sg ×ˢ Sg
  let un : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Finset (Fin n) :=
    fun t => t.1 ∪ t.2.1 ∪ t.2.2
  let 𝓡 := Ra ∪ (Rb ∪ Rc)
  let T0 := 𝓣.filter (fun t => un t ∈ 𝓡)
  let T1 := 𝓣.filter (fun t => ctr t.1 = ctr t.2.1)
  let T2 := 𝓣.filter (fun t => ctr t.1 = ctr t.2.2)
  let T3 := 𝓣.filter (fun t => ctr t.2.1 = ctr t.2.2)
  have hR : 𝓡.card ≤ (3 * s + (s ^ 2 + 1) + 1) * n ^ (3 * s - 1) := by
    have a := card_union_le Ra (Rb ∪ Rc)
    have b := card_union_le Rb Rc
    have : (3 * s + (s ^ 2 + 1) + 1) * n ^ (3 * s - 1) = 3 * s * n ^ (3 * s - 1) +
      ((s ^ 2 + 1) * n ^ (3 * s - 1) + 1 * n ^ (3 * s - 1)) := by ring
    rw [this]
    exact a.trans (add_le_add ha (b.trans (add_le_add hb hc)))
  have h0 : T0.card ≤ (2 ^ (3 * s)) ^ 3 * 𝓡.card := by
    apply card_le_mul_card_image_of_maps_to (f := un) (fun t ht => (mem_filter.1 ht).2)
    intro R hR
    have hRc : R.card ≤ 3 * s := by
      simp only [𝓡, Ra, Rb, Rc, mem_union, mem_filter, mem_powersetCard] at hR
      rcases hR with h | h | h
      · exact h.2.le
      · exact h.1.2.le
      · exact h.1.2.le
    calc _ ≤ (R.powerset ×ˢ R.powerset ×ˢ R.powerset).card := by
          apply card_le_card
          intro t ht
          have := (mem_filter.1 ht).2
          simp only [mem_product, mem_powerset, ← this, un]
          exact ⟨subset_union_left.trans subset_union_left, subset_union_right.trans subset_union_left,
            subset_union_right⟩
      _ = (2 ^ R.card) ^ 3 := by simp only [card_product, card_powerset]; ring
      _ ≤ _ := by gcongr
  have hSS : (Sg ×ˢ Sg).card = Sg.card ^ 2 := by rw [card_product]; ring
  have h1 : T1.card ≤ m * Sg.card ^ 2 := by
    rw [← hSS]
    apply card_le_mul_card_image_of_maps_to (f := fun t => (t.1, t.2.2))
    · intro t ht
      have := mem_product.1 (mem_filter.1 ht).1
      exact mem_product.2 ⟨this.1, (mem_product.1 this.2).2⟩
    · rintro ⟨a, b⟩ -
      refine le_trans (card_le_card_of_injOn (fun t => t.2.1) ?_ ?_) (hm (ctr a))
      · rintro ⟨x, y, z⟩ ht
        simp only [T1, 𝓣, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, Prod.mk.injEq] at ht ⊢
        obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, rfl, rfl⟩ := ht
        exact ⟨h2, h4.symm⟩
      · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' e
        simp only [coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at ht ht' e ⊢
        exact ⟨ht.2.1.trans ht'.2.1.symm, e, ht.2.2.trans ht'.2.2.symm⟩
  have h2 : T2.card ≤ m * Sg.card ^ 2 := by
    rw [← hSS]
    apply card_le_mul_card_image_of_maps_to (f := fun t => (t.1, t.2.1))
    · intro t ht
      have := mem_product.1 (mem_filter.1 ht).1
      exact mem_product.2 ⟨this.1, (mem_product.1 this.2).1⟩
    · rintro ⟨a, b⟩ -
      refine le_trans (card_le_card_of_injOn (fun t => t.2.2) ?_ ?_) (hm (ctr a))
      · rintro ⟨x, y, z⟩ ht
        simp only [T2, 𝓣, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, Prod.mk.injEq] at ht ⊢
        obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, rfl, rfl⟩ := ht
        exact ⟨h3, h4.symm⟩
      · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' e
        simp only [coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at ht ht' e ⊢
        exact ⟨ht.2.1.trans ht'.2.1.symm, ht.2.2.trans ht'.2.2.symm, e⟩
  have h3 : T3.card ≤ m * Sg.card ^ 2 := by
    rw [← hSS]
    apply card_le_mul_card_image_of_maps_to (f := fun t => (t.1, t.2.1))
    · intro t ht
      have := mem_product.1 (mem_filter.1 ht).1
      exact mem_product.2 ⟨this.1, (mem_product.1 this.2).1⟩
    · rintro ⟨a, b⟩ -
      refine le_trans (card_le_card_of_injOn (fun t => t.2.2) ?_ ?_) (hm (ctr b))
      · rintro ⟨x, y, z⟩ ht
        simp only [T3, 𝓣, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, Prod.mk.injEq] at ht ⊢
        obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, rfl, rfl⟩ := ht
        exact ⟨h3, h4.symm⟩
      · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' e
        simp only [coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at ht ht' e ⊢
        exact ⟨ht.2.1.trans ht'.2.1.symm, ht.2.2.trans ht'.2.2.symm, e⟩
  have hcover : 𝓣 ⊆ T0 ∪ (T1 ∪ (T2 ∪ T3)) := by
    rintro ⟨x, y, z⟩ ht
    have ht' := ht
    simp only [𝓣, mem_product] at ht'
    obtain ⟨hx, hy, hz⟩ := ht'
    by_cases hbad : un (x, y, z) ∈ 𝓡
    · exact mem_union_left _ (mem_filter.2 ⟨ht, hbad⟩)
    apply mem_union_right
    simp only [𝓡, mem_union, not_or] at hbad
    obtain ⟨b1, b2, b3⟩ := hbad
    have hcard : (x ∪ y ∪ z).card = 3 * s := by
      have u1 := card_union_le (x ∪ y) z
      have u2 := card_union_le x y
      rw [St.card x hx, St.card y hy] at u2
      rw [St.card z hz] at u1
      have : ¬ (x ∪ y ∪ z).card < 3 * s := fun h => b1 (mem_filter.2 ⟨mem_univ _, h⟩)
      omega
    have hRm : x ∪ y ∪ z ∈ powersetCard (3 * s) (univ : Finset (Fin n)) :=
      mem_powersetCard.2 ⟨subset_univ _, hcard⟩
    have := three_centres hs C.unif St hx hy hz hcard (by
        intro D hD hDc
        by_contra hN
        exact b2 (mem_filter.2 ⟨hRm, D, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hDc⟩, hN⟩, hD⟩)) (by
        intro T hT hTR hin
        exact b3 (mem_filter.2 ⟨hRm, _, mem_image_of_mem _ hT, insert_subset hin hTR⟩))
    rcases this with h | h | h
    · exact mem_union_left _ (mem_filter.2 ⟨ht, h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨ht, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨ht, h⟩))
  have q0 := card_le_card hcover
  have q1 := card_union_le T0 (T1 ∪ (T2 ∪ T3))
  have q2 := card_union_le T1 (T2 ∪ T3)
  have q3 := card_union_le T2 T3
  have q4 : 𝓣.card = Sg.card ^ 3 := by simp only [𝓣, card_product]; ring
  have q5 := h0.trans (Nat.mul_le_mul_left _ hR)
  rw [q4] at q0
  omega

open Classical in
/-- Many star sets. -/
lemma many_stars (C : Ctx s F w) (hn : 1 ≤ n) {Sg ctr} (St : Stars s F Sg ctr)
    (hF : (n - 1).choose (2 * s - 1) ≤ F.card) :
    n.choose (2 * s - 1) ≤ Sg.card * n ^ (s - 1) + (s ^ 2 + 1) * n ^ (2 * s - 2) := by
  have hs := C.hs
  have h2 : ((powersetCard (2 * s - 1) (univ : Finset (Fin n))).filter (fun D => Nice F Sg D)).card +
      ((powersetCard (2 * s - 1) (univ : Finset (Fin n))).filter (fun D => ¬ Nice F Sg D)).card =
      n.choose (2 * s - 1) := by
    rw [card_filter_add_card_filter_not]; simp
  have h3 := lemma3 C hn St hF
  have h4 := card_above (k := 2 * s - 1) (g := s) Sg
    ((powersetCard (2 * s - 1) (univ : Finset (Fin n))).filter (fun D => Nice F Sg D)) St.card (by
      intro R hR
      have hR := mem_filter.1 hR
      exact ⟨(mem_powersetCard.1 hR.1).2, hR.2.2⟩)
  rw [show 2 * s - 1 - s = s - 1 by omega] at h4
  omega

open Classical in
/-- Averaging: a dense family of `s`-sets has linearly many vertices of large degree. -/
lemma averaging (hs : 2 ≤ s) (hn : 1 ≤ n) (𝒯 : Finset (Finset (Fin n))) (hT : ∀ T ∈ 𝒯, T.card = s)
    (c : ℝ) (hc : 0 < c) (h : c * (n : ℝ) ^ s ≤ 𝒯.card) :
    c / 2 * n ≤ ((univ.filter (fun z => c / 2 * (n : ℝ) ^ (s - 1) ≤
      ((𝒯.filter (fun T => z ∈ T)).card : ℝ))).card : ℝ) := by
  set W := univ.filter (fun z => c / 2 * (n : ℝ) ^ (s - 1) ≤ ((𝒯.filter (fun T => z ∈ T)).card : ℝ))
  have h1 : ∑ z : Fin n, (𝒯.filter (fun T => z ∈ T)).card = ∑ T ∈ 𝒯, T.card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Fin n))) (t := 𝒯) (fun z T => z ∈ T)
    simpa [bipartiteAbove, bipartiteBelow] using this
  have h2 : 𝒯.card ≤ ∑ T ∈ 𝒯, T.card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun T h => by rw [hT T h]; omega
  have h3 : ∀ z : Fin n, ((𝒯.filter (fun T => z ∈ T)).card : ℝ) ≤
      (if z ∈ W then (n : ℝ) ^ (s - 1) else 0) + c / 2 * (n : ℝ) ^ (s - 1) := by
    intro z
    split_ifs with hz
    · have := card_family_sup (k := s) {z} (𝒯.filter (fun T => z ∈ T)) (by
        intro T h
        have h := mem_filter.1 h
        exact ⟨hT T h.1, by simpa using h.2⟩)
      rw [card_singleton] at this
      have : ((𝒯.filter (fun T => z ∈ T)).card : ℝ) ≤ (n : ℝ) ^ (s - 1) := by exact_mod_cast this
      have : 0 ≤ c / 2 * (n : ℝ) ^ (s - 1) := by positivity
      linarith
    · have : ¬ c / 2 * (n : ℝ) ^ (s - 1) ≤ ((𝒯.filter (fun T => z ∈ T)).card : ℝ) :=
        fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩)
      linarith [not_le.1 this]
  have h4 : (𝒯.card : ℝ) ≤ W.card * (n : ℝ) ^ (s - 1) + n * (c / 2 * (n : ℝ) ^ (s - 1)) := by
    calc (𝒯.card : ℝ) ≤ ∑ z : Fin n, ((𝒯.filter (fun T => z ∈ T)).card : ℝ) := by
          rw [← h1] at h2; exact_mod_cast h2
      _ ≤ _ := sum_le_sum fun z _ => h3 z
      _ = _ := by rw [sum_add_distrib]; simp
  have hX : (0 : ℝ) < n := by exact_mod_cast hn
  have h5 : (n : ℝ) ^ s = n * (n : ℝ) ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : (0 : ℝ) < (n : ℝ) ^ (s - 1) := by positivity
  rw [h5] at h
  have h6 : (c / 2 * n) * (n : ℝ) ^ (s - 1) ≤ W.card * (n : ℝ) ^ (s - 1) := by linarith
  exact le_of_mul_le_mul_right h6 hp

theorem lemma4 : Lemma4 := by
  classical
  intro s hs
  obtain ⟨cb, hcb, N1, hN1⟩ := choose_lower (2 * s - 1) 1 one_pos
  obtain ⟨N2, hN2⟩ := absorb (s ^ 2 + 1) (cb / 2) (by positivity) (2 * s - 2)
  let K : ℕ := (2 ^ (3 * s)) ^ 3 * (3 * s + (s ^ 2 + 1) + 1)
  let a : ℝ := cb / 2
  have ha : 0 < a := by positivity
  obtain ⟨N3, hN3⟩ := absorb K (a ^ 3 / 4) (by positivity) (3 * s - 1)
  refine ⟨a / 12 / 2, by positivity, N1 + N2 + N3 + 1, ?_⟩
  intro n hn F hF hw hcard
  have hN1 := hN1 n (by omega) n (by simp)
  have hN2 := hN2 n (by omega)
  have hN3 := hN3 n (by omega)
  have hn1 : 1 ≤ n := by omega
  have hX : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨w, C⟩ := exists_ctx hs hF hw
  obtain ⟨Sg, ctr, St⟩ := exists_stars hn1 s F
  have hS : a * (n : ℝ) ^ s ≤ Sg.card := by
    have h1 := many_stars C hn1 St hcard
    have h1 : ((n.choose (2 * s - 1) : ℕ) : ℝ) ≤
        Sg.card * (n : ℝ) ^ (s - 1) + (s ^ 2 + 1) * (n : ℝ) ^ (2 * s - 2) := by exact_mod_cast h1
    rw [show 2 * s - 2 + 1 = 2 * s - 1 by omega] at hN2
    have h2 : (n : ℝ) ^ (2 * s - 1) = (n : ℝ) ^ s * (n : ℝ) ^ (s - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h2] at hN1 hN2
    have h3 : (a * (n : ℝ) ^ s) * (n : ℝ) ^ (s - 1) ≤ Sg.card * (n : ℝ) ^ (s - 1) := by
      simp only [a]; linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hSpos : (0 : ℝ) < Sg.card := lt_of_lt_of_le (by positivity) hS
  have hex : ∃ o, a / 12 * (n : ℝ) ^ s ≤ ((Sg.filter (fun T => ctr T = o)).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 := triples C hn1 St hcard ⌊a / 12 * (n : ℝ) ^ s⌋₊
      (fun x => Nat.le_floor (hcon x).le)
    have h2 : (⌊a / 12 * (n : ℝ) ^ s⌋₊ : ℝ) ≤ a / 12 * (n : ℝ) ^ s := Nat.floor_le (by positivity)
    have h3 : (Sg.card : ℝ) ^ 3 ≤ 3 * ((⌊a / 12 * (n : ℝ) ^ s⌋₊ : ℝ) * (Sg.card : ℝ) ^ 2) +
        K * (n : ℝ) ^ (3 * s - 1) := by
      have : (2 ^ (3 * s)) ^ 3 * ((3 * s + (s ^ 2 + 1) + 1) * n ^ (3 * s - 1)) =
        K * n ^ (3 * s - 1) := by simp only [K]; ring
      rw [this] at h1
      exact_mod_cast h1
    rw [show 3 * s - 1 + 1 = 3 * s by omega] at hN3
    have h4 : a ^ 3 / 4 * (n : ℝ) ^ (3 * s) ≤ (Sg.card : ℝ) ^ 3 / 4 := by
      have := pow_le_pow_left₀ (by positivity) hS 3
      have e : (a * (n : ℝ) ^ s) ^ 3 = a ^ 3 * (n : ℝ) ^ (3 * s) := by
        rw [mul_pow, ← pow_mul, mul_comm s 3]
      rw [e] at this
      linarith
    have h5 : (⌊a / 12 * (n : ℝ) ^ s⌋₊ : ℝ) * (Sg.card : ℝ) ^ 2 ≤ (Sg.card / 12) * (Sg.card : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have h6 : (Sg.card / 12 : ℝ) * (Sg.card : ℝ) ^ 2 = (Sg.card : ℝ) ^ 3 / 12 := by ring
    have h7 : (0 : ℝ) < (Sg.card : ℝ) ^ 3 := by positivity
    linarith
  obtain ⟨o, ho⟩ := hex
  have hmem : ∀ T ∈ Sg.filter (fun T => ctr T = o), T.card = s ∧ IsCentre F T o := by
    intro T hT
    obtain ⟨h1, rfl⟩ := mem_filter.1 hT
    exact ⟨St.card T h1, St.centre T h1⟩
  have hav := averaging hs hn1 (Sg.filter (fun T => ctr T = o)) (fun T hT => (hmem T hT).1)
    (a / 12) (by positivity) ho
  refine ⟨o, _, ?_, hav, ?_⟩
  · intro h
    have h := (mem_filter.1 h).2
    have : ((Sg.filter (fun T => ctr T = o)).filter (fun T => o ∈ T)) = ∅ := by
      apply filter_eq_empty_iff.2
      intro T hT hoT
      exact (hmem T hT).2.2.1 hoT
    rw [this, card_empty, Nat.cast_zero] at h
    have : 0 < a / 12 / 2 * (n : ℝ) ^ (s - 1) := by positivity
    linarith
  · intro z hz
    refine ⟨_, (mem_filter.1 hz).2, ?_⟩
    intro T hT
    have hT := mem_filter.1 hT
    exact ⟨(hmem T hT.1).1, hT.2, (hmem T hT.1).2⟩

end WIT32
