import PTDMAXP.CoreA

/-! # Case A: many contacts whose second vertex is not popular -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

theorem caseA (r m m0 d κ : ℕ) : ∃ M0, ∀ M ≥ M0, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    KF G r → IndFree (eightPaths m) G → ∀ 𝓛 𝒮 y v K,
      Clean G 𝓛 𝒮 (8 * m * r + 1) M m0 y v K → 𝒮.Nonempty → #𝓛 ≤ κ * #𝒮 →
      ∀ E : Finset (Finset V × ℕ), (∀ e ∈ E, e.1 ∈ 𝒮 ∧ e.2 ∈ K e.1) →
      (∀ u, #(E.filter fun e => v e.1 e.2 = u) ≤ d) → (M - m0) * #𝒮 ≤ 2 * #E → False := by
  obtain ⟨N0, hN0⟩ := coreA r m m0
  obtain ⟨N', hN'⟩ := ramsey2 (κ := Prop) (N0 + 2)
  refine ⟨m0 + 1 + N0 + 2 * (N0 * (1 + r) + κ * (d * N' + 1)),
    fun M hM V _ G hF hm 𝓛 𝒮 y v K C hS hk E hE hd hcard => ?_⟩
  obtain ⟨R0, hR0⟩ := hS
  have ln : ∀ L ∈ 𝓛, IsLine G L := fun L hL => (C.line L hL).1
  have hct := fun e (he : e ∈ E) => C.ct e.1 (hE e he).1
  have hkM := fun e (he : e ∈ E) => C.K1 e.1 (hE e he).1 e.2 (hE e he).2
  have : ∀ u, ∃ T, (∃ T ∈ 𝓛, u ∈ T) → T ∈ 𝓛 ∧ u ∈ T := fun u => by
    by_cases h : ∃ T ∈ 𝓛, u ∈ T
    · obtain ⟨T, hT⟩ := h; exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose Tc hTc using this
  have hTv : ∀ e ∈ E, Tc (v e.1 e.2) ∈ 𝓛 ∧ v e.1 e.2 ∈ Tc (v e.1 e.2) := fun e he =>
    hTc _ ((hct e he).vB _ (hkM e he))
  have step : ∀ Ts Us : Finset (Finset V), #Ts ≤ N0 → #Us ≤ N0 →
      (∀ U ∈ Us, ∀ R ∈ 𝒮, #(R ∩ U) ≤ r) →
      ∃ (T U : Finset V) (R : ℕ → Finset V) (k : ℕ → ℕ), T ∉ Ts ∧ T ∈ 𝓛 ∧
        (∀ R ∈ 𝒮, #(R ∩ U) ≤ r) ∧
        (∀ p < N0, R p ∈ 𝒮 ∧ k p ∈ K (R p) ∧ v (R p) (k p) ∈ T ∧
          ∀ U ∈ Us, y (R p) (k p) ∉ U) ∧
        (∀ p q, p < q → q < N0 → R p ≠ R q ∧ v (R p) (k p) ≠ v (R q) (k q)) ∧
        ((∀ p q, p < q → q < N0 → ¬ G.Adj (y (R p) (k p)) (y (R q) (k q))) ∨
          (IsLine G U ∧ ∀ p < N0, y (R p) (k p) ∈ U)) := by
    intro Ts Us hTs hUs hUr
    let P1 : Finset V × ℕ → Prop := fun e => Tc (v e.1 e.2) ∈ Ts
    let P2 : Finset V × ℕ → Prop := fun e => ∃ U ∈ Us, y e.1 e.2 ∈ U
    have c1 : #(E.filter P1) ≤ N0 * #𝒮 := by
      refine (card_le_mul_card_image_of_maps_to (t := 𝒮) (f := Prod.fst)
        (fun e he => (hE e (mem_filter.1 he).1).1) N0 fun R hR => ?_)
      refine le_trans (card_le_card_of_injOn (t := Ts) (fun e => Tc (v e.1 e.2)) ?_ ?_) hTs
      · intro e he
        exact (mem_filter.1 (mem_filter.1 he).1).2
      · intro e he e' he' h
        obtain ⟨h1, h2⟩ := mem_filter.1 he
        obtain ⟨h1', h2'⟩ := mem_filter.1 he'
        have hEe := (mem_filter.1 h1).1
        have hEe' := (mem_filter.1 h1').1
        obtain ⟨a, b⟩ := e
        obtain ⟨a', b'⟩ := e'
        simp only at h2 h2' h
        subst h2
        subst h2'
        have := (hct _ hEe).one (ln _ (hTv _ hEe).1) (hkM _ hEe) (hkM _ hEe') (hTv _ hEe).2
          (h ▸ (hTv _ hEe').2)
        simp only at this
        rw [this]
    have c2 : #(E.filter P2) ≤ N0 * r * #𝒮 := by
      refine (card_le_mul_card_image_of_maps_to (t := 𝒮) (f := Prod.fst)
        (fun e he => (hE e (mem_filter.1 he).1).1) (N0 * r) fun R hR => ?_)
      have h1 := card_biUnion_le_card_mul Us (fun U => R ∩ U) r fun U hU => hUr U hU R hR
      refine le_trans (card_le_card_of_injOn (t := Us.biUnion fun U => R ∩ U)
        (fun e => y e.1 e.2) ?_ ?_) (h1.trans (Nat.mul_le_mul_right _ hUs))
      · intro e he
        obtain ⟨h1, h2⟩ := mem_filter.1 he
        obtain ⟨h3, U, hU, h4⟩ := mem_filter.1 h1
        subst h2
        exact mem_biUnion.2 ⟨U, hU, mem_inter.2 ⟨(hct e h3).yL _ (hkM e h3), h4⟩⟩
      · intro e he e' he' h
        obtain ⟨h1, h2⟩ := mem_filter.1 he
        obtain ⟨h1', h2'⟩ := mem_filter.1 he'
        have hEe := (mem_filter.1 h1).1
        have hEe' := (mem_filter.1 h1').1
        obtain ⟨a, b⟩ := e
        obtain ⟨a', b'⟩ := e'
        simp only at h2 h2' h
        subst h2
        subst h2'
        by_contra hne
        exact (hct _ hEe).yne' (hkM _ hEe) (hkM _ hEe') (fun h => hne (by simp only at h; rw [h])) h
    let E1 := (E \ E.filter P1) \ E.filter P2
    have c3 : #𝓛 * (d * N' + 1) ≤ #E1 := by
      have a1 := le_card_sdiff (E.filter P1) E
      have a2 := le_card_sdiff (E.filter P2) (E \ E.filter P1)
      have a3 : (N0 * (1 + r) + κ * (d * N' + 1)) * 2 * #𝒮 ≤ (M - m0) * #𝒮 :=
        Nat.mul_le_mul_right _ (by omega)
      have a4 : #𝓛 * (d * N' + 1) ≤ κ * #𝒮 * (d * N' + 1) := Nat.mul_le_mul_right _ hk
      have a5 : (N0 * (1 + r) + κ * (d * N' + 1)) * 2 * #𝒮 =
        2 * (N0 * #𝒮) + 2 * (N0 * r * #𝒮) + 2 * (κ * #𝒮 * (d * N' + 1)) := by ring
      change _ ≤ #((E \ E.filter P1) \ E.filter P2)
      omega
    obtain ⟨T, hT, hTc'⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := E1) (t := 𝓛)
      (f := fun e => Tc (v e.1 e.2)) (fun e he => (hTv e
        (mem_sdiff.1 (mem_sdiff.1 he).1).1).1) ⟨R0, C.sub hR0⟩ c3
    set F := E1.filter fun e => Tc (v e.1 e.2) = T
    have hFp : ∀ e ∈ F, e ∈ E ∧ v e.1 e.2 ∈ T ∧ T ∉ Ts ∧ ∀ U ∈ Us, y e.1 e.2 ∉ U := by
      intro e he
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      obtain ⟨h1, h3⟩ := mem_sdiff.1 h1
      obtain ⟨h1, h4⟩ := mem_sdiff.1 h1
      refine ⟨h1, h2 ▸ (hTv e h1).2, fun h => h4 (mem_filter.2 ⟨h1, ?_⟩), fun U hU h =>
        h3 (mem_filter.2 ⟨h1, U, hU, h⟩)⟩
      change Tc _ ∈ Ts
      rwa [h2]
    have c4 : N' ≤ #(F.image fun e => v e.1 e.2) := by
      have h1 := card_le_mul_card_image (s := F) (f := fun e => v e.1 e.2) d fun u _ =>
        (card_le_card (filter_subset_filter _ fun e he => (hFp e he).1)).trans (hd u)
      by_contra h
      have := Nat.mul_le_mul_left d (show #(F.image fun e => v e.1 e.2) ≤ N' by omega)
      omega
    obtain ⟨e0, he0⟩ := card_pos.1 (show 0 < #F by omega)
    obtain ⟨u, u1, u2⟩ := exists_seq _ N' c4 (v e0.1 e0.2)
    have : ∀ i, ∃ e, i < N' → e ∈ F ∧ v e.1 e.2 = u i := fun i => by
      by_cases hi : i < N'
      · obtain ⟨e, h1, h2⟩ := mem_image.1 (u1 i hi)
        exact ⟨e, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨e0, fun h => absurd h hi⟩
    choose ε hε using this
    obtain ⟨φ, f1, f2, A, f3⟩ := hN' fun i j => G.Adj (y (ε i).1 (ε i).2) (y (ε j).1 (ε j).2)
    have hφ : ∀ p < N0 + 2, ε (φ p) ∈ F := fun p hp => (hε _ (f1 p hp)).1
    have vne : ∀ p q, p < q → q < N0 + 2 →
        v (ε (φ p)).1 (ε (φ p)).2 ≠ v (ε (φ q)).1 (ε (φ q)).2 := fun p q hpq hq => by
      rw [(hε _ (f1 p (by omega))).2, (hε _ (f1 q hq)).2]
      exact u2 _ _ (f2 p q hpq hq) (f1 q hq)
    have Rne : ∀ p q, p < q → q < N0 + 2 → (ε (φ p)).1 ≠ (ε (φ q)).1 := fun p q hpq hq h => by
      have h1 := hFp _ (hφ p (by omega))
      have h2 := hFp _ (hφ q hq)
      apply vne p q hpq hq
      have h3 := (hct _ h1.1).one (ln T hT) (hkM _ h1.1) (l := (ε (φ q)).2)
        (by have := hkM _ h2.1; exact this) h1.2.1 (h ▸ h2.2.1)
      rw [h3, h]
    have base : ∀ p < N0, (ε (φ p)).1 ∈ 𝒮 ∧ (ε (φ p)).2 ∈ K (ε (φ p)).1 ∧
        v (ε (φ p)).1 (ε (φ p)).2 ∈ T ∧ ∀ U ∈ Us, y (ε (φ p)).1 (ε (φ p)).2 ∉ U := fun p hp => by
      have h1 := hFp _ (hφ p (by omega))
      exact ⟨(hE _ h1.1).1, (hE _ h1.1).2, h1.2.1, h1.2.2.2⟩
    by_cases hA : A
    · obtain ⟨U, hU, hUl⟩ := exists_line (G := G)
        ((range (N0 + 2)).image fun p => y (ε (φ p)).1 (ε (φ p)).2) (by
          intro a ha b hb hab
          obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
          rw [mem_range] at hp hq
          rcases lt_trichotomy p q with h | h | h
          · have := f3 p q h hq; rw [this]; exact hA
          · exact absurd (by rw [h]) hab
          · have := f3 q p h hp; exact G.symm.symm _ _ (by rw [this]; exact hA))
      have hU' : ∀ p < N0 + 2, y (ε (φ p)).1 (ε (φ p)).2 ∈ U := fun p hp =>
        hU (mem_image.2 ⟨p, mem_range.2 hp, rfl⟩)
      refine ⟨T, U, fun p => (ε (φ p)).1, fun p => (ε (φ p)).2, (hFp e0 he0).2.2.1, hT,
        fun R hR => F2 hF (ln R (C.sub hR)) hUl fun e => ?_, base,
        fun p q hpq hq => ⟨Rne p q hpq (by omega), vne p q hpq (by omega)⟩,
        .inr ⟨hUl, fun p hp => hU' p (by omega)⟩⟩
      subst e
      have a0 := hFp _ (hφ 0 (by omega))
      have a1 := hFp _ (hφ 1 (by omega))
      exact Rne 0 1 (by omega) (by omega) (((hct _ a0.1).only _ (hkM _ a0.1) R (C.sub hR)
        (hU' 0 (by omega))).symm.trans ((hct _ a1.1).only _ (hkM _ a1.1) R (C.sub hR)
        (hU' 1 (by omega))))
    · refine ⟨T, ∅, fun p => (ε (φ p)).1, fun p => (ε (φ p)).2, (hFp e0 he0).2.2.1, hT,
        fun R hR => by simp, base,
        fun p q hpq hq => ⟨Rne p q hpq (by omega), vne p q hpq (by omega)⟩,
        .inl fun p q hpq hq h => hA ?_⟩
      have := f3 p q hpq (by omega)
      rwa [this] at h
  obtain ⟨s, s1, s2⟩ := greedy (α := Finset V × Finset V × (ℕ → Finset V) × (ℕ → ℕ)) N0
    (fun _ x => x.1 ∈ 𝓛 ∧ (∀ R ∈ 𝒮, #(R ∩ x.2.1) ≤ r) ∧
        (∀ p < N0, x.2.2.1 p ∈ 𝒮 ∧ x.2.2.2 p ∈ K (x.2.2.1 p) ∧
          v (x.2.2.1 p) (x.2.2.2 p) ∈ x.1) ∧
        (∀ p q, p < q → q < N0 → x.2.2.1 p ≠ x.2.2.1 q ∧
          v (x.2.2.1 p) (x.2.2.2 p) ≠ v (x.2.2.1 q) (x.2.2.2 q)) ∧
        ((∀ p q, p < q → q < N0 →
          ¬ G.Adj (y (x.2.2.1 p) (x.2.2.2 p)) (y (x.2.2.1 q) (x.2.2.2 q))) ∨
          (IsLine G x.2.1 ∧ ∀ p < N0, y (x.2.2.1 p) (x.2.2.2 p) ∈ x.2.1)))
    (fun _ _ x x' => x.1 ≠ x'.1 ∧ ∀ p < N0, y (x'.2.2.1 p) (x'.2.2.2 p) ∉ x.2.1) (by
      intro t ht s hs _
      obtain ⟨T, U, R, k, a1, a2, a3, a4, a5, a6⟩ := step ((range t).image fun i => (s i).1)
        ((range t).image fun i => (s i).2.1) (card_image_le.trans (by simp; omega))
        (card_image_le.trans (by simp; omega)) (by
          intro U hU
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hU
          exact (hs i (mem_range.1 hi)).2.1)
      exact ⟨(T, U, R, k), ⟨a2, a3, fun p hp => ⟨(a4 p hp).1, (a4 p hp).2.1, (a4 p hp).2.2.1⟩,
        a5, a6⟩, fun i hi => ⟨fun e => a1 (mem_image.2 ⟨i, mem_range.2 hi, e⟩),
        fun p hp => (a4 p hp).2.2.2 _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)⟩⟩)
  have : ∀ e p, ∃ σ : ℕ → ℕ, e < N0 → p < N0 →
      (∀ i < N0, σ i ∈ (K ((s e).2.2.1 p)).erase ((s e).2.2.2 p)) ∧
        ∀ i j, i < j → j < N0 → σ i ≠ σ j := by
    intro e p
    by_cases h : e < N0 ∧ p < N0
    · obtain ⟨h1, h2, -⟩ := (s1 e h.1).2.2.1 p h.2
      have h3 := C.K2 _ h1
      obtain ⟨σ, hσ⟩ := exists_seq ((K ((s e).2.2.1 p)).erase ((s e).2.2.2 p)) N0
        (by rw [card_erase_of_mem h2]; omega) 0
      exact ⟨σ, fun _ _ => hσ⟩
    · exact ⟨id, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose σ hσ using this
  have cc := fun e (he : e < N0) p (hp : p < N0) => C.ct _ ((s1 e he).2.2.1 p hp).1
  have kk := fun e (he : e < N0) p (hp : p < N0) =>
    C.K1 _ ((s1 e he).2.2.1 p hp).1 _ ((s1 e he).2.2.1 p hp).2.1
  have ss := fun e (he : e < N0) p (hp : p < N0) i (hi : i < N0) =>
    mem_erase.1 ((hσ e p he hp).1 i hi)
  have sM := fun e (he : e < N0) p (hp : p < N0) i (hi : i < N0) =>
    C.K1 _ ((s1 e he).2.2.1 p hp).1 _ (ss e he p hp i hi).2
  refine hm (hN0 V G hF 𝓛 C.line (fun e => (s e).1) (fun e => (s e).2.1)
    (fun e p => (s e).2.2.1 p) (fun e p => y ((s e).2.2.1 p) ((s e).2.2.2 p))
    (fun e p => v ((s e).2.2.1 p) ((s e).2.2.2 p)) (fun e p i => y ((s e).2.2.1 p) (σ e p i))
    (fun e p i => v ((s e).2.2.1 p) (σ e p i))
    ⟨fun e he => (s1 e he).1, fun e f hef hf => (s2 e f hef hf).1,
    fun e he p hp => C.sub ((s1 e he).2.2.1 p hp).1,
    fun e he p q hpq hq => ((s1 e he).2.2.2.1 p q hpq hq).1,
    fun e he p hp => (cc e he p hp).yL _ (kk e he p hp),
    fun e he p hp => (cc e he p hp).only _ (kk e he p hp),
    fun e he p hp => ((s1 e he).2.2.1 p hp).2.2,
    fun e he p hp => (cc e he p hp).vL _ (kk e he p hp),
    fun e he p q hpq hq => ((s1 e he).2.2.2.1 p q hpq hq).2,
    fun e he p hp => (cc e he p hp).adj _ (kk e he p hp),
    fun e he => (s1 e he).2.2.2.2,
    fun e f hef hf => (s2 e f hef hf).2,
    fun e he p hp => (cc e he p hp).comp (σ e p) (sM e he p hp) (hσ e p he hp).2,
    fun e he p hp i hi => ⟨(cc e he p hp).nadj _ _ (kk e he p hp) (sM e he p hp i hi)
        (ss e he p hp i hi).1.symm, (cc e he p hp).vv _ _ (kk e he p hp) (sM e he p hp i hi),
      fun h => (cc e he p hp).nadj _ _ (sM e he p hp i hi) (kk e he p hp) (ss e he p hp i hi).1
        h.symm, (cc e he p hp).yne' (kk e he p hp) (sM e he p hp i hi) (ss e he p hp i hi).1.symm⟩,
    ?_⟩)
  intro e he p hp f hf q hq hne S hS'
  refine le_trans ?_ (C.hub _ ((s1 f hf).2.2.1 q hq).1 _ ((s1 e he).2.2.1 p hp).1 (Ne.symm hne) _
    ((s1 f hf).2.2.1 q hq).2.1)
  refine card_le_card_of_injOn (σ e p) (fun i hi => ?_) fun i hi j hj hij => ?_
  · obtain ⟨h1, h2⟩ := hS' i hi
    exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 (sM e he p hp i h1), h2⟩)
  · rcases lt_trichotomy i j with h | h | h
    · exact absurd hij ((hσ e p he hp).2 i j h (hS' j hj).1)
    · exact h
    · exact absurd hij.symm ((hσ e p he hp).2 j i h (hS' i hi).1)

end PTDMAXP
