import PTDMAXP.LemmaB
import PTDMAXP.ND

/-! # Section 5: peeling -/

namespace PTDMAXP
open SimpleGraph Finset PTDMAX
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {r : ℕ}

/-- The peeling: `X 0 = V`, `X (i+1) = X i \ F i` for a pick `(L i, S i, F i)`, `i < n`. -/
structure Peel (G : SimpleGraph V) (h c0 c n : ℕ) (X L F : ℕ → Finset V)
    (S : ℕ → Finset (Finset V)) : Prop where
  X1 : ∀ i < n, X (i + 1) = X i \ F i
  line : ∀ i < n, IsLine G (L i) ∧ c ≤ #(L i ∩ X i)
  S1 : ∀ i < n, #(S i) ≤ h ∧ L i ∉ S i ∧ ∀ T ∈ S i, IsLine G T
  F1 : ∀ i < n, F i ⊆ L i ∩ X i
  F2 : ∀ i < n, ∀ y ∈ F i, ∀ T ∈ S i, y ∉ T
  F3 : ∀ i < n, ∀ y ∈ F i, ∀ T, IsLine G T → c ≤ #(T ∩ X i) → ∀ u ∈ T ∩ X i, G.Adj y u →
    u ∈ L i ∨ ∃ T ∈ S i, u ∈ T
  F4 : ∀ i < n, #(L i ∩ X i) < #(F i) + c0

theorem exists_peel [Fintype V] {h c0 c : ℕ} (hc : c0 ≤ c)
    (H : ∀ (𝓛 : Finset (Finset V)) (X : Finset V), 𝓛.Nonempty → (∀ L ∈ 𝓛, IsLine G L) →
      ¬ NoPick G h c0 𝓛 X) :
    ∃ n X L F S, Peel G h c0 c n X L F S ∧ X 0 = univ ∧
      ∀ T, IsLine G T → #(T ∩ X n) < c := by
  have main : ∀ N (Y : Finset V), #Y = N → ∃ n X L F S, Peel G h c0 c n X L F S ∧ X 0 = Y ∧
      ∀ T, IsLine G T → #(T ∩ X n) < c := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro Y hY
    by_cases hb : ∀ T, IsLine G T → #(T ∩ Y) < c
    · exact ⟨0, fun _ => Y, fun _ => ∅, fun _ => ∅, fun _ => ∅, ⟨by simp, by simp, by simp, by simp,
        by simp, by simp, by simp⟩, rfl, hb⟩
    push Not at hb
    obtain ⟨T0, hT0, hT0c⟩ := hb
    have hno := H ((univ : Finset (Finset V)).filter fun T => IsLine G T ∧ c ≤ #(T ∩ Y)) Y
      ⟨T0, mem_filter.2 ⟨mem_univ _, hT0, hT0c⟩⟩ fun T hT => (mem_filter.1 hT).2.1
    unfold NoPick at hno
    push Not at hno
    obtain ⟨L0, hL0, S0, hS, hLS, hSl, F0, hF, hFS, hFN, hFc⟩ := hno
    have hL0' := (mem_filter.1 hL0).2
    have hlt : #(Y \ F0) < N := by
      have h1 := card_sdiff_of_subset (hF.trans inter_subset_right)
      have h2 := card_le_card (hF.trans inter_subset_right)
      omega
    obtain ⟨n, X, L, F, S, P, hX0, hend⟩ := ih _ hlt _ rfl
    refine ⟨n + 1, fun i => Nat.casesOn i Y X, fun i => Nat.casesOn i L0 L,
      fun i => Nat.casesOn i F0 F, fun i => Nat.casesOn i S0 S, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, hend⟩
    · rintro (_ | i) hi
      · exact hX0
      · exact P.X1 i (by omega)
    · rintro (_ | i) hi
      · exact hL0'
      · exact P.line i (by omega)
    · rintro (_ | i) hi
      · exact ⟨hS, hLS, hSl⟩
      · exact P.S1 i (by omega)
    · rintro (_ | i) hi
      · exact hF
      · exact P.F1 i (by omega)
    · rintro (_ | i) hi
      · exact hFS
      · exact P.F2 i (by omega)
    · rintro (_ | i) hi
      · exact fun y hy T hT hTc u hu => hFN y hy T (mem_filter.2 ⟨mem_univ _, hT, hTc⟩) u hu
      · exact P.F3 i (by omega)
    · rintro (_ | i) hi
      · exact hFc
      · exact P.F4 i (by omega)
  exact main _ univ rfl

variable {h c0 c n : ℕ} {X L F : ℕ → Finset V} {S : ℕ → Finset (Finset V)}

theorem Peel.anti (P : Peel G h c0 c n X L F S) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    X j ⊆ X i := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact subset_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · rw [P.X1 j (by omega)]
      exact sdiff_subset.trans (ih (by omega) (by omega))
    · obtain rfl : i = j + 1 := by omega
      exact subset_rfl

/-- (P0) -/
theorem Peel.P0 (P : Peel G h c0 c n X L F S) (hF : KF G r) (hc : (h + 1) * r + 1 < c) {i : ℕ}
    (hi : i < n) {y : V} (hy : y ∈ F i) {T : Finset V} (hT : IsLine G T) (hTc : c ≤ #(T ∩ X i))
    (hyT : y ∈ T) : T = L i := by
  by_contra hne
  have h1 : T ∩ X i ⊆ insert y ((insert (L i) (S i)).biUnion fun T' => T ∩ T') := by
    intro u hu
    by_cases huy : u = y
    · exact mem_insert.2 (.inl huy)
    · have := P.F3 i hi y hy T hT hTc u hu (hT.1 _ hyT _ (mem_inter.1 hu).1 (Ne.symm huy))
      refine mem_insert_of_mem (mem_biUnion.2 ?_)
      rcases this with h' | ⟨T', hT', h'⟩
      · exact ⟨L i, mem_insert_self _ _, mem_inter.2 ⟨(mem_inter.1 hu).1, h'⟩⟩
      · exact ⟨T', mem_insert_of_mem hT', mem_inter.2 ⟨(mem_inter.1 hu).1, h'⟩⟩
  have h2 := card_biUnion_le_card_mul (insert (L i) (S i)) (fun T' => T ∩ T') r fun T' hT' => by
    rcases mem_insert.1 hT' with rfl | hT'
    · exact PTDMAXP.F2 hF hT (P.line i hi).1 hne
    · exact PTDMAXP.F2 hF hT ((P.S1 i hi).2.2 T' hT') fun e => P.F2 i hi y hy T' hT' (e ▸ hyT)
  have h3 := (card_le_card h1).trans (card_insert_le _ _)
  have h4 := Nat.mul_le_mul_right r ((card_insert_le (L i) (S i)).trans
    (Nat.add_le_add_right (P.S1 i hi).1 1))
  omega

/-- After step `j` the line `L j` is not big any more. -/
theorem Peel.small (P : Peel G h c0 c n X L F S) (hc : c0 ≤ c) {i j : ℕ} (hj : j < i) (hi : i ≤ n) :
    #(L j ∩ X i) < c := by
  have h1 : L j ∩ X i ⊆ (L j ∩ X j) \ F j := by
    refine (inter_subset_inter_left (P.anti (i := j + 1) (by omega) hi)).trans fun u hu => ?_
    rw [P.X1 j (by omega)] at hu
    obtain ⟨a, b⟩ := mem_inter.1 hu
    exact mem_sdiff.2 ⟨mem_inter.2 ⟨a, (mem_sdiff.1 b).1⟩, (mem_sdiff.1 b).2⟩
  have h2 := card_le_card h1
  rw [card_sdiff_of_subset (P.F1 j (by omega))] at h2
  have h3 := P.F4 j (by omega)
  have h4 := card_le_card (P.F1 j (by omega))
  have h5 := (P.line j (by omega)).2
  omega

/-- A vertex outside `X i` was removed before. -/
theorem Peel.removed (P : Peel G h c0 c n X L F S) [Fintype V] (h0 : X 0 = univ) {u : V} :
    ∀ i ≤ n, u ∉ X i → ∃ j < i, u ∈ F j := by
  intro i
  induction i with
  | zero => intro _ hu; rw [h0] at hu; exact absurd (mem_univ _) hu
  | succ i ih =>
    intro hi hu
    rw [P.X1 i (by omega), mem_sdiff, not_and_or, not_not] at hu
    rcases hu with hu | hu
    · obtain ⟨j, hj, h'⟩ := ih (by omega) hu
      exact ⟨j, by omega, h'⟩
    · exact ⟨i, by omega, hu⟩

/-- (P1) -/
theorem Peel.P1 (P : Peel G h c0 c n X L F S) [Fintype V] (h0 : X 0 = univ) (hF : KF G r)
    (hc : (h + 1) * r + 1 < c) (hc0 : c0 ≤ c) {i : ℕ} (hi : i < n) : L i ⊆ X i := by
  intro u hu
  by_contra hno
  obtain ⟨j, hj, huj⟩ := P.removed h0 i (by omega) hno
  have h1 := (P.line i hi).2.trans
    (card_le_card (inter_subset_inter_left (s := L i) (P.anti (i := j) (by omega) (by omega))))
  have h2 := P.P0 hF hc (by omega) huj (P.line i hi).1 h1 hu
  have h3 := P.small hc0 hj hi.le
  rw [← h2] at h3
  have := (P.line i hi).2
  omega

theorem Peel.inj (P : Peel G h c0 c n X L F S) (hc0 : c0 ≤ c) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : L i = L j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · have h3 := P.small hc0 h' hj.le
    rw [hij] at h3
    have := (P.line j hj).2
    omega
  · exact h'
  · have h3 := P.small hc0 h' hi.le
    rw [← hij] at h3
    have := (P.line i hi).2
    omega

/-- The vertices of `X i` in no big line. -/
noncomputable def Qset (G : SimpleGraph V) (c : ℕ) (X : ℕ → Finset V) (i : ℕ) : Finset V :=
  (X i).filter fun u => ∀ T, IsLine G T → c ≤ #(T ∩ X i) → u ∉ T

theorem mem_Qset {i : ℕ} {u : V} : u ∈ Qset G c X i ↔
    u ∈ X i ∧ ∀ T, IsLine G T → c ≤ #(T ∩ X i) → u ∉ T := by
  unfold Qset
  rw [mem_filter]

/-- (P2) -/
theorem Peel.P2 (P : Peel G h c0 c n X L F S) {i : ℕ} (hi : i ≤ n) : Qset G c X i ⊆ X n := by
  have : ∀ j, i ≤ j → j ≤ n → Qset G c X i ⊆ X j := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => filter_subset _ _
    | succ j hij ih =>
      intro hj u hu
      rw [P.X1 j (by omega)]
      refine mem_sdiff.2 ⟨ih (by omega) hu, fun h' => ?_⟩
      exact (mem_filter.1 hu).2 (L j) (P.line j (by omega)).1 ((P.line j (by omega)).2.trans
        (card_le_card (inter_subset_inter_left (P.anti hij (by omega)))))
        (mem_inter.1 (P.F1 j (by omega) h')).1
  exact this n hi le_rfl

/-- (P3) -/
theorem Peel.P3 (P : Peel G h c0 c n X L F S) {i : ℕ} (hi : i < n) {y u : V} (hy : y ∈ F i)
    (hu : u ∈ X i) (hyu : G.Adj y u) : u ∈ L i ∨ (∃ T ∈ S i, u ∈ T) ∨ u ∈ Qset G c X i := by
  by_cases hQ : u ∈ Qset G c X i
  · exact .inr (.inr hQ)
  · have : ¬ ∀ T, IsLine G T → c ≤ #(T ∩ X i) → u ∉ T := fun h' => hQ (mem_Qset.2 ⟨hu, h'⟩)
    push Not at this
    obtain ⟨T, hT, hTc, huT⟩ := this
    rcases P.F3 i hi y hy T hT hTc u (mem_inter.2 ⟨huT, hu⟩) hyu with h' | h'
    · exact .inl h'
    · exact .inr (.inl h')

theorem Peel.pd (P : Peel G h c0 c n X L F S) [Fintype V] (h0 : X 0 = univ) (hF : KF G r)
    (hc : (h + 1) * r + 1 < c) (hc0 : c0 ≤ c) {c' : ℕ} (hc' : c' < c) {𝒯 : Finset ℕ}
    (h𝒯 : ∀ i ∈ 𝒯, i < n) : PD G c' h 𝒯 L F (Qset G c X) S where
  line i hi := ⟨(P.line i (h𝒯 i hi)).1, hc'.trans_le ((P.line i (h𝒯 i hi)).2.trans
    (card_le_card inter_subset_left))⟩
  inj i hi j hj := P.inj hc0 (h𝒯 i hi) (h𝒯 j hj)
  FL i hi := (P.F1 i (h𝒯 i hi)).trans inter_subset_left
  QL i hi z hz := (mem_Qset.1 hz).2 _ (P.line i (h𝒯 i hi)).1 (P.line i (h𝒯 i hi)).2
  Sh i hi := (P.S1 i (h𝒯 i hi)).1
  Sl i hi := (P.S1 i (h𝒯 i hi)).2.2
  FS i hi := P.F2 i (h𝒯 i hi)
  dis := by
    have key : ∀ i j, i < j → j < n → ∀ y ∈ F i, y ∉ F j := fun i j hij hj y hy hyj => by
      have h1 := P.anti (i := i + 1) (by omega) hj.le (mem_inter.1 (P.F1 j hj hyj)).2
      rw [P.X1 i (by omega)] at h1
      exact (mem_sdiff.1 h1).2 hy
    intro i hi j hj hij y hy hyj
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact key i j h' (h𝒯 j hj) y hy hyj
    · exact key j i h' (h𝒯 i hi) y hyj hy
  E i hi j hj hij y hy w hw hyw := by
    have hj' := h𝒯 j hj
    have hsub := P.anti hij.le hj'.le
    have hw' := mem_inter.1 (P.F1 j hj' hw)
    rcases P.F3 i (h𝒯 i hi) y hy (L j) (P.line j hj').1 ((P.line j hj').2.trans
      (card_le_card (inter_subset_inter_left hsub))) w (mem_inter.2 ⟨hw'.1, hsub hw'.2⟩) hyw with h' | ⟨T, hT, h'⟩
    · exact ⟨_, mem_insert_self _ _, h'⟩
    · exact ⟨T, mem_insert_of_mem hT, h'⟩

end PTDMAXP
