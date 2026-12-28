import GAM.Defs
import GAM.Weights

/-! # Linked sets are exactly the independent ones. -/

namespace GAM
open Submodule Module

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An arc, or staying where you are. -/
def Adj (A : V → V → Prop) (u z : V) : Prop := z = u ∨ A u z

open Classical in
/-- Vertices outside `X`. -/
noncomputable def cpl (X : Set V) : Finset V := Finset.univ.filter (· ∉ X)

omit [DecidableEq V] in
theorem mem_cpl {X : Set V} {u : V} : u ∈ cpl X ↔ u ∉ X := by simp [cpl]

variable {A : V → V → Prop} {X : Set V} {x : V → V → ℝ}

/-- Starting points of disjoint paths are independent. -/
theorem indep_of_paths (hx : Gen (Adj A) x) {k : ℕ} (P : Fin k → List V)
    (hP : ∀ i, (P i).Nodup ∧ (P i).IsChain A ∧ (∃ x ∈ X, (P i).getLast? = some x))
    (hd : Pairwise fun i j => (P i).Disjoint (P j)) (B : Finset V)
    (hB : ∀ b ∈ B, ∃ i, (P i)[0]? = some b) : LinearIndepOn ℝ (vec (rows x (cpl X))) (B : Set V) := by
  classical
  have huniq : ∀ {i j : Fin k} {n m : ℕ} {u : V}, (P i)[n]? = some u → (P j)[m]? = some u → i = j ∧ n = m := by
    intro i j n m u h1 h2
    have hij : i = j := by
      by_contra hne
      exact hd hne (List.mem_of_getElem? h1) (List.mem_of_getElem? h2)
    subst hij
    exact ⟨rfl, (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 (hP i).1).1 (h1.trans h2.symm)⟩
  have hex : ∀ u, u ∉ X → ∃ z, Adj A u z ∧
      ((∃ i n, (P i)[n]? = some u ∧ (P i)[n + 1]? = some z) ∨ (z = u ∧ ∀ i, u ∉ P i)) := by
    intro u hu
    by_cases h : ∃ i, u ∈ P i
    · obtain ⟨i, hi⟩ := h
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hi
      obtain ⟨hn1, hn2⟩ := List.getElem?_eq_some_iff.1 hn
      have hlt : n + 1 < (P i).length := by
        by_contra hge
        obtain ⟨x, hxX, hl⟩ := (hP i).2.2
        rw [List.getLast?_eq_getElem?, (by omega : (P i).length - 1 = n), hn] at hl
        exact hu (Option.some.inj hl ▸ hxX)
      refine ⟨(P i)[n + 1], Or.inr ?_, Or.inl ⟨i, n, hn, List.getElem?_eq_getElem hlt⟩⟩
      have := List.isChain_iff_getElem.1 (hP i).2.1 n hlt
      rwa [hn2] at this
    · push Not at h
      exact ⟨u, Or.inl rfl, Or.inr ⟨rfl, h⟩⟩
  choose! φ hφ hφ' using hex
  have hinj : Set.InjOn φ (cpl X) := by
    intro u hu v hv huv
    have hu := mem_cpl.1 (Finset.mem_coe.1 hu)
    have hv := mem_cpl.1 (Finset.mem_coe.1 hv)
    obtain ⟨i, n, h1, h2⟩ | ⟨h1, h2⟩ := hφ' u hu
    · obtain ⟨j, m, h3, h4⟩ | ⟨h3, h4⟩ := hφ' v hv
      · rw [huv] at h2
        obtain ⟨rfl, h5⟩ := huniq h2 h4
        obtain rfl : n = m := by omega
        exact Option.some.inj (h1.symm.trans h3)
      · rw [huv, h3] at h2
        exact (h4 i (List.mem_of_getElem? h2)).elim
    · obtain ⟨j, m, h3, h4⟩ | ⟨h3, h4⟩ := hφ' v hv
      · rw [← huv, h1] at h4
        exact (h2 j (List.mem_of_getElem? h4)).elim
      · rw [← h1, huv, h3]
  have hout : ∀ u, u ∉ X → φ u ∉ B := by
    intro u hu hb
    obtain ⟨i, hi⟩ := hB _ hb
    obtain ⟨j, n, h1, h2⟩ | ⟨h1, h2⟩ := hφ' u hu
    · have := (huniq hi h2).2
      omega
    · rw [h1] at hi
      exact h2 i (List.mem_of_getElem? hi)
  rw [indepOn_iff]
  intro c hc hcB
  obtain ⟨a, ha⟩ := (mem_rows x _ c).1 hc
  have := comb_zero (hx.det (cpl X) id φ (Set.injOn_id _) hinj (fun s hs => hφ s (mem_cpl.1 hs))) a
    (fun s hs => by rw [← hcB _ (hout s (mem_cpl.1 hs)), ha]; rfl)
  ext z
  rw [ha]
  exact Finset.sum_eq_zero fun u hu => by rw [this u hu, zero_mul]

/-- An independent set admits a matching of `V \ X` into its complement. -/
theorem matching_of_indep (hx : Gen (Adj A) x) (B : Finset V)
    (hB : LinearIndepOn ℝ (vec (rows x (cpl X))) (B : Set V)) :
    ∃ φ : V → V, Set.InjOn φ (cpl X) ∧ ∀ u, u ∉ X → Adj A u (φ u) ∧ φ u ∉ B := by
  classical
  obtain ⟨m, hm, hm'⟩ | ⟨T, hT, hc⟩ := hall (cpl X) (fun u z => Adj A u z ∧ z ∉ B)
  · exact ⟨m, hm, fun u hu => hm' u (mem_cpl.2 hu)⟩
  exfalso
  set N := Finset.univ.filter fun z => ∃ u ∈ T, Adj A u z ∧ z ∉ B with hN
  have hnot : ¬ LinearIndependent ℝ (fun u : T => fun z : N => x u z) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hg, i, hi⟩ := hnot
  let a : V → ℝ := fun u => if hu : u ∈ T then g ⟨u, hu⟩ else 0
  have hsum : ∀ z, ∑ u ∈ T, a u * x u z = ∑ u : T, g u * x u z := fun z => by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun u _ => by simp [a]
  have h0 : (fun z => ∑ u ∈ T, a u * x u z) = 0 := by
    refine (indepOn_iff _ B).1 hB _ ((mem_rows x _ _).2 ⟨a, fun z => ?_⟩) ?_
    · refine Finset.sum_subset hT fun u _ hu => ?_
      simp [a, hu]
    · intro z hz
      by_cases hzN : z ∈ N
      · rw [hsum]
        have := congrFun hg ⟨z, hzN⟩
        rw [Finset.sum_apply] at this
        exact this
      · refine Finset.sum_eq_zero fun u hu => ?_
        rw [hx.zero u z fun hadj => hzN (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hu, hadj, hz⟩), mul_zero]
  have := hx.comb (fun u => Or.inl rfl) T a (fun z => congrFun h0 z) i i.2
  exact hi (by simpa [a] using this)

/-- Following the matching gives disjoint paths. -/
theorem paths_of_matching (B : Finset V) (φ : V → V) (hinj : Set.InjOn φ (cpl X))
    (hφ : ∀ u, u ∉ X → Adj A u (φ u) ∧ φ u ∉ B) {W : Set V} (hW : (B : Set V) ⊆ W) :
    LinkedInto A X W B.card := by
  classical
  have hcancel : ∀ i j b b', (∀ n < i, φ^[n] b ∉ X) → (∀ n < j, φ^[n] b' ∉ X) → i ≤ j →
      φ^[i] b = φ^[j] b' → b = φ^[j - i] b' := by
    intro i
    induction i with
    | zero => intro j b b' _ _ _ h; simpa using h
    | succ i ih =>
      intro j b b' h1 h2 hij h
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have := hinj (mem_cpl.2 (h1 i (by omega))) (mem_cpl.2 (h2 j (by omega))) h
      have := ih j b b' (fun n hn => h1 n (by omega)) (fun n hn => h2 n (by omega)) (by omega) this
      rwa [(by omega : j + 1 - (i + 1) = j - i)]
  have hkey : ∀ i j b b', b ∈ B → (∀ n < i, φ^[n] b ∉ X) → (∀ n < j, φ^[n] b' ∉ X) → i ≤ j →
      φ^[i] b = φ^[j] b' → i = j ∧ b = b' := by
    intro i j b b' hb h1 h2 hij h
    have h3 := hcancel i j b b' h1 h2 hij h
    obtain h4 | ⟨m, h4⟩ : j - i = 0 ∨ ∃ m, j - i = m + 1 := by
      rcases Nat.eq_zero_or_pos (j - i) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨j - i - 1, by omega⟩
    · rw [h4] at h3
      exact ⟨by omega, h3⟩
    · rw [h4, Function.iterate_succ_apply'] at h3
      exact ((hφ _ (h2 m (by omega))).2 (h3 ▸ hb)).elim
  have hend : ∀ b ∈ B, ∃ n, φ^[n] b ∈ X := by
    intro b hb
    by_contra h
    push Not at h
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => φ^[n] b)
    rcases le_total i j with hle | hle
    · exact hij (hkey i j b b hb (fun n _ => h n) (fun n _ => h n) hle he).1
    · exact hij (hkey j i b b hb (fun n _ => h n) (fun n _ => h n) hle he.symm).1.symm
  let e := (B.equivFin).symm
  let len : Fin B.card → ℕ := fun i => Nat.find (hend (e i) (e i).2)
  have hlen : ∀ i, φ^[len i] (e i) ∈ X := fun i => Nat.find_spec (hend (e i) (e i).2)
  have hlt : ∀ i, ∀ n < len i, φ^[n] (e i) ∉ X := fun i n hn => Nat.find_min (hend (e i) (e i).2) hn
  have hboth : ∀ i j n m, n ≤ len i → m ≤ len j → φ^[n] (e i) = φ^[m] (e j) → n = m ∧ i = j := by
    intro i j n m hn hm h
    rcases le_total n m with hle | hle
    · have := hkey n m _ _ (e i).2 (fun k hk => hlt i k (by omega)) (fun k hk => hlt j k (by omega)) hle h
      exact ⟨this.1, e.injective (Subtype.ext this.2)⟩
    · have := hkey m n _ _ (e j).2 (fun k hk => hlt j k (by omega)) (fun k hk => hlt i k (by omega)) hle h.symm
      exact ⟨this.1.symm, (e.injective (Subtype.ext this.2)).symm⟩
  refine ⟨fun i => (List.range (len i + 1)).map fun n => φ^[n] (e i), fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro n hn m hm h
    rw [List.mem_range] at hn hm
    exact (hboth i i n m (by omega) (by omega) h).1
  · rw [List.isChain_iff_getElem]
    intro n hn
    rw [List.length_map, List.length_range] at hn
    simp only [List.getElem_map, List.getElem_range]
    have h1 := hφ _ (hlt i n (by omega))
    rw [← Function.iterate_succ_apply' φ] at h1
    refine h1.1.resolve_left fun h2 => ?_
    have := (hboth i i (n + 1) n (by omega) (by omega) h2).1
    omega
  · refine ⟨e i, hW (e i).2, ?_⟩
    simp [List.head?_eq_getElem?]
  · refine ⟨_, hlen i, ?_⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_map, List.length_map, List.length_range, Nat.add_sub_cancel,
      List.getElem?_range (Nat.lt_succ_self _)]
    rfl
  · intro i j hij u hu hv
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hu
    obtain ⟨m, hm, h⟩ := List.mem_map.1 hv
    rw [List.mem_range] at hn hm
    exact hij (hboth i j n m (by omega) (by omega) h.symm).2

theorem linked_iff (hx : Gen (Adj A) x) (W : Set V) (k : ℕ) : LinkedInto A X W k ↔
    ∃ B : Finset V, (B : Set V) ⊆ W ∧ B.card = k ∧ LinearIndepOn ℝ (vec (rows x (cpl X))) (B : Set V) := by
  classical
  constructor
  · rintro ⟨P, hP, hd⟩
    choose h1 h2 h3 h4 using hP
    choose a ha ha' using h3
    simp only [List.head?_eq_getElem?] at ha'
    have hinj : Function.Injective a := by
      intro i j hij
      by_contra hne
      exact hd hne (List.mem_of_getElem? (ha' i)) (hij ▸ List.mem_of_getElem? (ha' j))
    refine ⟨Finset.univ.image a, ?_, ?_, indep_of_paths hx P (fun i => ⟨h1 i, h2 i, h4 i⟩) hd _ ?_⟩
    · intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      exact ha i
    · rw [Finset.card_image_of_injective _ hinj]; simp
    · intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨i, ha' i⟩
  · rintro ⟨B, hBW, rfl, hB⟩
    obtain ⟨φ, h1, h2⟩ := matching_of_indep hx B hB
    exact paths_of_matching B φ h1 h2 hBW

end GAM
