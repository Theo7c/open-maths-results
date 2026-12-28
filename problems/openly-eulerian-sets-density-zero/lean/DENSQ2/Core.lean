import Mathlib

/-! # The keep/exclude construction, abstractly -/

namespace DENSQ2
open Set Filter Topology

variable {ι A : Type*} {G : ι → Type*} [∀ i, TopologicalSpace (G i)]

/-- What stage `j` removes: nothing, or one box condition at one prime. -/
def Removed (Prot : Set A) (R : ℕ → A → ∀ i, Set (G i) → Prop) (j : ℕ) (P : Set (∀ i, G i)) : Prop :=
  P = ∅ ∨ ∃ z ∉ Prot, ∃ i W, R j z i W ∧ P = {x | x i ∈ W}

structure State (φ : A → ∀ i, G i) where
  K : Finset A
  S : Finset ι
  U : ∀ i, Set (G i)
  clopen : ∀ i, IsClopen (U i)
  triv : ∀ i ∉ S, U i = univ
  mem : ∀ a ∈ K, φ a ∈ univ.pi U

lemma State.isOpen {φ : A → ∀ i, G i} (s : State φ) : IsOpen (univ.pi s.U) := by
  have : univ.pi s.U = (s.S : Set ι).pi s.U := by
    ext x
    simp only [Set.mem_pi, mem_univ, true_imp_iff]
    refine ⟨fun h i _ => h i, fun h i => ?_⟩
    by_cases hi : i ∈ s.S
    · exact h i hi
    · rw [s.triv i hi]; trivial
  rw [this]
  exact isOpen_set_pi s.S.finite_toSet fun i _ => (s.clopen i).isOpen

structure Step (φ : A → ∀ i, G i) (E : ℕ → Set A) (Prot : Set A)
    (R : ℕ → A → ∀ i, Set (G i) → Prop) (B : ℕ → Set (∀ i, G i)) (z : ℕ → A)
    (j : ℕ) (s t : State φ) : Prop where
  K_sub : s.K ⊆ t.K
  S_sub : s.S ⊆ t.S
  U_sub : ∀ i, t.U i ⊆ s.U i
  U_eq : ∀ i ∈ s.S, t.U i = s.U i
  keep : (B j ∩ univ.pi s.U).Nonempty → ∃ k ∈ t.K, φ k ∈ B j
  new : ∃ k, ∀ a ∈ t.K, a ∈ s.K ∨ (a = k ∧ k ∉ E j)
  excl : φ (z j) ∈ univ.pi t.U → z j ∈ t.K ∨ z j ∈ Prot
  rem : ∃ P, Removed Prot R j P ∧ univ.pi s.U ⊆ univ.pi t.U ∪ P

theorem step_exists (φ : A → ∀ i, G i) (E : ℕ → Set A) (Prot : Set A)
    (R : ℕ → A → ∀ i, Set (G i) → Prop) (B : ℕ → Set (∀ i, G i)) (hB : ∀ j, IsOpen (B j))
    (z : ℕ → A)
    (hkeep : ∀ j (V : Set (∀ i, G i)), IsOpen V → V.Nonempty → ∃ k, φ k ∈ V ∧ k ∉ E j)
    (hexcl : ∀ j a (K : Finset A) (S : Finset ι), a ∉ K → ∃ i ∉ S, ∃ W, IsClopen W ∧
      φ a i ∈ W ∧ (∀ k ∈ K, φ k i ∉ W) ∧ R j a i W)
    (j : ℕ) (s : State φ) : ∃ t, Step φ E Prot R B z j s t := by
  classical
  -- keep
  obtain ⟨K, hsK, hKm, hkeepK, hnew⟩ : ∃ K : Finset A, s.K ⊆ K ∧ (∀ a ∈ K, φ a ∈ univ.pi s.U) ∧
      ((B j ∩ univ.pi s.U).Nonempty → ∃ k ∈ K, φ k ∈ B j) ∧
      ∃ k, ∀ a ∈ K, a ∈ s.K ∨ (a = k ∧ k ∉ E j) := by
    by_cases h : (B j ∩ univ.pi s.U).Nonempty
    · obtain ⟨k, hk, hkE⟩ := hkeep j _ ((hB j).inter s.isOpen) h
      refine ⟨insert k s.K, Finset.subset_insert _ _, ?_, fun _ => ⟨k, by simp, hk.1⟩, k, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hk.2
        · exact s.mem a ha
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact Or.inr ⟨rfl, hkE⟩
        · exact Or.inl ha
    · exact ⟨s.K, subset_rfl, s.mem, fun h' => absurd h' h, z j, fun a ha => Or.inl ha⟩
  by_cases hz : z j ∈ K ∨ z j ∈ Prot
  · exact ⟨⟨K, s.S, s.U, s.clopen, s.triv, hKm⟩, hsK, subset_rfl, fun _ => subset_rfl,
      fun _ _ => rfl, hkeepK, hnew, fun _ => hz, ∅, Or.inl rfl, by simp⟩
  · push Not at hz
    obtain ⟨i, hi, W, hW, hzW, hKW, hR⟩ := hexcl j (z j) K s.S hz.1
    have key : ∀ x : ∀ i, G i, x ∈ univ.pi (Function.update s.U i Wᶜ) ↔
        x ∈ univ.pi s.U ∧ x i ∉ W := by
      intro x
      simp only [Set.mem_pi, mem_univ, true_imp_iff]
      constructor
      · intro h
        refine ⟨fun m => ?_, by simpa using h i⟩
        by_cases hm : m = i
        · subst hm; rw [s.triv m hi]; trivial
        · simpa [hm] using h m
      · rintro ⟨h, h'⟩ m
        by_cases hm : m = i
        · subst hm; simpa using h'
        · simpa [hm] using h m
    refine ⟨⟨K, insert i s.S, Function.update s.U i Wᶜ, ?_, ?_, ?_⟩, hsK,
      Finset.subset_insert _ _, ?_, ?_, hkeepK, hnew, ?_, {x | x i ∈ W},
      Or.inr ⟨z j, hz.2, i, W, hR, rfl⟩, ?_⟩
    · intro m
      by_cases hm : m = i
      · subst hm; simpa using hW.compl
      · simpa [hm] using s.clopen m
    · intro m hm
      simp only [Finset.mem_insert, not_or] at hm
      simpa [hm.1] using s.triv m hm.2
    · intro a ha
      exact (key _).2 ⟨hKm a ha, hKW a ha⟩
    · intro m
      by_cases hm : m = i
      · subst hm; rw [s.triv m hi]; exact subset_univ _
      · simp [hm]
    · intro m hm
      have : m ≠ i := fun h => hi (h ▸ hm)
      simp [this]
    · intro h
      exact absurd hzW ((key _).1 h).2
    · intro x hx
      by_cases h : x i ∈ W
      · exact Or.inr h
      · exact Or.inl ((key x).2 ⟨hx, h⟩)

theorem core [Countable ι] [∀ i, SecondCountableTopology (G i)] [Countable A] [Nonempty A]
    (φ : A → ∀ i, G i) (E : ℕ → Set A) (Prot : Set A)
    (R : ℕ → A → ∀ i, Set (G i) → Prop)
    (hkeep : ∀ j (V : Set (∀ i, G i)), IsOpen V → V.Nonempty → ∃ k, φ k ∈ V ∧ k ∉ E j)
    (hexcl : ∀ j a (K : Finset A) (S : Finset ι), a ∉ K → ∃ i ∉ S, ∃ W, IsClopen W ∧
      φ a i ∈ W ∧ (∀ k ∈ K, φ k i ∉ W) ∧ R j a i W) :
    ∃ U : ∀ i, Set (G i), (∀ i, IsClopen (U i)) ∧
      closure (φ '' (φ ⁻¹' univ.pi U)) = univ.pi U ∧
      (∃ k : ℕ → A, ∀ a, φ a ∈ univ.pi U → a ∈ Prot ∨ ∃ j, a = k j ∧ k j ∉ E j) ∧
      ∃ P : ℕ → Set (∀ i, G i), (∀ j, Removed Prot R j (P j)) ∧ (univ.pi U)ᶜ ⊆ ⋃ j, P j := by
  classical
  obtain ⟨z, hz⟩ := exists_surjective_nat A
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis (∀ i, G i)
  obtain ⟨B, hBr⟩ : ∃ B : ℕ → Set (∀ i, G i), insert ∅ b = range B :=
    (hbc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hBo : ∀ j, IsOpen (B j) := by
    intro j
    have : B j ∈ insert ∅ b := hBr ▸ mem_range_self j
    rcases this with h | h
    · rw [h]; exact isOpen_empty
    · exact hb.isOpen h
  choose nxt hn using step_exists φ E Prot R B hBo z hkeep hexcl
  let s0 : State φ := ⟨∅, ∅, fun _ => univ, fun _ => isClopen_univ, fun _ _ => rfl, by simp⟩
  let s : ℕ → State φ := fun j => Nat.rec s0 (fun j t => nxt j t) j
  have hs : ∀ j, Step φ E Prot R B z j (s j) (s (j+1)) := fun j => hn j (s j)
  have Kmono : Monotone fun j => (s j).K := monotone_nat_of_le_succ fun j => (hs j).K_sub
  have Smono : Monotone fun j => (s j).S := monotone_nat_of_le_succ fun j => (hs j).S_sub
  have Uanti : ∀ i, Antitone fun j => (s j).U i :=
    fun i => antitone_nat_of_succ_le fun j => (hs j).U_sub i
  have Ueq : ∀ i m, i ∈ (s m).S → ∀ j, m ≤ j → (s j).U i = (s m).U i := by
    intro i m hi j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [(hs j).U_eq i (Smono hj hi), ih]
  let U : ∀ i, Set (G i) := fun i => ⋂ j, (s j).U i
  have hUs : ∀ j, univ.pi U ⊆ univ.pi (s j).U :=
    fun j x hx i _ => mem_iInter.1 (hx i trivial) j
  have hKU : ∀ j, ∀ a ∈ (s j).K, φ a ∈ univ.pi U := by
    intro j a ha i _
    refine mem_iInter.2 fun m => ?_
    exact Uanti i (le_max_right j m) ((s (max j m)).mem a (Kmono (le_max_left j m) ha) i trivial)
  have hXK : ∀ a, φ a ∈ univ.pi U → a ∈ Prot ∨ ∃ j, a ∈ (s j).K := by
    intro a ha
    obtain ⟨j, rfl⟩ := hz a
    rcases (hs j).excl (hUs (j+1) ha) with h | h
    · exact Or.inr ⟨j+1, h⟩
    · exact Or.inl h
  have hUc : ∀ i, IsClopen (U i) := by
    intro i
    by_cases h : ∃ m, i ∈ (s m).S
    · obtain ⟨m, hm⟩ := h
      have : U i = (s m).U i := by
        refine subset_antisymm (iInter_subset _ m) (subset_iInter fun j => ?_)
        rcases le_total m j with h | h
        · rw [Ueq i m hm j h]
        · exact Uanti i h
      rw [this]; exact (s m).clopen i
    · push Not at h
      have : U i = univ := iInter_eq_univ.2 fun j => (s j).triv i (h j)
      rw [this]; exact isClopen_univ
  refine ⟨U, hUc, ?_, ?_, ?_⟩
  · refine subset_antisymm (closure_minimal (image_preimage_subset _ _)
      (isClosed_set_pi fun i _ => (hUc i).isClosed)) ?_
    intro x hx
    rw [hb.mem_closure_iff]
    intro o ho hxo
    obtain ⟨j, rfl⟩ : o ∈ range B := hBr ▸ mem_insert_of_mem _ ho
    obtain ⟨k, hk, hkB⟩ := (hs j).keep ⟨x, hxo, hUs j hx⟩
    exact ⟨φ k, hkB, k, hKU (j+1) k hk, rfl⟩
  · choose k hk using fun j => (hs j).new
    refine ⟨k, fun a ha => (hXK a ha).imp id ?_⟩
    rintro ⟨j, hj⟩
    induction j with
    | zero => exact absurd hj (by simp [s, s0])
    | succ j ih =>
      rcases hk j a hj with h | ⟨h, h'⟩
      · exact ih h
      · exact ⟨j, h, h'⟩
  · choose P hP hPs using fun j => (hs j).rem
    refine ⟨P, hP, fun x hx => ?_⟩
    by_contra hcon
    simp only [mem_iUnion, not_exists] at hcon
    apply hx
    have : ∀ j, x ∈ univ.pi (s j).U := by
      intro j
      induction j with
      | zero => intro i _; trivial
      | succ j ih => exact (hPs j ih).resolve_right (hcon j)
    exact fun i _ => mem_iInter.2 fun j => this j i trivial

end DENSQ2
