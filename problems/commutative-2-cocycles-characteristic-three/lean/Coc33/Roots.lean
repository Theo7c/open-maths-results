/-
Root-system facts used in the proof (F1, F2 and the propagation lemma). AI-written. Apache 2.0.
-/
import Coc33.Defs

open Module Set RootPairing

set_option linter.unusedSectionVars false

namespace Coc33

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- The Cartan integer `⟨α, β^∨⟩`. -/
local notation "p" => P.pairingIn ℤ

lemma cast_p (i j : ι) : ((p i j : ℤ) : R) = P.pairing i j := by
  simpa using P.algebraMap_pairingIn ℤ i j

variable {P}

lemma p_same (i : ι) : p i i = 2 := by simp

lemma p_add {i j k : ι} (h : P.root k = P.root i + P.root j) (l : ι) :
    p k l = p i l + p j l := by
  apply Int.cast_injective (α := R)
  push_cast
  simp only [cast_p, ← P.root_coroot_eq_pairing, h, map_add, LinearMap.add_apply]

lemma p_neg {i j : ι} (h : P.root j = -P.root i) (l : ι) : p j l = -p i l := by
  apply Int.cast_injective (α := R)
  push_cast
  simp only [cast_p, ← P.root_coroot_eq_pairing, h, map_neg, LinearMap.neg_apply]

lemma p_sub {i j k : ι} (h : P.root k = P.root i - P.root j) (l : ι) :
    p k l = p i l - p j l := by
  apply Int.cast_injective (α := R)
  push_cast
  simp only [cast_p, ← P.root_coroot_eq_pairing, h, map_sub, LinearMap.sub_apply]

lemma exists_neg (i : ι) : ∃ j, P.root j = -P.root i :=
  ⟨P.reflectionPerm i i, by simp⟩

lemma tf_M (P : RootPairing ι R M N) : IsAddTorsionFree M := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsTorsionFree R M := Module.IsReflexive.to_isTorsionFree R M
  exact .of_isTorsionFree R M

lemma p_zero_symm {i j : ι} (h : p i j = 0) : p j i = 0 := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  exact P.pairingIn_eq_zero_iff.mp h

/-- `2 α = 0` never happens for a root. -/
lemma root_add_self_ne (i : ι) : P.root i + P.root i ≠ 0 := by
  have := tf_M P
  intro h
  rw [← two_nsmul] at h
  exact P.ne_zero i ((nsmul_eq_zero_iff_right two_ne_zero).mp h)

variable [P.IsReduced]

lemma p_mem {i j : ι} (h : P.root i ≠ P.root j) (h' : P.root i ≠ -P.root j) :
    (p i j, p j i) ∈ ({(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2), (-2, -1), (1, 3), (3, 1),
      (-1, -3), (-3, -1)} : Set (ℤ × ℤ)) :=
  P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' i j h h'

lemma indep {i j : ι} (h : P.root i ≠ P.root j) (h' : P.root i ≠ -P.root j) :
    LinearIndependent R ![P.root i, P.root j] :=
  IsReduced.linearIndependent P (fun e => h (by rw [e])) h'

/-- `2 α` is not a root. -/
lemma root_add_self_notMem (i : ι) : P.root i + P.root i ∉ range P.root := by
  have := tf_M P
  rw [← two_nsmul]
  exact P.nsmul_notMem_range_root

/-- **(F2)**, first part. -/
lemma F2 {β γ : ι} (hne : P.root β ≠ P.root γ) (hne' : P.root β ≠ -P.root γ)
    (heq : ∀ l, (3 : ℤ) ∣ p β l - p γ l) :
    p β γ = -1 ∧ p γ β = -1 ∧ P.root β + P.root γ ∈ range P.root ∧
      P.root β - P.root γ ∉ range P.root := by
  have h1 := heq β
  have h2 := heq γ
  rw [p_same] at h1 h2
  have hm := p_mem hne hne'
  have h3 : p β γ = -1 ∧ p γ β = -1 := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm
    omega
  refine ⟨h3.1, h3.2, P.root_add_root_mem_of_pairingIn_neg (by omega) hne', ?_⟩
  rintro ⟨k, hk⟩
  have h4 := heq k
  rw [← p_sub hk, p_same] at h4
  omega

/-- **(F2)**, second part: `β + 2γ` is not a root, and the constant `N_{-γ,β+γ}` is `±1`. -/
lemma F2' {β γ α δ : ι} (hne : P.root β ≠ P.root γ) (hne' : P.root β ≠ -P.root γ)
    (heq : ∀ l, (3 : ℤ) ∣ p β l - p γ l) (hα : P.root α = P.root β + P.root γ)
    (hδ : P.root δ = -P.root γ) :
    P.root α + P.root γ ∉ range P.root ∧ P.chainBotCoeff δ α = 0 := by
  obtain ⟨h1, -, -, h4⟩ := F2 hne hne' heq
  have hind : LinearIndependent R ![P.root γ, P.root β] :=
    indep (fun h => hne h.symm) (fun h => hne' (by rw [h, neg_neg]))
  have hb : P.chainBotCoeff γ β = 0 := by
    rw [chainBotCoeff_eq_zero_iff]; exact Or.inr h4
  have ht : P.chainTopCoeff γ β = 1 := by
    have := chainBotCoeff_sub_chainTopCoeff hind
    omega
  have ht' := chainTopCoeff_of_add hind hα
  have ht0 : P.chainTopCoeff γ α = 0 := by omega
  constructor
  · rw [chainTopCoeff_eq_zero_iff] at ht0
    refine ht0.resolve_left (not_not.mpr ?_)
    rw [hα, LinearIndependent.pair_iff]
    rw [LinearIndependent.pair_iff] at hind
    intro s t hst
    obtain ⟨h1, h2⟩ := hind (s + t) t (by rw [← hst]; module)
    exact ⟨by simpa [h2] using h1, h2⟩
  · have : δ = P.reflectionPerm γ γ := P.root.injective (by simp [hδ])
    rw [this, chainBotCoeff_reflectionPerm_left, ht0]

variable [P.IsIrreducible]

/-- Irreducibility: a nonempty set of roots closed under non-orthogonality is everything. -/
lemma irr_closed {S : Set ι} (hne : S.Nonempty)
    (hcl : ∀ i ∈ S, ∀ j, p j i ≠ 0 → j ∈ S) : S = univ := by
  have hS : Submodule.span R (P.root '' S) = ⊤ := by
    refine P.span_root_image_eq_top_of_forall_orthogonal S hne fun j hj i hi => ?_
    have h0 : p j i = 0 := by
      by_contra h
      exact hj (Submodule.subset_span ⟨j, hcl i hi j h, rfl⟩)
    constructor
    · rw [← cast_p, h0, Int.cast_zero]
    · rw [← cast_p, p_zero_symm h0, Int.cast_zero]
  refine eq_univ_of_forall fun j => ?_
  by_contra hj
  have hle : Submodule.span R (P.root '' S) ≤ LinearMap.ker (P.coroot' j) := by
    rw [Submodule.span_le]
    rintro - ⟨i, hi, rfl⟩
    have h0 : p j i = 0 := by
      by_contra h
      exact hj (hcl i hi j h)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, root_coroot'_eq_pairing]
    rw [← cast_p, p_zero_symm h0, Int.cast_zero]
  rw [hS] at hle
  have h2 : P.coroot' j (P.root j) = 0 := hle Submodule.mem_top
  simp at h2

/-- In rank at least 2 every root has a non-proportional non-orthogonal root. -/
lemma exists_nonorth (hr : ∃ i j, P.root i ≠ P.root j ∧ P.root i ≠ -P.root j) (α : ι) :
    ∃ δ, P.root α ≠ P.root δ ∧ P.root α ≠ -P.root δ ∧ 0 < p α δ := by
  by_contra! hcon
  have hcon' : ∀ δ, P.root α ≠ P.root δ → P.root α ≠ -P.root δ → p α δ = 0 := by
    intro δ h1 h2
    obtain ⟨δ', hδ'⟩ := exists_neg (P := P) δ
    have a := hcon δ h1 h2
    have b := hcon δ' (by rwa [hδ']) (by rwa [hδ', neg_neg])
    have c : p α δ' = - p α δ := by
      have : δ' = P.reflectionPerm δ δ := P.root.injective (by simp [hδ'])
      simp [this]
    omega
  have hS : {i | P.root i = P.root α ∨ P.root i = -P.root α} = univ := by
    apply irr_closed (P := P) ⟨α, Or.inl rfl⟩
    intro i hi j hj
    by_contra hn
    simp only [mem_ofPred_eq, not_or] at hn
    have h0 := p_zero_symm (hcon' j (fun h => hn.1 h.symm) (fun h => hn.2 (by rw [h, neg_neg])))
    rcases hi with hi | hi
    · rw [P.root.injective hi] at hj; exact hj h0
    · have : i = P.reflectionPerm α α := P.root.injective (by simp [hi])
      rw [this] at hj
      simp [h0] at hj
  obtain ⟨i, j, h1, h2⟩ := hr
  have hi : i ∈ (univ : Set ι) := mem_univ _
  have hj : j ∈ (univ : Set ι) := mem_univ _
  rw [← hS] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact h1 (by rw [hi, hj])
  · exact h2 (by rw [hi, hj, neg_neg])
  · exact h2 (by rw [hi, hj])
  · exact h1 (by rw [hi, hj])

/-- **(F1)**: every root is a sum of two roots with structure constant prime to 3. -/
lemma F1 (hr : ∃ i j, P.root i ≠ P.root j ∧ P.root i ≠ -P.root j) (α : ι) :
    ∃ β γ, P.root α = P.root β + P.root γ ∧ P.chainBotCoeff β γ ≤ 1 := by
  -- it is enough to have `δ` with `⟨α, δ^∨⟩` equal to 1 or 2
  have key : ∀ δ, P.root α ≠ P.root δ → P.root α ≠ -P.root δ → 0 < p α δ → p α δ ≤ 2 →
      ∃ β γ, P.root α = P.root β + P.root γ ∧ P.chainBotCoeff β γ ≤ 1 := by
    intro δ h1 h2 h3 h4
    obtain ⟨γ, hγ⟩ := P.root_sub_root_mem_of_pairingIn_pos h3 (fun h => h1 (by rw [h]))
    have hind : LinearIndependent R ![P.root δ, P.root α] :=
      indep (fun h => h1 h.symm) (fun h => h2 (by rw [h, neg_neg]))
    have ha : P.root α = P.root γ + P.root δ := by rw [hγ]; abel
    have hind' : LinearIndependent R ![P.root δ, P.root γ] := by
      rw [LinearIndependent.pair_iff] at hind ⊢
      intro s t hst
      obtain ⟨h1, h2⟩ := hind (s - t) t (by rw [← hst, hγ]; module)
      exact ⟨by simpa [h2] using h1, h2⟩
    refine ⟨δ, γ, by rw [ha, add_comm], ?_⟩
    have a := chainBotCoeff_of_add hind' ha
    have b := chainBotCoeff_sub_chainTopCoeff hind
    have c := P.chainBotCoeff_add_chainTopCoeff_le_three (i := δ) (j := α)
    omega
  obtain ⟨δ, h1, h2, h3⟩ := exists_nonorth hr α
  by_cases h4 : p α δ ≤ 2
  · exact key δ h1 h2 h3 h4
  have hm := p_mem h1 h2
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm
  have h5 : p α δ = 3 ∧ p δ α = 1 := by omega
  -- `δ' = 3δ - α`
  obtain ⟨δ', hδ'⟩ := exists_neg (P := P) (P.reflectionPerm δ α)
  have hr' : P.root (P.reflectionPerm δ α) = P.root α - (3 : ℤ) • P.root δ := by
    rw [root_reflectionPerm, reflection_apply_root' ℤ, h5.1]
  have h6 : p δ' α = 1 := by
    rw [p_neg hδ']
    apply Int.cast_injective (α := R)
    push_cast
    rw [cast_p, ← P.root_coroot_eq_pairing, hr', map_sub, map_zsmul, LinearMap.sub_apply,
      LinearMap.smul_apply, root_coroot_eq_pairing, root_coroot_eq_pairing, ← cast_p, ← cast_p,
      p_same, h5.2]
    norm_num
  have hne1 : P.root δ' ≠ P.root α := by
    intro h
    rw [P.root.injective h, p_same] at h6
    omega
  have hne2 : P.root δ' ≠ -P.root α := by
    intro h
    rw [p_neg h, p_same] at h6
    omega
  have h7 : p α δ' = 1 := by
    have e1 : δ' = P.reflectionPerm (P.reflectionPerm δ α) (P.reflectionPerm δ α) :=
      P.root.injective (by
        rw [hδ', root_reflectionPerm P (P.reflectionPerm δ α), RootPairing.reflection_apply_self])
    have e2 : p α δ' = - p α (P.reflectionPerm δ α) := by rw [e1]; simp
    have e3 : p α (P.reflectionPerm δ α) = p (P.reflectionPerm δ α) α := 
      P.pairingIn_reflectionPerm ℤ δ α α
    have e4 := p_neg hδ' α
    omega
  exact key δ' (fun h => hne1 h.symm) (fun h => hne2 (by rw [h, neg_neg])) (by omega) (by omega)

lemma p_neg_right {i j : ι} (h : P.root j = -P.root i) (l : ι) : p l j = -p l i := by
  have : j = P.reflectionPerm i i := P.root.injective (by simp [h])
  simp [this]

/-- Propagation: from a root `α`, moving from `i` to `j` whenever `3 ∤ ⟨j, i^∨⟩`, one reaches every
root, unless `α` is a short root of `G₂`, in which case there is `β` with `3 ∣ ⟨β, α^∨⟩` and
`3 ∤ ⟨α, β^∨⟩`. -/
lemma reach (α : ι) :
    (∀ S : Set ι, α ∈ S → (∀ i ∈ S, ∀ j, ¬ (3 : ℤ) ∣ p j i → j ∈ S) → S = univ) ∨
      ∃ β, (3 : ℤ) ∣ p β α ∧ ¬ (3 : ℤ) ∣ p α β := by
  by_cases hG : P.IsG2
  · let _ : P.EmbeddedG2 := IsG2.toEmbeddedG2 P
    have neg_mem : ∀ S : Set ι, (∀ i ∈ S, ∀ j, ¬ (3 : ℤ) ∣ p j i → j ∈ S) →
        ∀ i j, P.root j = -P.root i → i ∈ S → j ∈ S := by
      intro S hcl i j hj hi
      exact hcl i hi j (by rw [p_neg hj, p_same]; norm_num)
    have long_all : ∀ S : Set ι, (∀ i ∈ S, ∀ j, ¬ (3 : ℤ) ∣ p j i → j ∈ S) →
        EmbeddedG2.long P ∈ S → S = univ := by
      intro S hcl hl
      have hs : EmbeddedG2.short P ∈ S := hcl _ hl _ (by simp)
      have hsl : EmbeddedG2.shortAddLong P ∈ S := hcl _ hl _ (by simp)
      have h3 : EmbeddedG2.threeShortAddLong P ∈ S := hcl _ hl _ (by simp)
      have h32 : EmbeddedG2.threeShortAddTwoLong P ∈ S := hcl _ hl _ (by simp)
      have h2 : EmbeddedG2.twoShortAddLong P ∈ S := hcl _ h3 _ (by simp)
      refine eq_univ_of_forall fun j => ?_
      have hj := EmbeddedG2.mem_allRoots P j
      simp only [EmbeddedG2.allRoots, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with h | h | h | h | h | h | h | h | h | h | h | h
      · rwa [P.root.injective h]
      · exact neg_mem S hcl _ _ h hl
      · rwa [P.root.injective h]
      · exact neg_mem S hcl _ _ h hs
      · rwa [P.root.injective h]
      · exact neg_mem S hcl _ _ h hsl
      · rwa [P.root.injective h]
      · exact neg_mem S hcl _ _ h h2
      · rwa [P.root.injective h]
      · exact neg_mem S hcl _ _ h h3
      · rwa [P.root.injective h]
      · exact neg_mem S hcl _ _ h h32
    have neg_mem' : ∀ S : Set ι, (∀ i ∈ S, ∀ j, ¬ (3 : ℤ) ∣ p j i → j ∈ S) →
        ∀ i j, P.root i = -P.root j → i ∈ S → j ∈ S := fun S hcl i j h hi =>
      neg_mem S hcl i j (by rw [h, neg_neg]) hi
    have hj := EmbeddedG2.mem_allRoots P α
    simp only [EmbeddedG2.allRoots, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h | h | h | h | h | h | h | h | h | h | h
    · left; intro S hS hcl; rw [P.root.injective h] at hS; exact long_all S hcl hS
    · left; intro S hS hcl; exact long_all S hcl (neg_mem' S hcl _ _ h hS)
    · right; rw [P.root.injective h]; exact ⟨EmbeddedG2.long P, by simp, by simp⟩
    · right; refine ⟨EmbeddedG2.long P, ?_, ?_⟩
      · rw [p_neg_right h]; simp
      · rw [p_neg h]; simp
    · right; rw [P.root.injective h]; exact ⟨EmbeddedG2.long P, by simp, by simp⟩
    · right; refine ⟨EmbeddedG2.long P, ?_, ?_⟩
      · rw [p_neg_right h]; simp
      · rw [p_neg h]; simp
    · right; rw [P.root.injective h]; exact ⟨EmbeddedG2.threeShortAddLong P, by simp, by simp⟩
    · right; refine ⟨EmbeddedG2.threeShortAddLong P, ?_, ?_⟩
      · rw [p_neg_right h]; simp
      · rw [p_neg h]; simp
    · left; intro S hS hcl; rw [P.root.injective h] at hS
      exact long_all S hcl (hcl _ hS _ (by simp))
    · left; intro S hS hcl
      exact long_all S hcl (hcl _ (neg_mem' S hcl _ _ h hS) _ (by simp))
    · left; intro S hS hcl; rw [P.root.injective h] at hS
      exact long_all S hcl (hcl _ hS _ (by simp))
    · left; intro S hS hcl
      exact long_all S hcl (hcl _ (neg_mem' S hcl _ _ h hS) _ (by simp))
  · left
    intro S hS hcl
    rw [not_isG2_iff_isNotG2] at hG
    refine irr_closed (P := P) ⟨α, hS⟩ fun i hi j hj => hcl i hi j ?_
    have := IsNotG2.pairingIn_mem_zero_one_two (P := P) j i
    simp only [mem_insert_iff, mem_singleton_iff] at this
    omega

end Coc33
