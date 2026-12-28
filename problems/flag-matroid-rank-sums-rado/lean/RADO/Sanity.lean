import RADO.Main

/-! Small checks that the definitions behave. Not used in the main proof. -/

namespace RADO

open Set
open scoped Matroid

universe u

/-- Every finite matroid is a quotient of itself, so repeats are allowed. -/
theorem isQuotient_refl {α : Type u} (M : Matroid α) (h : M.E.Finite) : IsQuotient M M :=
  ⟨PEmpty, M.map Sum.inl Sum.inl_injective.injOn, ∅, h.image _, empty_subset _, by simp, by simp⟩

/-- A proper quotient: on one element, the loop is a quotient of the coloop. -/
theorem loop_quotient_coloop :
    IsQuotient (Matroid.loopyOn (univ : Set Unit)) (Matroid.freeOn (univ : Set Unit)) := by
  let Q : Matroid (Unit ⊕ Unit) := (Matroid.freeOn (univ : Set Unit)).comap (fun _ => ())
  have hQ : ∀ I : Set (Unit ⊕ Unit), Q.Indep I ↔ I.Subsingleton := by
    intro I
    simp only [Q, Matroid.comap_indep_iff, Matroid.freeOn_indep_iff, subset_univ, true_and]
    exact ⟨fun h x hx y hy => h hx hy rfl, fun h x hx y hy _ => h hx hy⟩
  have hE : Q.E = univ := by simp [Q]
  have hr : Q.Indep {Sum.inr ()} := (hQ _).2 subsingleton_singleton
  refine ⟨Unit, Q, {Sum.inr ()}, Set.toFinite _, by rw [hE]; exact subset_univ _, ?_, ?_⟩
  · apply Matroid.ext_indep
    · ext x; rcases x with x | x <;> simp [hE]
    · intro I _
      rw [Matroid.map_indep_iff, hr.contract_indep_iff, hQ]
      simp only [Matroid.loopyOn_indep_iff]
      constructor
      · rintro ⟨_, rfl, rfl⟩; simp
      · rintro ⟨h1, h2⟩
        refine ⟨∅, rfl, ?_⟩
        rw [image_empty, eq_empty_iff_forall_notMem]
        intro x hx
        have := h2 (Or.inl hx) (Or.inr rfl)
        exact disjoint_left.1 h1 hx this
  · apply Matroid.ext_indep
    · ext x; rcases x with x | x <;> simp [hE]
    · intro I hI
      rw [Matroid.map_indep_iff, Matroid.delete_indep_iff, hQ]
      simp only [Matroid.freeOn_indep_iff, subset_univ, true_and]
      constructor
      · rintro ⟨I₀, rfl⟩
        refine ⟨(subsingleton_of_subsingleton (s := I₀)).image _, ?_⟩
        simp
      · rintro ⟨-, h2⟩
        refine ⟨Sum.inl ⁻¹' I, ?_⟩
        ext x
        rcases x with x | x
        · exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, _⟩ => hy⟩
        · simp only [mem_image, reduceCtorEq, and_false, exists_false, iff_false]
          exact disjoint_right.1 h2 rfl

/-- `(loop, coloop)` is a flag matroid of length 2 with a matroid of rank 0. -/
theorem flag_example : IsFlagMatroid
    ![Matroid.loopyOn (univ : Set Unit), Matroid.freeOn (univ : Set Unit)] where
  ground i := by fin_cases i <;> simp
  quotient i j h := by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    exact loop_quotient_coloop

/-- A multiple of one rank function is a Rado valuation (the identity graph), so the second
condition of the conjecture can hold. -/
theorem rank_isRado {E : Type} [Finite E] (M : Matroid E) (hM : M.E = univ) (a : Fin 1 → ℝ)
    (ha : ∀ i, 0 < a i) : IsRadoValuation (weightedRank ![M] a) := by
  classical
  refine ⟨E, inferInstance, {e | e.1 = e.2}, fun _ => a 0, M, hM, fun X => ?_⟩
  have hv : weightedRank ![M] a X = a 0 * rk M X := by simp [weightedRank]
  rw [hv]
  constructor
  · obtain ⟨I, hI⟩ := M.exists_isBasis' X
    have hIf : I.Finite := Set.toFinite I
    refine ⟨hIf.toFinset.image (fun x => (x, x)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro e he; obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he; rfl
    · intro e he f hf hne
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hf
      have : x ≠ y := fun h => hne (by rw [h])
      exact ⟨this, this⟩
    · intro e he; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      exact hI.subset (hIf.mem_toFinset.1 hx)
    · convert hI.indep using 1
      ext p; simp
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm,
        Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
      congr 2
      have h1 := hI.eRk_eq_encard
      rw [hIf.encard_eq_coe_toFinset_card, ← rk_cast (Set.toFinite _)] at h1
      exact_mod_cast h1.symm
  · rintro w ⟨J, hJ, rfl⟩
    obtain ⟨X, rfl⟩ : ∃ X' : Finset E, (X' : Set E) = X := ⟨X.toFinite.toFinset, by simp⟩
    have h1 := (feasible_iff _ (Set.toFinite _) M X J).1 hJ
    have h2 : rgt J ⊆ X := by
      intro p hp
      obtain ⟨x, hx⟩ := mem_rgt.1 hp
      have h3 : x = p := hJ.edges _ hx
      exact h1.2.2 (mem_lft.2 ⟨p, h3 ▸ hx⟩)
    have h4 := (rankFn_rk M).mono h2
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (ha 0).le
    have h5 := h1.2.1.2
    simp only at h4 h5
    exact_mod_cast h5 ▸ h4

/-- The source's valuation `u = r_{U_1} + r_P` (Proposition 3.17), written out on
`{a, a', b, b'} = Bool × Bool`. -/
noncomputable def srcU (X : Set (Bool × Bool)) : ℝ := by
  classical
  exact (if X.Nonempty then 1 else 0) + (if ∃ x ∈ X, x.1 = true then 1 else 0) +
    (if ∃ x ∈ X, x.1 = false then 1 else 0)

/-- Source Proposition 3.17: `u` is not a Rado valuation, so the property is not automatic. -/
theorem srcU_not_rado : ¬ IsRadoValuation srcU := by
  classical
  rintro ⟨V, hV, G, c, N, -, h⟩
  have hρ := rankFn_rk N
  set ρ : Finset V → ℕ := fun S => rk N (S : Set V) with hρd
  have hG : G.Finite := Set.toFinite G
  have up : ∀ (X : Finset (Bool × Bool)) (J : Finset ((Bool × Bool) × V)), (∀ e ∈ J, e ∈ G) →
      Feas ρ J → lft J ⊆ X → ∑ e ∈ J, c e ≤ srcU (X : Set (Bool × Bool)) := by
    intro X J h1 h2 h3
    exact (h X).2 ⟨J, (feasible_iff G hG N X J).2
      ⟨fun e he => hG.mem_toFinset.2 (h1 e he), h2, h3⟩, rfl⟩
  have single : ∀ x : Bool × Bool, ∃ p, (x, p) ∈ G ∧ ρ {p} = 1 ∧ c (x, p) = 2 := by
    intro x
    obtain ⟨J, hJ, hw⟩ := (h (({x} : Finset (Bool × Bool)) : Set (Bool × Bool))).1
    obtain ⟨h1, h2, h3⟩ := (feasible_iff G hG N {x} J).1 hJ
    have hu : srcU (({x} : Finset (Bool × Bool)) : Set (Bool × Bool)) = 2 := by
      rcases x with ⟨_ | _, y⟩ <;> simp [srcU] <;> norm_num
    rw [hu] at hw
    have h4 : J.card ≤ 1 := by
      rw [← h2.1]; simpa using Finset.card_le_card h3
    obtain ⟨e, he⟩ : J.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hw
    have h5 : J = {e} := Finset.eq_singleton_iff_unique_mem.2
      ⟨he, fun f hf => Finset.card_le_one.1 h4 f hf e he⟩
    have h6 : e.1 = x := by simpa using h3 (mem_lft.2 ⟨e.2, he⟩)
    have h7 := h2.2
    rw [h5] at hw h7
    refine ⟨e.2, ?_, ?_, ?_⟩
    · rw [← h6]; exact hG.mem_toFinset.1 (h1 he)
    · simpa [rgt, hρd] using h7
    · rw [← h6]; simpa using hw
  -- two edges with different left ends
  have pair : ∀ (x y : Bool × Bool) (p q : V), x ≠ y → (x, p) ∈ G → (y, q) ∈ G →
      ρ {p, q} = 2 → c (x, p) + c (y, q) ≤ srcU (({x, y} : Finset (Bool × Bool)) : Set _) := by
    intro x y p q hxy hp hq hr
    have hne : ((x, p) : (Bool × Bool) × V) ≠ (y, q) := fun h => hxy (Prod.mk.inj h).1
    have := up {x, y} {(x, p), (y, q)} (by
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hp
      · rw [Finset.mem_singleton] at he; rw [he]; exact hq)
      ⟨by simp [lft, Finset.image_insert, Finset.card_pair hxy, Finset.card_pair hne],
        by simpa [rgt, Finset.image_insert, Finset.card_pair hne] using hr⟩
      (by simp [lft, Finset.image_insert])
    rwa [Finset.sum_pair hne] at this
  have uAA : ∀ s : Bool, srcU (({(s, true), (s, false)} : Finset (Bool × Bool)) : Set _) = 2 := by
    intro s; cases s <;> simp [srcU] <;> norm_num
  have uAB : ∀ s t : Bool,
      srcU (({(true, s), (false, t)} : Finset (Bool × Bool)) : Set _) = 3 := by
    intro s t; simp [srcU]; norm_num
  obtain ⟨J, hJ, hw⟩ :=
    (h (({(true, true), (false, true)} : Finset (Bool × Bool)) : Set (Bool × Bool))).1
  rw [uAB] at hw
  obtain ⟨h1, h2, h3⟩ := (feasible_iff G hG N _ J).1 hJ
  have hle : ∀ e ∈ J, c e ≤ 2 := by
    intro e he
    have := up {e.1} {e} (by simpa using hG.mem_toFinset.1 (h1 he))
      (h2.subset hρ (Finset.singleton_subset_iff.2 he)) (by simp [lft])
    have hu : srcU (({e.1} : Finset (Bool × Bool)) : Set (Bool × Bool)) = 2 := by
      obtain ⟨⟨_ | _, y⟩, p⟩ := e <;> simp [srcU] <;> norm_num
    rw [hu] at this
    simpa using this
  have hcard : J.card = 2 := by
    have h4 : J.card ≤ 2 := by
      rw [← h2.1]; exact (Finset.card_le_card h3).trans Finset.card_le_two
    by_contra hne
    have h5 : J.card ≤ 1 := by omega
    have h6 := Finset.sum_le_card_nsmul J c 2 hle
    rw [hw, nsmul_eq_mul] at h6
    have h7 : (J.card : ℝ) ≤ 1 := by exact_mod_cast h5
    linarith
  have hl : lft J = {(true, true), (false, true)} :=
    Finset.eq_of_subset_of_card_le h3 (by rw [h2.1, hcard]; exact Finset.card_le_two)
  obtain ⟨p, hp⟩ := mem_lft.1 (show ((true, true) : Bool × Bool) ∈ lft J by rw [hl]; simp)
  obtain ⟨q, hq⟩ := mem_lft.1 (show ((false, true) : Bool × Bool) ∈ lft J by rw [hl]; simp)
  have hne : (((true, true), p) : (Bool × Bool) × V) ≠ ((false, true), q) := by simp
  have hJ2 : J = {((true, true), p), ((false, true), q)} :=
    (Finset.eq_of_subset_of_card_le (by
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hp
      · rw [Finset.mem_singleton] at he; rw [he]; exact hq)
      (by rw [hcard, Finset.card_pair hne])).symm
  have hpq : ρ {p, q} = 2 := by
    have := h2.2
    rw [hcard, hJ2] at this
    simpa [rgt, hρd, Finset.image_insert] using this
  rw [hJ2, Finset.sum_pair hne] at hw
  have hp2 := hle _ hp
  have hq2 := hle _ hq
  obtain ⟨p', hp'G, hp'1, hp'c⟩ := single (true, false)
  obtain ⟨q', hq'G, hq'1, hq'c⟩ := single (false, false)
  -- parallel elements
  have par : ∀ (s : Bool) (x x' : V), ((s, true), x) ∈ G → ((s, false), x') ∈ G →
      1 ≤ c ((s, true), x) → c ((s, false), x') = 2 → ρ {x'} = 1 → ρ {x, x'} = 1 := by
    intro s x x' h1 h2 h3 h4 h5
    have h6 : ρ {x'} ≤ ρ {x, x'} := hρ.mono (by simp)
    have h7 := hρ.insert_le x {x'}
    by_contra h8
    have h9 : ρ {x, x'} = 2 := by
      change ρ {x, x'} ≤ ρ {x'} + 1 at h7
      omega
    have := pair (s, true) (s, false) x x' (by simp) h1 h2 h9
    rw [uAA, h4] at this
    linarith
  have a1 := par true p p' (hG.mem_toFinset.1 (h1 hp)) hp'G (by linarith) hp'c hp'1
  have a2 := par false q q' (hG.mem_toFinset.1 (h1 hq)) hq'G (by linarith) hq'c hq'1
  have b1 := hρ.span_union (A := {p'}) (B := {p', q'}) (C := {p, p'}) (by simp) (by simp)
    (hp'1.trans a1.symm)
  have b2 := hρ.span_union (A := {q'}) (B := {p', q'} ∪ {p, p'}) (C := {q, q'}) (by simp)
    (by simp) (hq'1.trans a2.symm)
  have b3 : ρ {p, q} ≤ ρ ({p', q'} ∪ {p, p'} ∪ {q, q'}) := hρ.mono (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
    tauto)
  have b4 := hρ.le_card {p', q'}
  have b5 : ({p', q'} : Finset V).card ≤ 2 := Finset.card_le_two
  have b6 : ρ {p', q'} = 2 := by
    change rk N _ = _ at b1 b2
    simp only [hρd] at *
    omega
  have := pair (true, false) (false, false) p' q' (by simp) hp'G hq'G b6
  rw [uAB, hp'c, hq'c] at this
  norm_num at this

end RADO

#print axioms RADO.flag_example
#print axioms RADO.rank_isRado
#print axioms RADO.srcU_not_rado
