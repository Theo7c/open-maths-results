import GAM.Main

/-! # Sanity check: the hypotheses of the statement can hold (the free matroid on four elements). -/

namespace GAM

/-- With no arcs and `X` everything, the free matroid is a gammoid. -/
theorem free_isGammoid : IsGammoid (Matroid.freeOn (Set.univ : Set (Fin 4))) := by
  classical
  refine ⟨fun _ _ => False, Set.univ, fun W _ => ?_⟩
  have hW : (Matroid.freeOn (Set.univ : Set (Fin 4))).eRk W = W.encard :=
    Matroid.Indep.eRk_eq_encard (by simp)
  rw [hW]
  change IsGreatest _ W.ncard
  constructor
  · let e := (Set.toFinite W).toFinset.equivFin.symm
    rw [Set.ncard_eq_toFinset_card W]
    refine ⟨fun i => [(e i : Fin 4)], fun i => ⟨by simp, by simp, ⟨e i, ?_, rfl⟩, ⟨e i, trivial, rfl⟩⟩, ?_⟩
    · exact (Set.Finite.mem_toFinset _).1 (e i).2
    · intro i j hij
      intro x hx hy
      rw [List.mem_singleton] at hx hy
      exact hij (e.injective (Subtype.ext (hx.symm.trans hy)))
  · rintro k ⟨P, hP, hd⟩
    choose h1 h2 h3 h4 using hP
    choose a ha ha' using h3
    have hinj : Function.Injective a := by
      intro i j hij
      by_contra hne
      exact hd hne (List.mem_of_mem_head? (ha' i)) (hij ▸ List.mem_of_mem_head? (ha' j))
    have h5 : (Set.range a).ncard ≤ W.ncard :=
      Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact ha i) (Set.toFinite W)
    rwa [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h5

theorem free_eRank : (Matroid.freeOn (Set.univ : Set (Fin 4))).eRank = 4 := by
  rw [← Matroid.eRk_ground, Matroid.Indep.eRk_eq_encard (by simp)]
  simp

/-- So the theorem really applies to it. -/
example : HasThreePointPlane (Matroid.freeOn (Set.univ : Set (Fin 4))) ∨
    IsUnionOfTwoSkewLongLines (Matroid.freeOn (Set.univ : Set (Fin 4))) :=
  gam_full _ _ free_isGammoid free_eRank

end GAM
