import RADO.Defs
import RADO.Joint

/-! From Mathlib matroids to rank functions on finsets; quotients in the literal sense. -/

namespace RADO

open Set
open scoped Matroid

universe u

section Rank
variable {α : Type*}

theorem rk_cast {M : Matroid α} (h : M.E.Finite) (X : Set α) : ((rk M X : ℕ) : ℕ∞) = M.eRk X := by
  unfold rk
  apply ENat.coe_toNat
  rw [← M.eRk_inter_ground]
  exact ((M.eRk_le_encard _).trans_lt (h.subset inter_subset_right).encard_lt_top).ne

theorem rk_submod {M : Matroid α} (h : M.E.Finite) (X Y : Set α) :
    rk M (X ∪ Y) + rk M (X ∩ Y) ≤ rk M X + rk M Y := by
  have := M.eRk_inter_add_eRk_union_le X Y
  rw [← rk_cast h, ← rk_cast h, ← rk_cast h, ← rk_cast h] at this
  have h2 : rk M (X ∩ Y) + rk M (X ∪ Y) ≤ rk M X + rk M Y := by exact_mod_cast this
  omega

theorem rk_mono {M : Matroid α} (h : M.E.Finite) {X Y : Set α} (hXY : X ⊆ Y) :
    rk M X ≤ rk M Y := by
  have := M.eRk_mono hXY
  rw [← rk_cast h, ← rk_cast h] at this
  exact_mod_cast this

theorem rankFn_rk [Finite α] [DecidableEq α] (M : Matroid α) :
    RankFn (fun X : Finset α => rk M (X : Set α)) where
  empty := by simp [rk]
  mono S T h := rk_mono (Set.toFinite _) (Finset.coe_subset.2 h)
  insert_le x S := by
    have := M.eRk_insert_le_add_one x (S : Set α)
    rw [← rk_cast (Set.toFinite _), ← rk_cast (Set.toFinite _)] at this
    rw [Finset.coe_insert]
    exact_mod_cast this
  submod S T := by
    simp only [Finset.coe_union, Finset.coe_inter]
    exact rk_submod (Set.toFinite _) _ _

theorem indep_iff_rk [Finite α] (M : Matroid α) (S : Finset α) :
    M.Indep (S : Set α) ↔ rk M (S : Set α) = S.card := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite S.finite_toSet, ← rk_cast (Set.toFinite _),
    Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_inj

/-- Rank in a contraction. -/
theorem eRk_contract (Q : Matroid α) {Z C : Set α} (hZ : Disjoint Z C) :
    (Q ／ C).eRk Z + Q.eRk C = Q.eRk (Z ∪ C) := by
  obtain ⟨J, hJ⟩ := Q.exists_isBasis' C
  obtain ⟨I, hI, hJI⟩ := hJ.indep.subset_isBasis'_of_subset
    (hJ.subset.trans (subset_union_right : C ⊆ Z ∪ C))
  have h1 : I ∩ C = J := (hJ.eq_of_subset_indep (hI.indep.subset inter_subset_left)
    (subset_inter hJI hJ.subset) inter_subset_right).symm
  have h2 := hI.contract_isBasis' hJ
    (hI.indep.subset (union_subset sdiff_subset hJI))
  have h3 : (Z ∪ C) \ C = Z := by rw [union_sdiff_right, hZ.sdiff_eq_left]
  rw [h3] at h2
  rw [h2.eRk_eq_encard, hJ.eRk_eq_encard, hI.eRk_eq_encard, ← h1]
  exact Set.encard_sdiff_add_encard_inter I C

end Rank

/-- The easy half of Oxley 7.3.6: a quotient has smaller rank increments. -/
theorem IsQuotient.rank_le {α : Type u} {N M : Matroid α} (h : IsQuotient N M)
    (hN : N.E = univ) (hM : M.E = univ) {X Y : Set α} (hXY : X ⊆ Y) :
    rk N Y + rk M X ≤ rk N X + rk M Y := by
  obtain ⟨β, Q, C, hQ, -, h1, h2⟩ := h
  have hNf : ∀ Z : Set α, rk N Z + rk Q C = rk Q (Sum.inl '' Z ∪ C) := by
    intro Z
    have hd : Disjoint (Sum.inl '' Z) C := by
      have h3 : Sum.inl '' N.E = Q.E \ C := by
        have := congrArg Matroid.E h1
        rwa [Matroid.map_ground, Matroid.contract_ground] at this
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hC
      have : Sum.inl z ∈ Q.E \ C := by rw [← h3, hN]; exact ⟨z, mem_univ _, rfl⟩
      exact this.2 hC
    have h4 := eRk_contract Q hd
    rw [← h1, Matroid.eRk_map _ _ (by rw [hN]; exact subset_univ _)] at h4
    have h5 : N.eRk Z ≠ ⊤ := by
      intro h; rw [h, top_add, ← rk_cast hQ] at h4
      exact ENat.coe_ne_top _ h4.symm
    have h6 : ((rk N Z : ℕ) : ℕ∞) = N.eRk Z := ENat.coe_toNat h5
    rw [← h6, ← rk_cast hQ, ← rk_cast hQ] at h4
    exact_mod_cast h4
  have hMf : ∀ Z : Set α, rk M Z = rk Q (Sum.inl '' Z) := by
    intro Z
    have h3 : Sum.inl '' M.E = Q.E \ C := by
      have := congrArg Matroid.E h2
      rwa [Matroid.map_ground, Matroid.delete_ground] at this
    have h4 : (Sum.inl '' Z : Set (α ⊕ β)) ⊆ Q.E \ C := by
      rw [← h3, hM]; exact Set.image_mono (subset_univ _)
    unfold rk
    rw [← Matroid.eRk_map M Sum.inl_injective.injOn (by rw [hM]; exact subset_univ _), h2,
      Matroid.delete_eq_restrict, Matroid.restrict_eRk_eq _ h4]
  have h3 := rk_submod hQ (Sum.inl '' X ∪ C) (Sum.inl '' Y)
  have h4 : (Sum.inl '' X ∪ C ∪ Sum.inl '' Y : Set (α ⊕ β)) = Sum.inl '' Y ∪ C := by
    have : (Sum.inl '' X : Set (α ⊕ β)) ⊆ Sum.inl '' Y := Set.image_mono hXY
    rw [union_right_comm, union_eq_self_of_subset_left this]
  have h5 : rk Q (Sum.inl '' X) ≤ rk Q ((Sum.inl '' X ∪ C) ∩ Sum.inl '' Y) :=
    rk_mono hQ (subset_inter subset_union_left (Set.image_mono hXY))
  rw [h4] at h3
  have := hNf X
  have := hNf Y
  rw [hMf X, hMf Y]
  omega

/-- The rank inequality along a flag. -/
theorem IsFlagMatroid.rank_le {E : Type u} {k : ℕ} {M : Fin k → Matroid E} (h : IsFlagMatroid M)
    {X Y : Set E} (hXY : X ⊆ Y) (i : ℕ) (hi : i < k) :
    ∀ l (hl : l ≤ i), rk (M ⟨l, by omega⟩) Y + rk (M ⟨i, hi⟩) X ≤
      rk (M ⟨l, by omega⟩) X + rk (M ⟨i, hi⟩) Y := by
  intro l hl
  induction i, hl using Nat.le_induction with
  | base => omega
  | succ i hl ih =>
    have h1 := ih (by omega)
    have h2 := (h.quotient ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl).rank_le (h.ground _) (h.ground _) hXY
    omega

end RADO
