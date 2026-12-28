import UNIONSG.Defs

/-! # Finitely generated groups covered by finitely many commuting sets are residually finite -/

namespace UNIONSG
universe u

theorem abelian_rf (A : Type u) [AddCommGroup A] [AddGroup.FG A] (a : A) (ha : a ≠ 0) :
    ∃ N : AddSubgroup A, N.FiniteIndex ∧ a ∉ N := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have hfa : f a ≠ 0 := fun h => ha (f.injective (h.trans (map_zero f).symm))
  have fin : ∀ (H : Type) [AddCommGroup H] [Finite H] (g : A →+ H), g a ≠ 0 →
      ∃ N : AddSubgroup A, N.FiniteIndex ∧ a ∉ N := fun H _ _ g hg =>
    ⟨g.ker, AddSubgroup.finiteIndex_ker g, by simpa [AddMonoidHom.mem_ker] using hg⟩
  by_cases h1 : (f a).1 = 0
  · have h2 : (f a).2 ≠ 0 := fun h2 => hfa (Prod.ext h1 h2)
    obtain ⟨i, hi⟩ : ∃ i, (f a).2 i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h2 (DFinsupp.ext hcon)
    have : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    exact fin (ZMod (p i ^ e i)) (((DFinsupp.evalAddMonoidHom i).comp
      (AddMonoidHom.snd _ _)).comp f.toAddMonoidHom) hi
  · obtain ⟨i, hi⟩ : ∃ i, (f a).1 i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h1 (Finsupp.ext hcon)
    let k := ((f a).1 i).natAbs + 1
    have : NeZero k := ⟨Nat.succ_ne_zero _⟩
    refine fin (ZMod k) ((((Int.castAddHom (ZMod k)).comp (Finsupp.applyAddHom i)).comp
      (AddMonoidHom.fst _ _)).comp f.toAddMonoidHom) ?_
    change (((f a).1 i : ℤ) : ZMod k) ≠ 0
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    exact hi (Int.eq_zero_of_abs_lt_dvd hd (by rw [Int.abs_eq_natAbs]; simp [k]))

theorem group_closure_comm {G : Type u} [Group G] {s : Set G}
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) :
    ∀ x ∈ Subgroup.closure s, ∀ y ∈ Subgroup.closure s, x * y = y * x := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Subgroup.closure s, Commute x y := by
    intro x hx y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy => exact h x hx y hy
    | one => exact Commute.one_right x
    | mul a b _ _ ha hb => exact ha.mul_right hb
    | inv a _ ha => exact ha.inv_right
  intro x hx y hy
  change Commute x y
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h1 x hx y hy
  | one => exact Commute.one_left y
  | mul a b _ _ ha hb => exact ha.mul_left hb
  | inv a _ ha => exact ha.inv_left

open Pointwise in
/-- Steps 4(5) and 5: a separating subgroup of finite index. -/
theorem group_rf {G : Type u} [Group G] [Group.FG G] {n : ℕ} (P : Fin n → Set G)
    (hcomm : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, x * y = y * x) (hcov : ∀ x, ∃ i, x ∈ P i)
    (g : G) (hg : g ≠ 1) : ∃ K : Subgroup G, K.FiniteIndex ∧ g ∉ K := by
  obtain ⟨i, -, hi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover
    (s := Finset.univ) (g := fun _ : Fin n => (1 : G)) (H := fun i => Subgroup.closure (P i)) (by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := hcov x
      simp only [one_smul, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
      exact ⟨i, Subgroup.subset_closure hi⟩)
  generalize hH : Subgroup.closure (P i) = H at hi
  have hHc : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := hH ▸ group_closure_comm (hcomm i)
  by_cases hgH : g ∈ H
  · let _ : CommGroup H :=
      { (inferInstance : Group H) with mul_comm := fun x y => Subtype.ext (hHc x x.2 y y.2) }
    have hfg : Group.FG H := Subgroup.fg_of_index_ne_zero H
    have : AddGroup.FG (Additive H) := inferInstance
    obtain ⟨N, hN, hgN⟩ := abelian_rf (Additive H) (Additive.ofMul ⟨g, hgH⟩)
      (fun h => hg (congrArg Subtype.val (Additive.ofMul.injective h)))
    let N' : Subgroup H := AddSubgroup.toSubgroup' N
    have hN' : N'.index ≠ 0 := hN.index_ne_zero
    refine ⟨N'.map H.subtype, ⟨?_⟩, ?_⟩
    · rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hN' hi.index_ne_zero
    · rintro ⟨x, hx, hxg⟩
      obtain rfl : x = ⟨g, hgH⟩ := Subtype.ext hxg
      exact hgN hx
  · exact ⟨H, hi, hgH⟩

end UNIONSG
