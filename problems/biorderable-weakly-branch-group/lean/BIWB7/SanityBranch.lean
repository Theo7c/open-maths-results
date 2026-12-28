import BIWB7.Sanity

/-! # Check of the definition of `Branch`: the full group `Aut T` satisfies it. -/
namespace BIWB7
open Classical

variable {d : ℕ → ℕ}

theorem aut_iter (g : AutT d) (j : ℕ) (w : Vertex d) :
    (g : Equiv.Perm (Vertex d)) (Vertex.parent^[j] w) = Vertex.parent^[j] ((g : Equiv.Perm (Vertex d)) w) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; exact g.2 _

theorem inSubtree_aut {g : AutT d} {v : Vertex d} (hv : (g : Equiv.Perm (Vertex d)) v = v)
    (w : Vertex d) : v.InSubtree ((g : Equiv.Perm (Vertex d)) w) ↔ v.InSubtree w := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, (g : Equiv.Perm (Vertex d)).injective ?_⟩
    rw [aut_iter, hj, hv]
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [← aut_iter, hj, hv]⟩

/-- `g` on the subtree of the fixed vertex `v`, the identity elsewhere. -/
noncomputable def cut (g : AutT d) (v : Vertex d) (hv : (g : Equiv.Perm (Vertex d)) v = v) :
    AutT d :=
  ⟨Equiv.Perm.ofSubtype ((g : Equiv.Perm (Vertex d)).subtypePerm (p := v.InSubtree)
      (fun w => inSubtree_aut hv w)), by
    intro w
    by_cases h : v.InSubtree w
    · rw [Equiv.Perm.ofSubtype_apply_of_mem _ h]
      by_cases h' : v.InSubtree w.parent
      · rw [Equiv.Perm.ofSubtype_apply_of_mem _ h']; exact g.2 w
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ h']
        obtain ⟨j, hj⟩ := h
        cases j with
        | zero =>
          change w = v at hj
          subst hj
          exact (congrArg Vertex.parent hv).symm
        | succ j => exact absurd ⟨j, hj⟩ h'
    · have h' : ¬ v.InSubtree w.parent := fun ⟨j, hj⟩ => h ⟨j + 1, hj⟩
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ h, Equiv.Perm.ofSubtype_apply_of_not_mem _ h']⟩

theorem cut_in {g : AutT d} {v : Vertex d} (hv : (g : Equiv.Perm (Vertex d)) v = v) {w : Vertex d}
    (h : v.InSubtree w) : (cut g v hv : Equiv.Perm (Vertex d)) w = (g : Equiv.Perm (Vertex d)) w :=
  Equiv.Perm.ofSubtype_apply_of_mem _ h

theorem cut_out {g : AutT d} {v : Vertex d} (hv : (g : Equiv.Perm (Vertex d)) v = v) {w : Vertex d}
    (h : ¬ v.InSubtree w) : (cut g v hv : Equiv.Perm (Vertex d)) w = w :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ h

theorem mem_ristLevel_top (n : ℕ) (S : Finset {v : Vertex d // v.level = n}) :
    ∀ g : AutT d, (∀ v : Vertex d, v.level = n → (g : Equiv.Perm (Vertex d)) v = v) →
      (∀ w, (∀ v ∈ S, ¬ v.1.InSubtree w) → (g : Equiv.Perm (Vertex d)) w = w) →
      g ∈ ristLevel (⊤ : Subgroup (AutT d)) n := by
  induction S using Finset.induction_on with
  | empty =>
    intro g _ h
    have : g = 1 := Subtype.ext (Equiv.ext fun w => h w (by simp))
    rw [this]; exact Subgroup.one_mem _
  | insert v S _ ih =>
    intro g hg h
    have hv := hg v.1 v.2
    have h1 : cut g v.1 hv ∈ ristLevel (⊤ : Subgroup (AutT d)) n :=
      le_iSup (fun w : {w : Vertex d // w.level = n} => rist (⊤ : Subgroup (AutT d)) w.1) v
        ⟨Subgroup.mem_top _, fun w hw => cut_out hv hw⟩
    have hc : ∀ w, (cut g v.1 hv : Equiv.Perm (Vertex d)) w = w ∨ v.1.InSubtree w := fun w => by
      by_cases hw : v.1.InSubtree w
      · exact Or.inr hw
      · exact Or.inl (cut_out hv hw)
    have h2 : (cut g v.1 hv)⁻¹ * g ∈ ristLevel (⊤ : Subgroup (AutT d)) n := by
      apply ih
      · intro w hw
        change (cut g v.1 hv : Equiv.Perm (Vertex d))⁻¹ ((g : Equiv.Perm (Vertex d)) w) = w
        rw [hg w hw, Equiv.Perm.inv_eq_iff_eq]
        by_cases h' : v.1.InSubtree w
        · rw [cut_in hv h', hg w hw]
        · rw [cut_out hv h']
      · intro w hw
        change (cut g v.1 hv : Equiv.Perm (Vertex d))⁻¹ ((g : Equiv.Perm (Vertex d)) w) = w
        rw [Equiv.Perm.inv_eq_iff_eq]
        by_cases h' : v.1.InSubtree w
        · rw [cut_in hv h']
        · rw [cut_out hv h']
          refine h w fun u hu => ?_
          rcases Finset.mem_insert.1 hu with rfl | hu
          · exact h'
          · exact hw u hu
    have := Subgroup.mul_mem _ h1 h2
    rwa [mul_inv_cancel_left] at this

/-- The full automorphism group is a branch group. -/
theorem branch_top (hd : ∀ n, 2 ≤ d n) : Branch (⊤ : Subgroup (AutT d)) := by
  refine ⟨levelTransitive_top hd, fun n => ?_⟩
  let L := {v : Vertex d // v.level = n}
  have hfin : Finite L := by
    refine Finite.of_injective (β := (i : Fin n) → Fin (d i)) (fun v => v.2 ▸ v.1.2) ?_
    rintro ⟨⟨m, u⟩, hm⟩ ⟨⟨k, u'⟩, hk⟩ h
    change m = n at hm
    change k = n at hk
    subst hm; subst hk
    have h : u = u' := by simpa using h
    subst h; rfl
  let F : (⊤ : Subgroup (AutT d)) → (L → Vertex d) :=
    fun g v => ((g : AutT d) : Equiv.Perm (Vertex d)) v.1
  have hlev : ∀ (g : AutT d) (w : Vertex d), ((g : Equiv.Perm (Vertex d)) w).level = w.level := by
    intro g w
    exact autT_level g w
  let F' : (⊤ : Subgroup (AutT d)) → (L → L) := fun g v => ⟨F g v, (hlev _ _).trans v.2⟩
  have hq : ∀ g h : (⊤ : Subgroup (AutT d)), F' g = F' h →
      g⁻¹ * h ∈ (ristLevel (⊤ : Subgroup (AutT d)) n).subgroupOf ⊤ := by
    intro g h e
    have hfix : ∀ v : Vertex d, v.level = n →
        ((((g⁻¹ * h : (⊤ : Subgroup (AutT d))) : AutT d) : Equiv.Perm (Vertex d))) v = v := by
      intro v hv
      have := congrArg Subtype.val (congrFun e ⟨v, hv⟩)
      change ((g : AutT d) : Equiv.Perm (Vertex d))⁻¹ (((h : AutT d) : Equiv.Perm (Vertex d)) v) = v
      rw [Equiv.Perm.inv_eq_iff_eq]; exact this.symm
    have := Fintype.ofFinite L
    refine Subgroup.mem_subgroupOf.2 (mem_ristLevel_top n Finset.univ _ hfix fun w hw => ?_)
    -- `w` has level below `n`, so it is an ancestor of a vertex of level `n`.
    have hlt : w.level < n := by
      by_contra hge
      push Not at hge
      refine hw ⟨Vertex.parent^[w.level - n] w, ?_⟩ (Finset.mem_univ _) ⟨_, rfl⟩
      rw [← vert_ext0 hd w, parent_iter']
      exact Nat.sub_sub_self hge
    have h1 : w = Vertex.parent^[n - w.level] (vert (ext0 hd w.2) n) := by
      rw [parent_iter', Nat.sub_sub_self hlt.le]; exact (vert_ext0 hd w).symm
    conv_lhs => rw [h1, aut_iter, hfix (vert (ext0 hd w.2) n) rfl]
    exact h1.symm
  have : Finite ((⊤ : Subgroup (AutT d)) ⧸ (ristLevel (⊤ : Subgroup (AutT d)) n).subgroupOf ⊤) := by
    refine Finite.of_injective (β := L → L) (fun q => F' q.out) fun a b h => ?_
    rw [← Quotient.out_eq' a, ← Quotient.out_eq' b]
    exact QuotientGroup.eq.2 (hq _ _ h)
  exact Subgroup.finiteIndex_of_finite_quotient

end BIWB7

#print axioms BIWB7.branch_top
