/-
The rest of section 7, the counting of section 8, and Theorem M.
AI-written. Apache 2.0.
-/
import CIS.Side

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace CIS

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {k : ℕ} {S A B C D : Finset V}
variable (s : Side G k S A B) (o : Ord s C D)

/-- One of `X_A \ L_A`, `Y_A \ L_A` meets every pair of `F_A`. -/
def Cut (Z : Finset V) : Prop :=
  (Z = s.X \ Lk G k S A B ∨ Z = s.Y \ Lk G k S A B) ∧ ∃ r : V → V, Set.InjOn r Z ∧
    ∀ p ∈ Fset s, ∃ v ∈ Z, (v = p.1 ∨ v = p.2) ∧ (r v = s.u p.1 ∨ r v = s.w p.2)

lemma cut_X : Cut s (s.X \ Lk G k S A B) := by
  refine ⟨Or.inl rfl, s.u, s.uinj.mono (coe_subset.2 sdiff_subset), fun p hp => ?_⟩
  obtain ⟨x1, _, _, _, _, xl, _⟩ := mem_Fset s hp
  exact ⟨p.1, mem_sdiff.2 ⟨x1, xl⟩, Or.inl rfl, Or.inl rfl⟩

lemma cut_Y : Cut s (s.Y \ Lk G k S A B) := by
  refine ⟨Or.inr rfl, s.w, s.winj.mono (coe_subset.2 sdiff_subset), fun p hp => ?_⟩
  obtain ⟨_, y1, _, _, _, _, yl⟩ := mem_Fset s hp
  exact ⟨p.2, mem_sdiff.2 ⟨y1, yl⟩, Or.inr rfl, Or.inr rfl⟩

lemma Cut.sub {Z : Finset V} (c : Cut s Z) : Z ⊆ (A ∩ B) \ Lk G k S A B := by
  rcases c.1 with rfl | rfl
  · exact sdiff_subset_sdiff s.Xsub (Subset.refl _)
  · exact sdiff_subset_sdiff s.Ysub (Subset.refl _)

lemma Cut.card {Z : Finset V} (c : Cut s Z) : Z.card ≤ s.X.card := by
  rcases c.1 with rfl | rfl
  · exact card_le_card sdiff_subset
  · exact (card_le_card sdiff_subset).trans s.Ycard.le

lemma Cut.subS {Z : Finset V} (c : Cut s Z) : Z ⊆ A \ Lk G k S A B := fun v hv => by
  have := mem_sdiff.1 (c.sub s hv)
  exact mem_sdiff.2 ⟨(mem_inter.1 this.1).1, this.2⟩

/-- 7.5. -/
lemma sep_dom (h : Setting G k S A B) {J Z : Finset V} (c : Cut s Z) (dis : Disjoint J Z)
    (hJ : Inseparable (GS s o) k (A \ Lk G k S A B) J)
    {P Q : Finset V} (sp : Sep G S P Q) (sm : (P ∩ Q).card < k) (nP : ¬ J ⊆ P) (nQ : ¬ J ⊆ Q) :
    Dom B A P Q := by
  have JS : J ⊆ S := hJ.1.trans (sdiff_subset.trans h.sep.left)
  have main : ∀ P Q : Finset V, Sep G S P Q → (P ∩ Q).card < k → ¬ J ⊆ P → ¬ J ⊆ Q →
      (Pl A B P Q).card ≤ (Pl A B Q P).card → ¬ Dom B A P Q → False := by
    intro P Q sp sm nP nQ le nd
    have pr : Proper P Q := by
      constructor
      · obtain ⟨v, hv, hv'⟩ := not_subset.1 nQ
        exact ⟨v, mem_sdiff.2 ⟨((sp.mem v).1 (JS hv)).resolve_right hv', hv'⟩⟩
      · obtain ⟨v, hv, hv'⟩ := not_subset.1 nP
        exact ⟨v, mem_sdiff.2 ⟨((sp.mem v).1 (JS hv)).resolve_left hv', hv'⟩⟩
    have hs : SS G k S B A P Q := ⟨sp, pr, sm, nd, by simp only [Pl_comm A B]; exact le⟩
    obtain ⟨_, r, rinj, rcov⟩ := c
    set S' := A \ Lk G k S A B with hS'
    have ZS : Z ⊆ S' := Cut.subS s ⟨(by assumption), r, rinj, rcov⟩
    set Z' := Z.filter (fun v => r v ∈ Al B A P Q) with hZ'
    have Z'S : Z' ⊆ S' := (filter_subset _ _).trans ZS
    have SS' : S' ⊆ S := sdiff_subset.trans h.sep.left
    have sep' : Sep (GS s o) S' ((P ∩ S') ∪ Z') ((Q ∩ S') ∪ Z') := by
      refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
      · ext v
        have h1 : v ∈ Z' → v ∈ S' := fun q => Z'S q
        have h2 : v ∈ S' → v ∈ P ∨ v ∈ Q := fun q => (sp.mem v).1 (SS' q)
        simp only [mem_union, mem_inter]; tauto
      · rw [mem_union, not_or] at ha' hb'
        have a1 := mem_inter.1 ((mem_union.1 ha).resolve_right ha'.2)
        have b1 := mem_inter.1 ((mem_union.1 hb).resolve_right hb'.2)
        have aQ : a ∉ Q := fun q => ha'.1 (mem_inter.2 ⟨q, a1.2⟩)
        have bP : b ∉ P := fun q => hb'.1 (mem_inter.2 ⟨q, b1.2⟩)
        obtain ⟨p, pF, e, uB, wB⟩ := (crossing s o h hs).2 a (mem_sdiff.1 a1.2).1 b
          (mem_sdiff.1 b1.2).1 a1.1 aQ b1.1 bP hab
        obtain ⟨v, vZ, vp, rv⟩ := rcov p pF
        have vZ' : v ∈ Z' := by
          refine mem_filter.2 ⟨vZ, ?_⟩
          rcases rv with q | q
          · exact q ▸ uB
          · exact q ▸ wB
        have : v = a ∨ v = b := by
          rcases e with ⟨e1, e2'⟩ | ⟨e1, e2'⟩ <;> rcases vp with q | q <;> subst q e1 e2' <;> simp
        rcases this with q | q
        · exact ha'.2 (q ▸ vZ')
        · exact hb'.2 (q ▸ vZ')
    have card' : (((P ∩ S') ∪ Z') ∩ ((Q ∩ S') ∪ Z')).card < k := by
      have sub : ((P ∩ S') ∪ Z') ∩ ((Q ∩ S') ∪ Z') ⊆ ((P ∩ Q) ∩ A) ∪ Z' := by
        intro v hv
        have : v ∈ S' → v ∈ A := fun q => (mem_sdiff.1 q).1
        simp only [mem_inter, mem_union] at hv ⊢; tauto
      have c1 := card_le_card sub
      have c2 := card_union_le ((P ∩ Q) ∩ A) Z'
      have c3 : Z'.card ≤ (Al B A P Q).card :=
        card_le_card_of_injOn r (fun v hv => (mem_filter.1 hv).2)
          (rinj.mono (coe_subset.2 (filter_subset _ _)))
      have c4 : ((P ∩ Q) ∩ A).card + (Al B A P Q).card ≤ (P ∩ Q).card := by
        rw [← card_union_of_disjoint]
        · refine card_le_card (union_subset inter_subset_left ?_)
          exact inter_subset_right
        · refine disjoint_left.2 fun v a b => ?_
          exact (mem_sdiff.1 (mem_inter.1 b).1).2 (mem_inter.1 a).2
      omega
    have back : ∀ R : Finset V, J ⊆ (R ∩ S') ∪ Z' → J ⊆ R := by
      intro R q v hv
      rcases mem_union.1 (q hv) with d | d
      · exact (mem_inter.1 d).1
      · exact absurd (mem_filter.1 d).1 (disjoint_left.1 dis hv)
    rcases hJ.2 _ _ sep' card' with q | q
    · exact nP (back _ q)
    · exact nQ (back _ q)
  by_contra nd
  rcases le_total (Pl A B P Q).card (Pl A B Q P).card with le | le
  · exact main P Q sp sm nP nQ le nd
  · exact main Q P sp.symm (by rwa [inter_comm]) nQ nP le (fun d => nd (Dom_swap.1 d))

/-- 7.6. -/
lemma half_J (h : Setting G k S A B) (cd : Sep G S C D) {J Z : Finset V} (hJk : k ≤ J.card)
    (hJ : Inseparable (GS s o) k (A \ Lk G k S A B) J)
    (Zsub : Z ⊆ (A ∩ B) \ Lk G k S A B)
    (ip : ∀ a ∈ Z ∩ (Tset G k S A B \ D), ∀ b ∈ (Tset G k S A B \ D) \ Z, o.p a < o.p b)
    (iq : ∀ a ∈ Z ∩ (Tset G k S A B \ C), ∀ b ∈ (Tset G k S A B \ C) \ Z, o.q a < o.q b)
    (sp : Sep (GA s) (A \ Lk G k S A B) ((C ∩ (A \ Lk G k S A B)) ∪ Z)
      ((D ∩ (A \ Lk G k S A B)) ∪ Z))
    (sm : (((C ∩ (A \ Lk G k S A B)) ∪ Z) ∩ ((D ∩ (A \ Lk G k S A B)) ∪ Z)).card < k) :
    J ⊆ (C ∩ (A \ Lk G k S A B)) ∪ Z ∨ J ⊆ (D ∩ (A \ Lk G k S A B)) ∪ Z := by
  set S' := A \ Lk G k S A B with hS'
  set C' := (C ∩ S') ∪ Z with hC'
  set D' := (D ∩ S') ∪ Z with hD'
  set TD := Tset G k S A B \ D with hTD
  set TC := Tset G k S A B \ C with hTC
  set zC := (Z ∩ TD).card with hzC
  set zD := (Z ∩ TC).card with hzD
  have TCD : ∀ v ∈ Tset G k S A B, v ∈ C ∨ v ∈ D := fun v hv =>
    (cd.mem v).1 (h.sep.left (mem_inter.1 (mem_sdiff.1 hv).1).1)
  have above : ∀ (E : Finset V) (r : V → ℕ), Set.InjOn r E → (∀ t ∈ E, 1 ≤ r t) →
      (∀ a ∈ Z ∩ E, ∀ b ∈ E \ Z, r a < r b) → ∀ t ∈ E, t ∉ Z → (Z ∩ E).card < r t := by
    intro E r ri r1 im t tE tZ
    have : (Z ∩ E).card ≤ r t - 1 := by
      refine card_le_of_injOn_pos (f := r) (ri.mono (coe_subset.2 inter_subset_right))
        fun a ha => ?_
      have := im a ha t (mem_sdiff.2 ⟨tE, tZ⟩)
      exact ⟨r1 a (mem_inter.1 ha).2, by omega⟩
    have := r1 t tE
    omega
  have pa := above TD o.p o.p_inj (fun t ht => (o.p_range t ht).1) ip
  have qa := above TC o.q o.q_inj (fun t ht => (o.q_range t ht).1) iq
  have memC : ∀ v, v ∈ C' ↔ (v ∈ C ∧ v ∈ S') ∨ v ∈ Z := fun v => by
    rw [hC', mem_union, mem_inter]
  have memD : ∀ v, v ∈ D' ↔ (v ∈ D ∧ v ∈ S') ∨ v ∈ Z := fun v => by
    rw [hD', mem_union, mem_inter]
  set f := pos TD o.p zC TD.card with hf
  set g := pos TC o.q zD TC.card with hg
  have fz : ∀ a ∈ C' \ D', a ∈ TD → zC < o.p a := by
    intro a ha aT
    refine pa a aT fun q => ?_
    exact (mem_sdiff.1 ha).2 ((memD a).2 (Or.inr q))
  have gz : ∀ a ∈ D' \ C', a ∈ TC → zD < o.q a := by
    intro a ha aT
    refine qa a aT fun q => ?_
    exact (mem_sdiff.1 ha).2 ((memC a).2 (Or.inr q))
  have sle : (C' ∩ D').card ≤ (Rset G k S A B C D).card + zC + zD := by
    have sub : C' ∩ D' ⊆ Rset G k S A B C D ∪ (Z ∩ TD) ∪ (Z ∩ TC) := by
      intro v hv
      rw [mem_inter, memC, memD] at hv
      by_cases vR : v ∈ Rset G k S A B C D
      · exact mem_union_left _ (mem_union_left _ vR)
      have vS : v ∈ S' := by
        rcases hv.1 with q | q
        · exact q.2
        · have := mem_sdiff.1 (Zsub q)
          exact mem_sdiff.2 ⟨(mem_inter.1 this.1).1, this.2⟩
      have nR : ¬ ((v ∈ C ∧ v ∈ D) ∨ v ∈ Lk G k S B A) := fun q =>
        vR (mem_inter.2 ⟨vS, mem_union.2 (q.imp_left mem_inter.2)⟩)
      rw [not_or] at nR
      have vZ : v ∈ Z := by
        rcases hv.1 with q | q
        · rcases hv.2 with q' | q'
          · exact absurd ⟨q.1, q'.1⟩ nR.1
          · exact q'
        · exact q
      have vT : v ∈ Tset G k S A B := by
        have := mem_sdiff.1 (Zsub vZ)
        exact mem_sdiff.2 ⟨this.1, by rw [mem_union, not_or]; exact ⟨this.2, nR.2⟩⟩
      by_cases vD : v ∈ D
      · have vC : v ∉ C := fun q => nR.1 ⟨q, vD⟩
        exact mem_union_right _ (mem_inter.2 ⟨vZ, mem_sdiff.2 ⟨vT, vC⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨vZ, mem_sdiff.2 ⟨vT, vD⟩⟩))
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have := card_union_le (Rset G k S A B C D) (Z ∩ TD)
    omega
  have un : C' ∪ D' = S' := sp.1
  have half := halfGraph (G := GS s o) (k := k) (S := S') (U := C') (W := D') (J := J) un f g
    (pos_injOn o.p_inj fz (fun a ha => (o.p_range a ha).2))
    (pos_injOn o.q_inj gz (fun a ha => (o.q_range a ha).2))
    (pos_one_le fz) (pos_one_le gz) (k - 1 - (C' ∩ D').card) (by omega) sm (by
      intro a ha b hb hab
      have a' := mem_sdiff.1 ha
      have b' := mem_sdiff.1 hb
      have aS : a ∈ S' := un ▸ mem_union_left _ a'.1
      have bS : b ∈ S' := un ▸ mem_union_right _ b'.1
      rcases GS_adj s o hab with q | q | q | q | q
      · exact absurd q (sp.2 a a'.1 a'.2 b b'.1 b'.2)
      · exact absurd ((memC b).2 (Or.inl ⟨(mem_inter.1 q.2.2).2, bS⟩)) b'.2
      · exact absurd ((memD a).2 (Or.inl ⟨(mem_inter.1 q.2.1).2, aS⟩)) a'.2
      · obtain ⟨x1, y1, le⟩ := q
        rw [hf, hg, pos_mem x1, pos_mem y1]
        have := fz a ha x1
        have := gz b hb y1
        omega
      · obtain ⟨_, y1, _⟩ := q
        have y2 := mem_sdiff.1 y1
        have aD := (TCD a y2.1).resolve_left y2.2
        exact absurd ((memD a).2 (Or.inl ⟨aD, aS⟩)) a'.2) hJ hJk
  rcases half with q | q | ⟨e, _⟩
  · exact Or.inl q
  · exact Or.inr q
  · omega

set_option maxHeartbeats 8000000 in
/-- 7.2: inseparable sets of `G_A*` are inseparable in `G`. -/
lemma insep_GS (h : Setting G k S A B) (cd : MaxCD G k S A B C D) {J : Finset V}
    (hJ : Inseparable (GS s o) k (A \ Lk G k S A B) J) (hJk : k ≤ J.card) :
    Inseparable G k S J := by
  have JS : J ⊆ S := hJ.1.trans (sdiff_subset.trans h.sep.left)
  by_contra notG
  obtain ⟨U, W, su, sm, nU, nW⟩ : ∃ U W, Sep G S U W ∧ (U ∩ W).card < k ∧ ¬ J ⊆ U ∧ ¬ J ⊆ W := by
    by_contra no
    refine notG ⟨JS, fun U W su c => ?_⟩
    by_contra d
    rw [not_or] at d
    exact no ⟨U, W, su, c, d.1, d.2⟩
  obtain ⟨Z0, c0, dis0⟩ : ∃ Z, Cut s Z ∧ Disjoint J Z := by
    rcases avoids_one s o h hJ hJk with q | q
    · exact ⟨_, cut_X s, q⟩
    · exact ⟨_, cut_Y s, q⟩
  have domUW := sep_dom s o h c0 dis0 hJ su sm nU nW
  set S' := A \ Lk G k S A B with hS'
  have prUW : Proper U W := by
    constructor
    · obtain ⟨v, hv, hv'⟩ := not_subset.1 nW
      exact ⟨v, mem_sdiff.2 ⟨((su.mem v).1 (JS hv)).resolve_right hv', hv'⟩⟩
    · obtain ⟨v, hv, hv'⟩ := not_subset.1 nU
      exact ⟨v, mem_sdiff.2 ⟨((su.mem v).1 (JS hv)).resolve_left hv', hv'⟩⟩
  -- 7.7: `(C, D)` separates two vertices of `J`
  have side : ∀ U W : Finset V, Sep G S U W → (U ∩ W).card < k → Dom B A U W → ¬ J ⊆ U →
      J ⊆ (B ∪ W) ∩ S' ∧
      (Pl A B U W).card + ((A ∩ B) ∩ (U ∩ W)).card + (Al A B U W).card ≤ (U ∩ W).card := by
    intro U W su sm dom nU
    have ord := order_pq su h.sep
    have d1 := dom.1
    rw [Pl_comm] at d1
    refine ⟨?_, by omega⟩
    have c := h.sep.corner su
    have SS' : S' ⊆ S := sdiff_subset.trans h.sep.left
    have sep' : Sep (GS s o) S' (U ∩ S') ((B ∪ W) ∩ S') := by
      refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
      · ext v
        have h1 : v ∈ S' → v ∈ U ∨ v ∈ W := fun q => (su.mem v).1 (SS' q)
        simp only [mem_union, mem_inter]; tauto
      · have a1 := mem_inter.1 ha
        have b1 := mem_inter.1 hb
        have aBW : a ∉ B ∪ W := fun q => ha' (mem_inter.2 ⟨q, a1.2⟩)
        have aB : a ∉ B := fun q => aBW (mem_union_left _ q)
        have bU : b ∉ U := fun q => hb' (mem_inter.2 ⟨q, b1.2⟩)
        have nG : ¬ G.Adj a b := c.2 a (mem_inter.2 ⟨(mem_sdiff.1 a1.2).1, a1.1⟩) aBW b b1.1
          (fun q => bU (mem_inter.1 q).2)
        rcases GS_new s o hab with q | ⟨aT, _⟩
        · rcases GA_adj s q with q | q | q
          · exact nG q
          · exact aB (mem_inter.1 (s.Xsub (mem_Fset s q).1)).2
          · exact aB (mem_inter.1 (s.Ysub (mem_Fset s q).2.1)).2
        · exact aB (mem_inter.1 (mem_sdiff.1 aT).1).2
    have card' : ((U ∩ S') ∩ ((B ∪ W) ∩ S')).card < k := by
      have sub : (U ∩ S') ∩ ((B ∪ W) ∩ S')
          ⊆ Pl A B U W ∪ ((A ∩ B) ∩ (U ∩ W)) ∪ Al A B U W := by
        intro v hv
        have : v ∈ S' → v ∈ A := fun q => (mem_sdiff.1 q).1
        unfold Pl Al
        clear * - this hv; simp only [mem_inter, mem_union, mem_sdiff] at hv ⊢; tauto
      have c1 := card_le_card sub
      have c2 := card_union_le (Pl A B U W ∪ ((A ∩ B) ∩ (U ∩ W))) (Al A B U W)
      have c3 := card_union_le (Pl A B U W) ((A ∩ B) ∩ (U ∩ W))
      omega
    refine (hJ.2 _ _ sep' card').resolve_left fun q => nU fun v hv => ?_
    exact (mem_inter.1 (q hv)).1
  have cdsep : ¬ J ⊆ C ∧ ¬ J ⊆ D := by
    obtain ⟨JW, o1⟩ := side U W su sm domUW nU
    obtain ⟨JU, o2'⟩ := side W U su.symm (by rwa [inter_comm]) (Dom_swap.2 domUW) nW
    have Jsub : J ∪ (A ∩ B)
        ⊆ Pl A B U W ∪ ((A ∩ B) ∩ (U ∩ W)) ∪ Al A B U W ∪ Pl A B W U := by
      intro v hv
      unfold Pl Al
      rcases mem_union.1 hv with q | q
      · have a := mem_inter.1 (JW q)
        have b := mem_inter.1 (JU q)
        have va : v ∈ A := (mem_sdiff.1 a.2).1
        have bw := mem_union.1 a.1
        have bu := mem_union.1 b.1
        have uw := (su.mem v).1 (JS q)
        by_cases vB : v ∈ B <;> by_cases vU : v ∈ U <;> by_cases vW : v ∈ W <;>
          simp only [mem_union, mem_inter, mem_sdiff, va, vB, vU, vW, and_true, true_and, and_false,
            false_and, or_true, true_or, or_false, false_or, not_true, not_false_eq_true] at bw bu uw ⊢
      · have ab := mem_inter.1 q
        have uw := (su.mem v).1 (h.sep.left ab.1)
        by_cases vU : v ∈ U <;> by_cases vW : v ∈ W <;>
          simp only [mem_union, mem_inter, mem_sdiff, ab.1, ab.2, vU, vW, and_true, true_and, and_false,
            false_and, or_true, true_or, or_false, false_or, not_true, not_false_eq_true] at uw ⊢
    have c1 := card_le_card Jsub
    have c2 := card_union_le (Pl A B U W ∪ ((A ∩ B) ∩ (U ∩ W)) ∪ Al A B U W) (Pl A B W U)
    have c3 := card_union_le (Pl A B U W ∪ ((A ∩ B) ∩ (U ∩ W))) (Al A B U W)
    have c4 := card_union_le (Pl A B U W) ((A ∩ B) ∩ (U ∩ W))
    have c5 : (J ∪ (A ∩ B)).card = J.card + ((A ∩ B) \ J).card := by
      rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
    have e1 : (W ∩ U).card = (U ∩ W).card := by rw [inter_comm]
    have e2' : (A ∩ B) ∩ (W ∩ U) = (A ∩ B) ∩ (U ∩ W) := by rw [inter_comm W U]
    have e3 : Al A B W U = Al A B U W := Al_comm _ _ _ _
    rw [e1, e2', e3] at o2'
    have lw : ((A ∩ B) \ J).card < (Pl A B W U).card := by omega
    have lu : ((A ∩ B) \ J).card < (Pl A B U W).card := by omega
    have mx := cd.max U W su prUW sm
    have meet : ∀ P Q : Finset V, ((A ∩ B) \ J).card < (Pl A B P Q).card →
        ∃ v ∈ J, v ∈ P ∧ v ∉ Q := by
      intro P Q lt
      have : ¬ Pl A B P Q ⊆ (A ∩ B) \ J := fun q => by
        have := card_le_card q; omega
      obtain ⟨v, hv, hv'⟩ := not_subset.1 this
      have p := mem_inter.1 hv
      refine ⟨v, ?_, mem_sdiff.1 p.2⟩
      by_contra q
      exact hv' (mem_sdiff.2 ⟨p.1, q⟩)
    obtain ⟨c, cJ, _, cD⟩ := meet C D (by omega)
    obtain ⟨d, dJ, _, dC⟩ := meet D C (by omega)
    exact ⟨fun q => dC (q dJ), fun q => cD (q cJ)⟩
  -- 7.8
  have domCD := sep_dom s o h c0 dis0 hJ cd.sep cd.small cdsep.1 cdsep.2
  set Z := if (Fset s).Nonempty then Z0 else ∅ with hZ
  have ZZ0 : Z ⊆ Z0 := by rw [hZ]; split <;> simp
  have disZ : Disjoint J Z := dis0.mono_right ZZ0
  have Zsub : Z ⊆ (A ∩ B) \ Lk G k S A B := ZZ0.trans (c0.sub s)
  have ZS : Z ⊆ S' := ZZ0.trans (c0.subS s)
  have Zle : Z.card ≤ (Al B A C D).card := by
    by_cases ne : (Fset s).Nonempty
    swap
    · simp [hZ, ne]
    obtain ⟨p, hp⟩ := ne
    obtain ⟨U', W', hs, _, _, _, l1, l2⟩ := s.sepd ⟨_, (mem_Fset s hp).1⟩
    have mx := cd.max U' W' hs.1 hs.2.1 hs.2.2.1
    have c1 := card_le_card ZZ0
    have c2 := c0.card s
    have d1 := domCD.1
    have d2 := domCD.2
    rw [Pl_comm] at d1 d2
    omega
  have SS' : S' ⊆ S := sdiff_subset.trans h.sep.left
  have sepA : Sep (GA s) S' ((C ∩ S') ∪ Z) ((D ∩ S') ∪ Z) := by
    refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
    · ext v
      have h1 : v ∈ Z → v ∈ S' := fun q => ZS q
      have h2 : v ∈ S' → v ∈ C ∨ v ∈ D := fun q => (cd.sep.mem v).1 (SS' q)
      clear * - h1 h2; simp only [mem_union, mem_inter]; tauto
    · rw [mem_union, not_or] at ha' hb'
      have a1 := mem_inter.1 ((mem_union.1 ha).resolve_right ha'.2)
      have b1 := mem_inter.1 ((mem_union.1 hb).resolve_right hb'.2)
      have aD : a ∉ D := fun q => ha'.1 (mem_inter.2 ⟨q, a1.2⟩)
      have bC : b ∉ C := fun q => hb'.1 (mem_inter.2 ⟨q, b1.2⟩)
      have F : ∀ p ∈ Fset s, (p.1 = a ∨ p.1 = b) → (p.2 = a ∨ p.2 = b) → False := by
        intro p pF e1 e2'
        have zz : Z = Z0 := by rw [hZ, ite_eq_left ⟨p, pF⟩]
        obtain ⟨_, r, _, rcov⟩ := c0
        obtain ⟨v, vZ, vp, _⟩ := rcov p pF
        have : v = a ∨ v = b := by
          rcases vp with q | q <;> rw [q]
          · exact e1
          · exact e2'
        rcases this with q | q
        · exact ha'.2 (zz ▸ q ▸ vZ)
        · exact hb'.2 (zz ▸ q ▸ vZ)
      rcases GA_adj s hab with q | q | q
      · exact cd.sep.2 a a1.1 aD b b1.1 bC q
      · exact F _ q (Or.inl rfl) (Or.inr rfl)
      · exact F _ q (Or.inr rfl) (Or.inl rfl)
  have cardA : (((C ∩ S') ∪ Z) ∩ ((D ∩ S') ∪ Z)).card < k := by
    have sub : ((C ∩ S') ∪ Z) ∩ ((D ∩ S') ∪ Z) ⊆ ((C ∩ D) ∩ A) ∪ Z := by
      intro v hv
      have : v ∈ S' → v ∈ A := fun q => (mem_sdiff.1 q).1
      simp only [mem_inter, mem_union] at hv ⊢; tauto
    have c1 := card_le_card sub
    have c2 := card_union_le ((C ∩ D) ∩ A) Z
    have c4 : ((C ∩ D) ∩ A).card + (Al B A C D).card ≤ (C ∩ D).card := by
      rw [← card_union_of_disjoint]
      · exact card_le_card (union_subset inter_subset_left inter_subset_right)
      · refine disjoint_left.2 fun v a b => ?_
        exact (mem_sdiff.1 (mem_inter.1 b).1).2 (mem_inter.1 a).2
    have := cd.small
    omega
  have noT : ∀ E : Finset V, (∀ a ∈ Tset G k S A B \ E, ∀ b ∈ Tset G k S A B \ E,
        a ∈ s.Y → b ∉ s.Y → ∀ r : V → ℕ, r = r) → ∀ a ∈ Z ∩ (Tset G k S A B \ E),
      ∀ b ∈ (Tset G k S A B \ E) \ Z, a ∈ s.Y ∧ b ∉ s.Y := by
    intro E _ a ha b hb
    have a1 := mem_inter.1 ha
    have b1 := mem_sdiff.1 hb
    have aT := mem_sdiff.1 (mem_sdiff.1 a1.2).1
    have bT := mem_sdiff.1 (mem_sdiff.1 b1.1).1
    have ne : (Fset s).Nonempty := by
      by_contra q
      rw [hZ, ite_eq_right q] at a1
      exact notMem_empty _ a1.1
    have zz : Z = Z0 := by rw [hZ, ite_eq_left ne]
    have aB : a ∉ Lk G k S B A := fun q => aT.2 (mem_union_right _ q)
    have bA : b ∉ Lk G k S A B := fun q => bT.2 (mem_union_left _ q)
    rcases c0.1 with e | e
    · have := a1.1
      rw [zz, e, mem_sdiff] at this
      exact absurd (s.XL this.1) aB
    · have h1 := a1.1
      rw [zz, e, mem_sdiff] at h1
      refine ⟨h1.1, fun q => b1.2 ?_⟩
      rw [zz, e]
      exact mem_sdiff.2 ⟨q, bA⟩
  have ip : ∀ a ∈ Z ∩ (Tset G k S A B \ D), ∀ b ∈ (Tset G k S A B \ D) \ Z, o.p a < o.p b := by
    intro a ha b hb
    have := noT D (fun _ _ _ _ _ _ _ => rfl) a ha b hb
    exact o.p_first a (mem_inter.1 ha).2 b (mem_sdiff.1 hb).1 this.1 this.2
  have iq : ∀ a ∈ Z ∩ (Tset G k S A B \ C), ∀ b ∈ (Tset G k S A B \ C) \ Z, o.q a < o.q b := by
    intro a ha b hb
    have := noT C (fun _ _ _ _ _ _ _ => rfl) a ha b hb
    exact o.q_first a (mem_inter.1 ha).2 b (mem_sdiff.1 hb).1 this.1 this.2
  have back : ∀ R : Finset V, J ⊆ (R ∩ S') ∪ Z → J ⊆ R := by
    intro R q v hv
    rcases mem_union.1 (q hv) with d | d
    · exact (mem_inter.1 d).1
    · exact absurd d (disjoint_left.1 disZ hv)
  rcases half_J s o h cd.sep hJk hJ Zsub ip iq sepA cardA with q | q
  · exact cdsep.1 (back _ q)
  · exact cdsep.2 (back _ q)

/-- 7.9 with the transfer principle 4.0. -/
lemma side_bound (h : Setting G k S A B) (cd : MaxCD G k S A B C D) :
    E2 (GS s o) k (A \ Lk G k S A B)
      ≤ Psi k ((blocks G k S).filter fun K => K ⊆ A \ Lk G k S A B ∧ Clq (GS s o) K)
        + (max ((k:ℤ) - 1 - (A \ Lk G k S A B).card) 0) ^ 2 := by
  have lt : (A \ Lk G k S A B).card < S.card :=
    (card_le_card sdiff_subset).trans_lt (lt_of_proper h.sep h.min.2.1.2)
  refine transfer (G := G) (n := S.card) h.ih lt (fun J hJ hJk => ?_) (fun K hK => ?_)
  · exact exists_block (insep_GS s o h cd hJ hJk) hJk
  · have hB := h.toCex.blockSet hK
    rcases hB.1.2 A B h.sep h.aLt with q | q
    · refine Or.inr ⟨fun v hv => mem_sdiff.2 ⟨q hv, ?_⟩,
        fun a ha b hb hab => G_le_GS s o (hB.2.2 a ha b hb hab)⟩
      exact disjoint_left.1 (block_avoids h hK q) hv
    · refine Or.inl (lt_of_le_of_lt (card_le_card ?_) h.aLt)
      intro v hv
      rw [mem_inter] at hv
      exact mem_inter.2 ⟨(mem_sdiff.1 hv.2).1, q hv.1⟩

/-! ### Section 8: counting -/

lemma image_rank {E : Finset V} {r : V → ℕ} {n : ℕ} (hr : ∀ v ∈ E, 1 ≤ r v ∧ r v ≤ n)
    (inj : Set.InjOn r E) (c : E.card = n) : E.image r = Icc 1 n := by
  refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
    exact mem_Icc.2 (hr v hv)
  · rw [card_image_of_injOn inj, c, Nat.card_Icc]; omega

lemma count_rank {E : Finset V} {r : V → ℕ} {n : ℕ} (inj : Set.InjOn r E)
    (im : E.image r = Icc 1 n) (P : ℕ → Prop) [DecidablePred P] :
    (E.filter fun v => P (r v)).card = ((Icc 1 n).filter P).card := by
  rw [← im, filter_image, card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset _ _)))]

lemma s_imX : s.X.image s.rx = Icc 1 s.X.card := image_rank s.rx_range s.rx_inj rfl

lemma s_imY : s.Y.image s.ry = Icc 1 s.X.card := image_rank s.ry_range s.ry_inj s.Ycard

/-- `y'_A`. -/
def ycount : ℕ := min (s.Y ∩ Lk G k S B A).card (B.card + 1 - k - s.X.card)

/-- `Y'_A`: the last `y'_A` vertices of `Y_A`. -/
def Ylast : Finset V := s.Y.filter fun y => s.X.card - ycount s < s.ry y

def Cset : Finset (V × V) :=
  (s.X ×ˢ s.Y).filter fun p => s.rx p.1 + s.ry p.2 ≤ s.X.card + 1 ∧ p.2 ∉ Ylast s ∧
    p.1 ∉ Lk G k S A B ∧ p.2 ∉ Lk G k S A B

def Pset : Finset (V × V) :=
  (s.X ×ˢ s.Y).filter fun p => p.1 ∈ Lk G k S A B ∨ p.2 ∈ Lk G k S A B

lemma ycount_le : ycount s ≤ s.X.card := by
  unfold ycount
  exact (min_le_left _ _).trans ((card_le_card inter_subset_left).trans s.Ycard.le)

lemma Ylast_card : (Ylast s).card = ycount s := by
  have := ycount_le s
  unfold Ylast
  rw [count_rank s.ry_inj (s_imY s) (fun j => s.X.card - ycount s < j)]
  have : (Icc 1 s.X.card).filter (fun j => s.X.card - ycount s < j)
      = Ioc (s.X.card - ycount s) s.X.card := by
    ext j; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [this, Nat.card_Ioc]; omega

lemma Ylast_sub : Ylast s ⊆ s.Y ∩ Lk G k S B A := by
  intro v hv
  obtain ⟨vY, lt⟩ := mem_filter.1 hv
  refine mem_inter.2 ⟨vY, ?_⟩
  by_contra nl
  have sub : s.Y ∩ Lk G k S B A ⊆ s.Y.filter (fun w => s.ry v < s.ry w) := by
    intro w hw
    rw [mem_inter] at hw
    exact mem_filter.2 ⟨hw.1, s.ry_first v vY w hw.1 nl hw.2⟩
  have c := card_le_card sub
  rw [count_rank s.ry_inj (s_imY s) (fun j => s.ry v < j)] at c
  have : (Icc 1 s.X.card).filter (fun j => s.ry v < j) = Ioc (s.ry v) s.X.card := by
    ext j; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [this, Nat.card_Ioc] at c
  have : ycount s ≤ (s.Y ∩ Lk G k S B A).card := min_le_left _ _
  have := (s.ry_range v vY).2
  omega

lemma sum_down (x m : ℕ) (hm : m ≤ x) :
    2 * ∑ j ∈ Icc 1 m, ((x:ℤ) + 1 - j) = (m:ℤ) * (2 * x + 1 - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih (by omega)]
    push_cast; ring

/-- 8.1. -/
lemma count_C (t : Side G k S B A) :
    (s.X.card : ℤ) ^ 2 + ((s.Y ∩ t.X).card : ℤ) ^ 2
      + ((s.X ∩ t.X).card : ℤ) * (s.Y ∩ t.Y).card
      ≤ 2 * (Cset s).card + 2 * (Pset s).card + (ycount s : ℤ) ^ 2 := by
  set x := s.X.card with hx
  set y' := ycount s with hy
  have yx : y' ≤ x := ycount_le s
  set m := x - y' with hm
  set T := (s.X ×ˢ s.Y).filter (fun p => s.rx p.1 + s.ry p.2 ≤ x + 1 ∧ s.ry p.2 ≤ m) with hT
  have memT : ∀ p, p ∈ T ↔ (p.1 ∈ s.X ∧ p.2 ∈ s.Y) ∧ s.rx p.1 + s.ry p.2 ≤ x + 1 ∧
      s.ry p.2 ≤ m := fun p => by rw [hT, mem_filter, mem_product]
  have Tcard : 2 * (T.card : ℤ) = (m:ℤ) * (2 * x + 1 - m) := by
    have h1 : T.card = ∑ b ∈ s.Y, if s.ry b ≤ m then x + 1 - s.ry b else 0 := by
      rw [hT, card_filter, sum_product_right]
      refine sum_congr rfl fun b hb => ?_
      have r := s.ry_range b hb
      rw [← card_filter]
      split
      · rename_i le
        have : s.X.filter (fun a => s.rx a + s.ry b ≤ x + 1 ∧ s.ry b ≤ m)
            = s.X.filter (fun a => s.rx a ≤ x + 1 - s.ry b) :=
          filter_congr fun a _ => by omega
        rw [this, count_rank s.rx_inj (s_imX s) (fun j => j ≤ x + 1 - s.ry b)]
        have : (Icc 1 s.X.card).filter (fun j => j ≤ x + 1 - s.ry b) = Icc 1 (x + 1 - s.ry b) := by
          ext j; simp only [mem_filter, mem_Icc]; omega
        rw [this, Nat.card_Icc]; omega
      · rename_i le
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun a _ c => le c.2
    have h2 : (∑ b ∈ s.Y, if s.ry b ≤ m then x + 1 - s.ry b else 0)
        = ∑ j ∈ Icc 1 m, (x + 1 - j) := by
      rw [← sum_image (f := fun j => if j ≤ m then x + 1 - j else 0) s.ry_inj, s_imY, ← hx,
        ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [mem_filter, mem_Icc]; omega
    rw [h1, h2, ← sum_down x m (by omega), Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    omega
  -- `C = T \ P`
  have CT : Cset s = T \ Pset s := by
    ext p
    unfold Cset Pset Ylast
    simp only [mem_sdiff, mem_filter, mem_product, memT, ← hx, ← hy, ← hm]
    constructor
    · rintro ⟨⟨a, b⟩, c, d, e, f⟩
      refine ⟨⟨⟨a, b⟩, c, ?_⟩, fun q => ?_⟩
      · by_contra q; exact d ⟨b, by omega⟩
      · exact q.2.elim e f
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, q⟩
      refine ⟨⟨a, b⟩, c, fun r => by omega, fun r => q ⟨⟨a, b⟩, Or.inl r⟩,
        fun r => q ⟨⟨a, b⟩, Or.inr r⟩⟩
  have c1 := card_sdiff_add_card_inter T (Pset s)
  have c2 := card_sdiff_add_card_inter (Pset s) T
  rw [← CT] at c1
  rw [inter_comm] at c2
  -- the maps `σ : X → Y`, `τ : Y → X` reversing positions
  have exσ : ∀ a ∈ s.X, ∃ b ∈ s.Y, s.ry b = x + 1 - s.rx a := by
    intro a ha
    have r := s.rx_range a ha
    have : x + 1 - s.rx a ∈ s.Y.image s.ry := by rw [s_imY, ← hx, mem_Icc]; omega
    exact mem_image.1 this
  have exτ : ∀ b ∈ s.Y, ∃ a ∈ s.X, s.rx a = x + 1 - s.ry b := by
    intro b hb
    have r := s.ry_range b hb
    have : x + 1 - s.ry b ∈ s.X.image s.rx := by rw [s_imX, ← hx, mem_Icc]; omega
    exact mem_image.1 this
  choose! σ σm σr using exσ
  choose! τ τm τr using exτ
  have τσ : ∀ a ∈ s.X, τ (σ a) = a := by
    intro a ha
    refine s.rx_inj (τm _ (σm a ha)) ha ?_
    rw [τr _ (σm a ha), σr a ha]
    have := s.rx_range a ha
    omega
  have στ : ∀ b ∈ s.Y, σ (τ b) = b := by
    intro b hb
    refine s.ry_inj (σm _ (τm b hb)) hb ?_
    rw [σr _ (τm b hb), τr b hb]
    have := s.ry_range b hb
    omega
  set R := (s.X ×ˢ s.Y).filter (fun p => σ p.1 ∈ t.X ∧ p.2 ∈ t.X) with hR
  set Q := (s.X ∩ t.X) ×ˢ (s.Y ∩ t.Y) with hQ
  have Rc : R.card = (s.Y ∩ t.X).card * (s.Y ∩ t.X).card := by
    have e : R = (s.X.filter fun a => σ a ∈ t.X) ×ˢ (s.Y ∩ t.X) := by
      rw [hR, ← filter_mem_eq_inter]
      exact filter_product (fun a => σ a ∈ t.X) (fun b => b ∈ t.X)
    have c : (s.X.filter fun a => σ a ∈ t.X).card = (s.Y ∩ t.X).card := by
      refine card_nbij' σ τ (fun a ha => ?_) (fun b hb => ?_) (fun a ha => ?_) (fun b hb => ?_)
      · have := mem_filter.1 ha
        exact mem_inter.2 ⟨σm _ this.1, this.2⟩
      · have := mem_inter.1 hb
        exact mem_filter.2 ⟨τm _ this.1, by rw [στ _ this.1]; exact this.2⟩
      · exact τσ _ (mem_filter.1 ha).1
      · exact στ _ (mem_inter.1 hb).1
    rw [e, card_product, c]
  have dis : Disjoint R Q := by
    refine disjoint_left.2 fun p a b => ?_
    have a' := (mem_filter.1 a).2.2
    have b' := (mem_inter.1 (mem_product.1 b).2).2
    exact disjoint_left.1 t.disj a' b'
  set U := R ∪ Q with hU
  have Usub : U ⊆ s.X ×ˢ s.Y := by
    refine union_subset (filter_subset _ _) fun p hp => ?_
    rw [hQ, mem_product, mem_inter, mem_inter] at hp
    exact mem_product.2 ⟨hp.1.1, hp.2.1⟩
  have tXL : t.X ⊆ Lk G k S A B := t.XL
  have UP : U ⊆ Pset s := by
    intro p hp
    refine mem_filter.2 ⟨Usub hp, ?_⟩
    rcases mem_union.1 hp with q | q
    · exact Or.inr (tXL (mem_filter.1 q).2.2)
    · exact Or.inl (tXL (mem_inter.1 (mem_product.1 q).1).2)
  have b1 : (U \ T).card ≤ (Pset s \ T).card := card_le_card (sdiff_subset_sdiff UP (Subset.refl _))
  set Ueq := (U ∩ T).filter (fun p => s.rx p.1 + s.ry p.2 = x + 1) with hUeq
  set Ulo := (U ∩ T).filter (fun p => ¬ s.rx p.1 + s.ry p.2 = x + 1) with hUlo
  have b2 : Ueq.card ≤ m := by
    have inj : Set.InjOn (fun p : V × V => s.ry p.2) Ueq := by
      intro p hp q hq e
      have p1 := mem_filter.1 hp
      have q1 := mem_filter.1 hq
      have pm := mem_product.1 (Usub (mem_inter.1 p1.1).1)
      have qm := mem_product.1 (Usub (mem_inter.1 q1.1).1)
      have e' : p.2 = q.2 := s.ry_inj pm.2 qm.2 e
      have : s.rx p.1 = s.rx q.1 := by
        have := p1.2
        have := q1.2
        have : s.ry p.2 = s.ry q.2 := e
        omega
      exact Prod.ext (s.rx_inj pm.1 qm.1 this) e'
    have : Ueq.card ≤ (Icc 1 m).card := by
      refine card_le_card_of_injOn _ (fun p hp => ?_) inj
      have p1 := mem_filter.1 hp
      have pT := (memT p).1 (mem_inter.1 p1.1).2
      exact mem_Icc.2 ⟨(s.ry_range _ pT.1.2).1, pT.2.2⟩
    simpa using this
  have b3 : Ulo.card ≤ (Pset s \ T).card := by
    refine card_le_card_of_injOn (fun p => (τ p.2, σ p.1)) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · have p1 := mem_filter.1 hp
      have pU := (mem_inter.1 p1.1).1
      have pT := (memT p).1 (mem_inter.1 p1.1).2
      have a := pT.1.1
      have b := pT.1.2
      have ra := s.rx_range _ a
      have rb := s.ry_range _ b
      have lo : s.rx p.1 + s.ry p.2 ≤ x := by have := pT.2.1; have := p1.2; omega
      have r1 := τr _ b
      have r2 := σr _ a
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨τm _ b, σm _ a⟩, ?_⟩, fun c => ?_⟩
      · rcases mem_union.1 pU with q | q
        · exact Or.inr (tXL (mem_filter.1 q).2.1)
        · have aL := tXL (mem_inter.1 (mem_product.1 q).1).2
          refine Or.inl (by_contra fun nl => ?_)
          have := s.rx_last (τ p.2) (τm _ b) p.1 a nl aL
          omega
      · have c' := ((memT _).1 c).2.1
        dsimp only at c'
        omega
    · have pm := mem_product.1 (Usub (mem_inter.1 (mem_filter.1 hp).1).1)
      have qm := mem_product.1 (Usub (mem_inter.1 (mem_filter.1 hq).1).1)
      simp only [Prod.mk.injEq] at e
      refine Prod.ext ?_ ?_
      · rw [← τσ _ pm.1, ← τσ _ qm.1, e.2]
      · rw [← στ _ pm.2, ← στ _ qm.2, e.1]
  have split : U.card = (U \ T).card + Ueq.card + Ulo.card := by
    have := card_sdiff_add_card_inter U T
    have := card_filter_add_card_filter_not (s := U ∩ T) (fun p => s.rx p.1 + s.ry p.2 = x + 1)
    rw [← hUeq, ← hUlo] at this
    omega
  have Uc : U.card = R.card + Q.card := card_union_of_disjoint dis
  have Qc : Q.card = (s.X ∩ t.X).card * (s.Y ∩ t.Y).card := card_product _ _
  have key : R.card + Q.card ≤ 2 * (Pset s \ T).card + m := by omega
  rw [Rc, Qc] at key
  have keyZ : ((s.Y ∩ t.X).card : ℤ) * (s.Y ∩ t.X).card
      + ((s.X ∩ t.X).card : ℤ) * (s.Y ∩ t.Y).card ≤ 2 * (Pset s \ T).card + m := by
    exact_mod_cast key
  have mz : (m:ℤ) = x - y' := by omega
  have c1z : ((Cset s).card : ℤ) + ((T ∩ Pset s).card : ℤ) = T.card := by exact_mod_cast c1
  have c2z : ((Pset s \ T).card : ℤ) + ((T ∩ Pset s).card : ℤ) = (Pset s).card := by
    exact_mod_cast c2
  rw [mz] at Tcard keyZ
  nlinarith

/-- Non-adjacent ordered pairs of distinct vertices of `Z`. -/
def NE (G : SimpleGraph V) (Z : Finset V) : Finset (V × V) :=
  (Z ×ˢ Z).filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2

lemma mem_NE {Z : Finset V} {p : V × V} :
    p ∈ NE G Z ↔ p.1 ∈ Z ∧ p.2 ∈ Z ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 := by
  rw [NE, mem_filter, mem_product, and_assoc]

lemma NE_card (Z : Finset V) : ((NE G Z).card : ℤ) + e2 G Z Z = (Z.card:ℤ) * ((Z.card:ℤ) - 1) := by
  have h1 := e2_clq (G := cl Z) (A := Z) (fun a ha b hb hab => ⟨hab, ha, hb⟩)
  have h2 : e2 (cl Z) Z Z = (NE G Z).card + e2 G Z Z := by
    rw [e2_card, e2_card]
    norm_cast
    rw [← card_union_of_disjoint]
    · congr 1
      ext p
      simp only [mem_union, mem_filter, mem_NE, mem_product, cl_adj]
      constructor
      · rintro ⟨⟨a, b⟩, ne, _⟩
        by_cases g : G.Adj p.1 p.2
        · exact Or.inr ⟨⟨a, b⟩, g⟩
        · exact Or.inl ⟨a, b, ne, g⟩
      · rintro (⟨a, b, ne, _⟩ | ⟨⟨a, b⟩, g⟩)
        · exact ⟨⟨a, b⟩, ne, a, b⟩
        · exact ⟨⟨a, b⟩, g.ne, a, b⟩
    · exact disjoint_left.2 fun p a b => (mem_NE.1 a).2.2.2 (mem_filter.1 b).2
  omega

/-- `M_B`: non-adjacent pairs of `A ∩ B` meeting `L`. -/
def Mset (G : SimpleGraph V) (I L : Finset V) : Finset (V × V) :=
  (NE G I).filter fun p => p.1 ∈ L ∨ p.2 ∈ L

/-- 8.3. -/
lemma count_F (h : Setting G k S A B) :
    ((Cset s).card : ℤ) + ∑ v ∈ Lk G k S B A, (((B \ A).filter (G.Adj v)).card : ℤ)
      ≤ (Fset s).card + ((k:ℤ) - 1 - (A ∩ B).card + s.X.card) * (Lk G k S B A).card
        + (ycount s : ℤ) * (Lk G k S B A \ (s.X ∪ Ylast s)).card := by
  set L := Lk G k S B A with hL
  set d : V → ℤ := fun v => (((B \ A).filter (G.Adj v)).card : ℤ) with hd
  set hh := (k:ℤ) - 1 - (A ∩ B).card + s.X.card with hhh
  set y' := ycount s with hy
  set Y1 := s.Y \ Ylast s with hY1
  set E := Y1 ∩ L with hE
  have Lh : (s.Lam.card : ℤ) ≤ hh := by
    have := s.bound
    have := h.hk
    omega
  have dL : ∀ v ∈ L, d v ≤ s.Lam.card := fun v hv => by
    simp only [hd]; exact_mod_cast s.nbrL v hv
  have wLam : ∀ y ∈ Y1, s.w y ∈ s.Lam := by
    intro y hy1
    obtain ⟨yY, yl⟩ := mem_sdiff.1 hy1
    by_contra nl
    have x0 : 0 < s.X.card := by
      rw [← s.Ycard]; exact card_pos.2 ⟨y, yY⟩
    have e5 := s.eq5 x0
    have inL : ∀ z ∈ s.Y, s.w z ∉ s.Lam → z ∈ L := fun z zY q => by
      by_contra c; exact q (s.wout z zY c)
    set F := s.Y.filter (fun z => s.w z ∉ s.Lam) with hF
    have F1 : F ⊆ s.Y ∩ L := fun z hz => by
      have := mem_filter.1 hz
      exact mem_inter.2 ⟨this.1, inL z this.1 this.2⟩
    have F2 : F.card ≤ ((B \ A) \ s.Lam).card := by
      refine card_le_card_of_injOn s.w (fun z hz => ?_) (s.winj.mono (coe_subset.2 (filter_subset _ _)))
      have := mem_filter.1 hz
      exact mem_sdiff.2 ⟨s.wmem z this.1, this.2⟩
    have F3 : F.card ≤ y' := by
      rw [hy]
      refine le_min (card_le_card F1) ?_
      have c1 := card_sdiff_add_card_eq_card s.Lsub
      have c2 := card_sdiff_add_card_inter B A
      rw [inter_comm] at c2
      omega
    have F4 : insert y (s.Y.filter fun z => s.ry y < s.ry z) ⊆ F := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_filter.2 ⟨yY, nl⟩
      · have := mem_filter.1 hz
        refine mem_filter.2 ⟨this.1, fun q => ?_⟩
        have := s.ry_last z this.1 y yY q nl
        omega
    have F5 := card_le_card F4
    rw [card_insert_of_notMem (by simp),
      count_rank s.ry_inj (s_imY s) (fun j => s.ry y < j)] at F5
    have : (Icc 1 s.X.card).filter (fun j => s.ry y < j) = Ioc (s.ry y) s.X.card := by
      ext j; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    rw [this, Nat.card_Ioc] at F5
    have r := s.ry_range y yY
    exact yl (mem_filter.2 ⟨yY, by rw [← hy]; omega⟩)
  set N1 := (s.X ×ˢ Y1).filter (fun p => ¬ G.Adj p.1 (s.w p.2)) with hN1
  set N2 := (s.X ×ˢ E).filter (fun p => ¬ G.Adj p.2 (s.u p.1)) with hN2
  have cover : Cset s ⊆ Fset s ∪ N1 ∪ N2 := by
    intro p hp
    obtain ⟨pm, le, yl, xl, yl'⟩ := mem_filter.1 hp
    have pm' := mem_product.1 pm
    have y1 : p.2 ∈ Y1 := mem_sdiff.2 ⟨pm'.2, yl⟩
    by_cases a : G.Adj p.1 (s.w p.2)
    swap
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.2 ⟨mem_product.2 ⟨pm'.1, y1⟩, a⟩))
    by_cases b : p.2 ∈ L → G.Adj p.2 (s.u p.1)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨pm, a, b, le, xl, yl'⟩))
    · rw [Classical.not_imp] at b
      exact mem_union_right _ (mem_filter.2 ⟨mem_product.2 ⟨pm'.1, mem_inter.2 ⟨y1, b.1⟩⟩, b.2⟩)
  -- a set of representatives in `Λ` with few non-neighbours
  have miss : ∀ (E' : Finset V) (r : V → V) (v : V), Set.InjOn r E' → (∀ z ∈ E', r z ∈ s.Lam) →
      (E'.filter fun z => ¬ G.Adj v (r z)).card + (s.Lam.filter (G.Adj v)).card ≤ s.Lam.card := by
    intro E' r v ri rm
    have c1 : (E'.filter fun z => ¬ G.Adj v (r z)).card ≤ (s.Lam.filter fun n => ¬ G.Adj v n).card :=
      card_le_card_of_injOn r (fun z hz => by
        have := mem_filter.1 hz
        exact mem_filter.2 ⟨rm z this.1, this.2⟩) (ri.mono (coe_subset.2 (filter_subset _ _)))
    have c2 := card_filter_add_card_filter_not (s := s.Lam) (G.Adj v)
    omega
  have n1 : (N1.card : ℤ) ≤ ∑ v ∈ s.X, (hh - d v) := by
    have e : N1.card = ∑ a ∈ s.X, (Y1.filter fun b => ¬ G.Adj a (s.w b)).card := by
      rw [hN1, card_filter, sum_product]
      exact sum_congr rfl fun a _ => (card_filter _ _).symm
    rw [e, Nat.cast_sum]
    refine sum_le_sum fun a ha => ?_
    have m := miss Y1 s.w a (s.winj.mono (coe_subset.2 sdiff_subset)) wLam
    have : (B \ A).filter (G.Adj a) ⊆ s.Lam.filter (G.Adj a) := fun n hn => by
      have := mem_filter.1 hn
      exact mem_filter.2 ⟨s.nbrX a ha n this.1 this.2, this.2⟩
    have := card_le_card this
    simp only [hd]
    omega
  have n2 : (N2.card : ℤ) ≤ ∑ v ∈ E, (hh - d v + y') := by
    have e : N2.card = ∑ b ∈ E, (s.X.filter fun a => ¬ G.Adj b (s.u a)).card := by
      rw [hN2, card_filter, sum_product_right]
      exact sum_congr rfl fun b _ => (card_filter _ _).symm
    rw [e, Nat.cast_sum]
    refine sum_le_sum fun b hb => ?_
    have m := miss s.X s.u b s.uinj (fun a ha => (s.umem a ha).1)
    have bE := mem_inter.1 hb
    have b1 := mem_sdiff.1 bE.1
    have x0 : 0 < s.X.card := by
      rw [← s.Ycard]; exact card_pos.2 ⟨b, b1.1⟩
    have e5 := s.eq5 x0
    have lt : y' < (s.Y ∩ L).card := by
      have : insert b (Ylast s) ⊆ s.Y ∩ L := by
        refine insert_subset (mem_inter.2 ⟨b1.1, bE.2⟩) (Ylast_sub s)
      have := card_le_card this
      rw [card_insert_of_notMem b1.2, Ylast_card, ← hy] at this
      omega
    have yv : y' = B.card + 1 - k - s.X.card := by
      have : y' = min (s.Y ∩ L).card (B.card + 1 - k - s.X.card) := hy
      omega
    have nb : ((B \ A).filter (G.Adj b)).card
        ≤ (s.Lam.filter (G.Adj b)).card + ((B \ A) \ s.Lam).card := by
      refine (card_le_card fun n hn => ?_).trans (card_union_le _ _)
      have := mem_filter.1 hn
      by_cases q : n ∈ s.Lam
      · exact mem_union_left _ (mem_filter.2 ⟨q, this.2⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨this.1, q⟩)
    have c1 := card_sdiff_add_card_eq_card s.Lsub
    have c2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at c2
    have : k ≤ B.card := h.toCex.side_card h.sep.symm h.min.2.1.2
    simp only [hd]
    have := h.hk
    omega
  have XL : s.X ⊆ L := s.XL
  have disj : Disjoint s.X E := by
    refine disjoint_left.2 fun v a b => ?_
    exact disjoint_left.1 s.disj a (mem_sdiff.1 (mem_inter.1 b).1).1
  have sub : ∑ v ∈ s.X, (hh - d v) + ∑ v ∈ E, (hh - d v) ≤ ∑ v ∈ L, (hh - d v) := by
    rw [← sum_union disj]
    refine sum_le_sum_of_subset_of_nonneg (union_subset XL inter_subset_right) fun v hv _ => ?_
    have := dL v hv
    omega
  have Er : E.card ≤ (L \ (s.X ∪ Ylast s)).card := by
    refine card_le_card fun v hv => ?_
    have v1 := mem_inter.1 hv
    have v2 := mem_sdiff.1 v1.1
    refine mem_sdiff.2 ⟨v1.2, fun q => ?_⟩
    rcases mem_union.1 q with q | q
    · exact disjoint_left.1 s.disj q v2.1
    · exact v2.2 q
  have c1 := card_le_card cover
  have c2 := card_union_le (Fset s ∪ N1) N2
  have c3 := card_union_le (Fset s) N1
  have c4 : ((Cset s).card : ℤ) ≤ (Fset s).card + N1.card + N2.card := by
    have : (Cset s).card ≤ (Fset s).card + N1.card + N2.card := by omega
    exact_mod_cast this
  have s2 : ∑ v ∈ E, (hh - d v + y') = ∑ v ∈ E, (hh - d v) + (y':ℤ) * E.card := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]
  have s3 : (y':ℤ) * E.card ≤ (y':ℤ) * (L \ (s.X ∪ Ylast s)).card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Er) (Int.natCast_nonneg _)
  have s4 : ∑ v ∈ L, (hh - d v) = hh * L.card - ∑ v ∈ L, d v := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]
  simp only [hd] at n1 n2 sub s2 s4 ⊢
  omega

/-- The estimate of one side in 8.4. -/
lemma one_side (h : Setting G k S A B) :
    E2 G k B + (Mset G (A ∩ B) (Lk G k S B A)).card
      + (max ((k:ℤ) - 1 - (B \ Lk G k S B A).card) 0) ^ 2
      + 2 * (Cset s).card - (s.X.card : ℤ) ^ 2 + (ycount s : ℤ) ^ 2
      ≤ E2 G k (B \ Lk G k S B A) + 2 * (Fset s).card := by
  have F := count_F s h
  set L := Lk G k S B A with hL
  set I' := A ∩ B with hI
  have LI : L ⊆ I' := Lk_sub'
  set r := (L \ (s.X ∪ Ylast s)).card with hr
  have XL : s.X ⊆ L := s.XL
  have Yl := Ylast_sub s
  have Lc : L.card = s.X.card + ycount s + r := by
    have d : Disjoint s.X (Ylast s) := disjoint_left.2 fun v a b =>
      disjoint_left.1 s.disj a (mem_filter.1 b).1
    have sub : s.X ∪ Ylast s ⊆ L := union_subset XL (Yl.trans inter_subset_right)
    have := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint d, Ylast_card, ← hr] at this
    omega
  have LB : L ⊆ B := LI.trans inter_subset_right
  have Bsplit : e2 G B B = e2 G (B \ L) (B \ L) + e2 G L L + 2 * e2 G L (B \ L) := by
    have h1 : e2 G B B = e2 G (L ∪ (B \ L)) (L ∪ (B \ L)) := by rw [union_sdiff_of_subset LB]
    rw [h1, e2_union_self G disjoint_sdiff]; ring
  have out : e2 G L (B \ L) = e2 G L (B \ A) + e2 G L (I' \ L) := by
    have u : B \ L = (B \ A) ∪ (I' \ L) := by
      ext v
      have : v ∈ L → v ∈ A ∧ v ∈ B := fun q => mem_inter.1 (LI q)
      simp only [mem_union, mem_sdiff, hI, mem_inter]; tauto
    have d : Disjoint (B \ A) (I' \ L) := disjoint_left.2 fun v a b =>
      (mem_sdiff.1 a).2 (mem_inter.1 (mem_sdiff.1 b).1).1
    rw [u, e2_union_right G d]
  have eB : e2 G L (B \ A) = ∑ v ∈ L, (((B \ A).filter (G.Adj v)).card : ℤ) := by
    unfold e2
    refine sum_congr rfl fun v _ => ?_
    rw [card_filter]; push_cast; rfl
  have Isplit : e2 G I' I' = e2 G (I' \ L) (I' \ L) + e2 G L L + 2 * e2 G L (I' \ L) := by
    have h1 : e2 G I' I' = e2 G (L ∪ (I' \ L)) (L ∪ (I' \ L)) := by rw [union_sdiff_of_subset LI]
    rw [h1, e2_union_self G disjoint_sdiff]; ring
  have Msplit : ((Mset G I' L).card : ℤ) + (NE G (I' \ L)).card = (NE G I').card := by
    have e : NE G (I' \ L) = (NE G I').filter (fun p => ¬ (p.1 ∈ L ∨ p.2 ∈ L)) := by
      ext p
      simp only [mem_filter, mem_NE, mem_sdiff, not_or]; tauto
    rw [e]
    exact_mod_cast card_filter_add_card_filter_not (s := NE G I') (fun p => p.1 ∈ L ∨ p.2 ∈ L)
  have n1 := NE_card (G := G) I'
  have n2 := NE_card (G := G) (I' \ L)
  have c1 : ((I' \ L).card : ℤ) = I'.card - L.card := by
    have := card_sdiff_add_card_eq_card LI
    omega
  have c2 : ((B \ L).card : ℤ) = B.card - L.card := by
    have := card_sdiff_add_card_eq_card LB
    omega
  rw [c1] at n2
  have rsq : (max ((k:ℤ) - 1 - (B \ L).card) 0) ^ 2 ≤ (r:ℤ) ^ 2 := by
    have : ycount s ≤ B.card + 1 - k - s.X.card := min_le_right _ _
    have : k ≤ B.card := h.toCex.side_card h.sep.symm h.min.2.1.2
    have := h.hk
    have le : max ((k:ℤ) - 1 - (B \ L).card) 0 ≤ r := by
      refine max_le ?_ (Int.natCast_nonneg _)
      have x0 : s.X.card = 0 ∨ 0 < s.X.card := Nat.eq_zero_or_pos _
      have : s.X.card ≤ B.card + 1 - k := by
        rcases x0 with q | q
        · omega
        · have e5 := s.eq5 q
          have c3 := card_le_card s.Lsub
          have c4 := card_sdiff_add_card_inter B A
          rw [inter_comm, ← hI] at c4
          rw [← hI] at e5
          omega
      omega
    exact pow_le_pow_left₀ (le_max_right _ _) le 2
  have LcZ : (L.card : ℤ) = s.X.card + ycount s + r := by exact_mod_cast Lc
  unfold E2
  rw [c2, Bsplit, out, eB]
  rw [c2, LcZ] at rsq
  rw [LcZ] at F n2 ⊢
  have key : e2 G I' I' = (I'.card:ℤ) * ((I'.card:ℤ) - 1) - (NE G I').card := by omega
  nlinarith

/-- `8.5`: the edges added inside `T` on one side. -/
lemma new_edges (h : Setting G k S A B) :
    e2 (GA s) (A \ Lk G k S A B) (A \ Lk G k S A B)
      + ((NE G (Tset G k S A B)).filter fun p => (GS s o).Adj p.1 p.2).card
      ≤ e2 (GS s o) (A \ Lk G k S A B) (A \ Lk G k S A B) := by
  set S' := A \ Lk G k S A B with hS'
  have TS : Tset G k S A B ⊆ S' := by
    intro v hv
    have := mem_sdiff.1 hv
    exact mem_sdiff.2 ⟨(mem_inter.1 this.1).1, fun q => this.2 (mem_union_left _ q)⟩
  rw [e2_card, e2_card]
  norm_cast
  rw [← card_union_of_disjoint]
  · refine card_le_card (union_subset (fun p hp => ?_) (fun p hp => ?_))
    · have := mem_filter.1 hp
      exact mem_filter.2 ⟨this.1, GA_le_GS s o this.2⟩
    · have q := mem_filter.1 hp
      have q' := mem_NE.1 q.1
      exact mem_filter.2 ⟨mem_product.2 ⟨TS q'.1, TS q'.2.1⟩, q.2⟩
  · refine disjoint_left.2 fun p a b => ?_
    have a' := (mem_filter.1 a).2
    have b' := mem_NE.1 (mem_filter.1 b).1
    have nT : ∀ v ∈ Tset G k S A B, v ∉ s.X := fun v hv q =>
      (mem_sdiff.1 hv).2 (mem_union_right _ (s.XL q))
    rcases GA_adj s a' with q | q | q
    · exact b'.2.2.2 q
    · exact nT _ b'.1 (mem_Fset s q).1
    · exact nT _ b'.2.1 (mem_Fset s q).1

lemma Tset_comm : Tset G k S B A = Tset G k S A B := by
  unfold Tset; rw [inter_comm B A, union_comm]

/-- 8.5. -/
lemma count_T (h : Setting G k S A B) (cd : MaxCD G k S A B C D) (t : Side G k S B A)
    (o' : Ord t C D) :
    (NE G (Tset G k S A B)).card
      ≤ ((NE G (Tset G k S A B)).filter fun p => (GS s o).Adj p.1 p.2).card
        + ((NE G (Tset G k S A B)).filter fun p => (GS t o').Adj p.1 p.2).card := by
  set T := Tset G k S A B with hT
  have T' : Tset G k S B A = T := Tset_comm
  set TD := T \ D with hTD
  set TC := T \ C with hTC
  set RA := Rset G k S A B C D with hRA
  set RB := Rset G k S B A C D with hRB
  have TCD : ∀ v ∈ T, v ∈ C ∨ v ∈ D := fun v hv =>
    (cd.sep.mem v).1 (h.sep.left (mem_inter.1 (mem_sdiff.1 hv).1).1)
  have size : TD.card + TC.card + RA.card + RB.card ≤ (A ∩ B).card + (C ∩ D).card := by
    zify
    simp only [card_ind, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have LA : v ∈ Lk G k S A B → v ∈ A ∧ v ∈ B := fun q => mem_inter.1 (Lk_sub q)
    have LB : v ∈ Lk G k S B A → v ∈ A ∧ v ∈ B := fun q => mem_inter.1 (Lk_sub' q)
    have vT : v ∈ T ↔ (v ∈ A ∧ v ∈ B) ∧ v ∉ Lk G k S A B ∧ v ∉ Lk G k S B A := by
      rw [hT, Tset, mem_sdiff, mem_union, not_or, mem_inter]
    have vC := TCD v
    have m1 : v ∈ TD ↔ v ∈ T ∧ v ∉ D := by rw [hTD, mem_sdiff]
    have m2 : v ∈ TC ↔ v ∈ T ∧ v ∉ C := by rw [hTC, mem_sdiff]
    have m3 : v ∈ RA ↔ (v ∈ A ∧ v ∉ Lk G k S A B) ∧ ((v ∈ C ∧ v ∈ D) ∨ v ∈ Lk G k S B A) := by
      rw [hRA, Rset, mem_inter, mem_sdiff, mem_union, mem_inter]
    have m4 : v ∈ RB ↔ (v ∈ B ∧ v ∉ Lk G k S B A) ∧ ((v ∈ C ∧ v ∈ D) ∨ v ∈ Lk G k S A B) := by
      rw [hRB, Rset, mem_inter, mem_sdiff, mem_union, mem_inter]
    simp only [m1, m2, m3, m4, vT, mem_inter] at vC ⊢
    by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> by_cases c : v ∈ C <;> by_cases d : v ∈ D <;>
      by_cases e : v ∈ Lk G k S A B <;> by_cases f : v ∈ Lk G k S B A <;>
      simp [a, b, c, d, e, f] at LA LB vC ⊢
  have size' : TD.card + TC.card + RA.card + RB.card + 3 ≤ 2 * k := by
    have := h.small
    have := cd.small
    have := h.hk
    omega
  set KA := (TD ×ˢ TC).filter (fun p => o.p p.1 + o.q p.2 ≤ k - 1 - RA.card) with hKA
  set KB := (TD ×ˢ TC).filter (fun p => o'.p p.1 + o'.q p.2 ≤ k - 1 - RB.card) with hKB
  have prod : TD.card * TC.card ≤ KA.card + KB.card := by
    have pr : ∀ a ∈ TD, 1 ≤ o.p a ∧ o.p a ≤ TD.card := by
      intro a ha; rw [hTD, hT]; exact o.p_range a (hT ▸ hTD ▸ ha)
    have qr : ∀ a ∈ TC, 1 ≤ o.q a ∧ o.q a ≤ TC.card := by
      intro a ha; rw [hTC, hT]; exact o.q_range a (hT ▸ hTC ▸ ha)
    have pr' : ∀ a ∈ TD, 1 ≤ o'.p a ∧ o'.p a ≤ TD.card := by
      intro a ha
      have := o'.p_range a (by rw [T']; exact ha)
      rwa [T'] at this
    have qr' : ∀ a ∈ TC, 1 ≤ o'.q a ∧ o'.q a ≤ TC.card := by
      intro a ha
      have := o'.q_range a (by rw [T']; exact ha)
      rwa [T'] at this
    have pi : Set.InjOn o.p TD := by rw [hTD, hT]; exact o.p_inj
    have qi : Set.InjOn o.q TC := by rw [hTC, hT]; exact o.q_inj
    have pi' : Set.InjOn o'.p TD := by have := o'.p_inj; rwa [T'] at this
    have qi' : Set.InjOn o'.q TC := by have := o'.q_inj; rwa [T'] at this
    have imp := image_rank pr' pi' rfl
    have imq := image_rank qr' qi' rfl
    have exσ : ∀ a ∈ TD, ∃ b ∈ TD, o'.p b = TD.card + 1 - o.p a := by
      intro a ha
      have := pr a ha
      have : TD.card + 1 - o.p a ∈ TD.image o'.p := by rw [imp, mem_Icc]; omega
      exact mem_image.1 this
    have exτ : ∀ a ∈ TC, ∃ b ∈ TC, o'.q b = TC.card + 1 - o.q a := by
      intro a ha
      have := qr a ha
      have : TC.card + 1 - o.q a ∈ TC.image o'.q := by rw [imq, mem_Icc]; omega
      exact mem_image.1 this
    choose! σ σm σr using exσ
    choose! τ τm τr using exτ
    have inj : ((TD ×ˢ TC) \ KA).card ≤ KB.card := by
      refine card_le_card_of_injOn (fun p => (σ p.1, τ p.2)) (fun p hp => ?_) (fun p hp q hq e => ?_)
      · have p1 := mem_sdiff.1 hp
        have p2 := mem_product.1 p1.1
        have big : ¬ o.p p.1 + o.q p.2 ≤ k - 1 - RA.card := fun c => p1.2 (mem_filter.2 ⟨p1.1, c⟩)
        have := pr _ p2.1
        have := qr _ p2.2
        have r1 := σr _ p2.1
        have r2 := τr _ p2.2
        refine mem_filter.2 ⟨mem_product.2 ⟨σm _ p2.1, τm _ p2.2⟩, ?_⟩
        dsimp only
        omega
      · have p2 := mem_product.1 (mem_sdiff.1 hp).1
        have q2 := mem_product.1 (mem_sdiff.1 hq).1
        simp only [Prod.mk.injEq] at e
        refine Prod.ext (pi p2.1 q2.1 ?_) (qi p2.2 q2.2 ?_)
        · have r1 := σr _ p2.1
          have r2 := σr _ q2.1
          rw [e.1] at r1
          have := pr _ p2.1
          have := pr _ q2.1
          omega
        · have r1 := τr _ p2.2
          have r2 := τr _ q2.2
          rw [e.2] at r1
          have := qr _ p2.2
          have := qr _ q2.2
          omega
    have c := card_sdiff_add_card_eq_card (show KA ⊆ TD ×ˢ TC from filter_subset _ _)
    rw [card_product] at c
    omega
  set same := (NE G T).filter (fun p => (p.1 ∈ C ∧ p.2 ∈ C) ∨ (p.1 ∈ D ∧ p.2 ∈ D)) with hsame
  set cross := TD ×ˢ TC with hcross
  have decomp : NE G T ⊆ same ∪ cross ∪ cross.image Prod.swap := by
    intro p hp
    have q := mem_NE.1 hp
    by_cases c : (p.1 ∈ C ∧ p.2 ∈ C) ∨ (p.1 ∈ D ∧ p.2 ∈ D)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hp, c⟩))
    have a := TCD _ q.1
    have b := TCD _ q.2.1
    have : (p.1 ∉ D ∧ p.2 ∉ C) ∨ (p.2 ∉ D ∧ p.1 ∉ C) := by tauto
    rcases this with d | d
    · exact mem_union_left _ (mem_union_right _ (mem_product.2
        ⟨mem_sdiff.2 ⟨q.1, d.1⟩, mem_sdiff.2 ⟨q.2.1, d.2⟩⟩))
    · refine mem_union_right _ (mem_image.2 ⟨p.swap, mem_product.2
        ⟨mem_sdiff.2 ⟨q.2.1, d.1⟩, mem_sdiff.2 ⟨q.1, d.2⟩⟩, Prod.swap_swap _⟩)
  have crossNE : ∀ a ∈ TD, ∀ b ∈ TC, a ≠ b ∧ ¬ G.Adj a b := by
    intro a ha b hb
    have a1 := mem_sdiff.1 ha
    have b1 := mem_sdiff.1 hb
    have aC := (TCD a a1.1).resolve_right a1.2
    have bD := (TCD b b1.1).resolve_left b1.2
    exact ⟨fun e => a1.2 (e ▸ bD), cd.sep.2 a aC a1.2 b bD b1.2⟩
  have side : ∀ (H : SimpleGraph V) (K : Finset (V × V)), K ⊆ cross →
      (cl (T ∩ C)) ≤ H → (cl (T ∩ D)) ≤ H → (∀ p ∈ K, H.Adj p.1 p.2) →
      same.card + 2 * K.card ≤ ((NE G T).filter fun p => H.Adj p.1 p.2).card := by
    intro H K Kc lc ld Ka
    have sw : (K.image Prod.swap).card = K.card := card_image_of_injective _ Prod.swap_injective
    have d1 : Disjoint K (K.image Prod.swap) := by
      refine disjoint_left.2 fun p a b => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 b
      have a1 := mem_product.1 (Kc a)
      have q1 := mem_product.1 (Kc hq)
      have x := mem_sdiff.1 q1.1
      have y := mem_sdiff.1 a1.2
      have := (TCD _ x.1).resolve_right x.2
      exact y.2 this
    have d2 : Disjoint same (K ∪ K.image Prod.swap) := by
      refine disjoint_left.2 fun p a b => ?_
      have s1 := (mem_filter.1 a).2
      have both : ∀ q ∈ cross, q.1 ∉ D ∧ q.2 ∉ C := fun q hq =>
        ⟨(mem_sdiff.1 (mem_product.1 hq).1).2, (mem_sdiff.1 (mem_product.1 hq).2).2⟩
      rcases mem_union.1 b with b | b
      · have := both _ (Kc b)
        tauto
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 b
        have := both _ (Kc hq)
        simp only [Prod.fst_swap, Prod.snd_swap] at s1
        tauto
    have sub : same ∪ (K ∪ K.image Prod.swap) ⊆ (NE G T).filter fun p => H.Adj p.1 p.2 := by
      refine union_subset (fun p hp => ?_) (union_subset (fun p hp => ?_) (fun p hp => ?_))
      · have q := mem_filter.1 hp
        have q' := mem_NE.1 q.1
        refine mem_filter.2 ⟨q.1, ?_⟩
        rcases q.2 with c | c
        · exact lc ⟨q'.2.2.1, mem_inter.2 ⟨q'.1, c.1⟩, mem_inter.2 ⟨q'.2.1, c.2⟩⟩
        · exact ld ⟨q'.2.2.1, mem_inter.2 ⟨q'.1, c.1⟩, mem_inter.2 ⟨q'.2.1, c.2⟩⟩
      · have c := mem_product.1 (Kc hp)
        have n := crossNE _ c.1 _ c.2
        exact mem_filter.2 ⟨mem_NE.2 ⟨(mem_sdiff.1 c.1).1, (mem_sdiff.1 c.2).1, n.1, n.2⟩, Ka p hp⟩
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
        have c := mem_product.1 (Kc hq)
        have n := crossNE _ c.1 _ c.2
        exact mem_filter.2 ⟨mem_NE.2 ⟨(mem_sdiff.1 c.2).1, (mem_sdiff.1 c.1).1, n.1.symm,
          fun a => n.2 a.symm⟩, (Ka q hq).symm⟩
    have := card_le_card sub
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, sw] at this
    omega
  have sA := side (GS s o) KA (filter_subset _ _)
    (le_sup_right.trans (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)
    (fun p hp => by
      have q := mem_filter.1 hp
      have c := mem_product.1 q.1
      have n := crossNE _ c.1 _ c.2
      exact Or.inr ⟨n.1, Or.inl ⟨c.1, c.2, q.2⟩⟩)
  have sB := side (GS t o') KB (filter_subset _ _)
    (by rw [← T']; exact le_sup_right.trans (le_sup_left.trans le_sup_left))
    (by rw [← T']; exact le_sup_right.trans le_sup_left)
    (fun p hp => by
      have q := mem_filter.1 hp
      have c := mem_product.1 q.1
      have n := crossNE _ c.1 _ c.2
      refine Or.inr ⟨n.1, Or.inl ⟨?_, ?_, q.2⟩⟩
      · rw [T']; exact c.1
      · rw [T']; exact c.2)
  have d := card_le_card decomp
  have u1 := card_union_le (same ∪ cross) (cross.image Prod.swap)
  have u2 := card_union_le same cross
  have u3 : (cross.image Prod.swap).card ≤ cross.card := card_image_le
  have u4 : cross.card = TD.card * TC.card := card_product _ _
  omega

/-- 8.2. -/
lemma count_M (t : Side G k S B A) :
    (s.X.card : ℤ) ^ 2 - (ycount s : ℤ) ^ 2 + ((t.X.card : ℤ) ^ 2 - (ycount t : ℤ) ^ 2)
      ≤ 2 * (Cset s).card + 2 * (Cset t).card
        + (Mset G (A ∩ B) (Lk G k S A B) ∩ Mset G (A ∩ B) (Lk G k S B A)).card := by
  set sym : Finset (V × V) → Finset (V × V) := fun Q => Q ∪ Q.image Prod.swap with hsym
  set MA := Mset G (A ∩ B) (Lk G k S A B) with hMA
  set MB := Mset G (A ∩ B) (Lk G k S B A) with hMB
  have msym : ∀ (L : Finset V) (p : V × V), p ∈ Mset G (A ∩ B) L → p.swap ∈ Mset G (A ∩ B) L := by
    intro L p hp
    have q := mem_filter.1 hp
    have q' := mem_NE.1 q.1
    exact mem_filter.2 ⟨mem_NE.2 ⟨q'.2.1, q'.1, q'.2.2.1.symm, fun a => q'.2.2.2 a.symm⟩, q.2.symm⟩
  have prop : ∀ (A' B' : Finset V) (s : Side G k S A' B'), A' ∩ B' = A ∩ B →
      (sym (Pset s)).card = 2 * (Pset s).card ∧
      sym (Pset s) ⊆ Mset G (A ∩ B) (Lk G k S A' B') ∩ Mset G (A ∩ B) (Lk G k S B' A') := by
    intro A' B' s e
    have mP : ∀ p ∈ Pset s, p.1 ∈ s.X ∧ p.2 ∈ s.Y := fun p hp =>
      mem_product.1 (mem_filter.1 hp).1
    have d : Disjoint (Pset s) ((Pset s).image Prod.swap) := by
      refine disjoint_left.2 fun p a b => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 b
      exact disjoint_left.1 s.disj (mP _ a).1 (mP q hq).2
    refine ⟨?_, ?_⟩
    · simp only [hsym]
      rw [card_union_of_disjoint d, card_image_of_injective _ Prod.swap_injective]; omega
    have base : ∀ p ∈ Pset s,
        p ∈ Mset G (A ∩ B) (Lk G k S A' B') ∩ Mset G (A ∩ B) (Lk G k S B' A') := by
      intro p hp
      have m := mP p hp
      have ne : p.1 ≠ p.2 := fun c => disjoint_left.1 s.disj m.1 (c ▸ m.2)
      have inNE : p ∈ NE G (A ∩ B) := mem_NE.2 ⟨e ▸ s.Xsub m.1, e ▸ s.Ysub m.2, ne,
        s.noedge _ m.1 _ m.2⟩
      exact mem_inter.2 ⟨mem_filter.2 ⟨inNE, (mem_filter.1 hp).2⟩,
        mem_filter.2 ⟨inNE, Or.inl (s.XL m.1)⟩⟩
    refine union_subset base fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    have := mem_inter.1 (base q hq)
    exact mem_inter.2 ⟨msym _ _ this.1, msym _ _ this.2⟩
  obtain ⟨cA, sA⟩ := prop A B s rfl
  obtain ⟨cB, sB⟩ := prop B A t (inter_comm _ _)
  rw [← hMA, ← hMB] at sA
  rw [← hMA, ← hMB, inter_comm MB] at sB
  set W := ((s.X ∩ t.X) ×ˢ (s.Y ∩ t.Y)) ∪ ((s.X ∩ t.Y) ×ˢ (s.Y ∩ t.X)) with hW
  have mP : ∀ (A' B' : Finset V) (s : Side G k S A' B'), ∀ p ∈ sym (Pset s),
      (p.1 ∈ s.X ∧ p.2 ∈ s.Y) ∨ (p.2 ∈ s.X ∧ p.1 ∈ s.Y) := by
    intro A' B' s p hp
    rcases mem_union.1 hp with q | q
    · exact Or.inl (mem_product.1 (mem_filter.1 q).1)
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 q
      exact Or.inr (mem_product.1 (mem_filter.1 hr).1)
  have int : sym (Pset s) ∩ sym (Pset t) ⊆ sym W := by
    intro p hp
    have q := mem_inter.1 hp
    have a := mP _ _ s p q.1
    have b := mP _ _ t p q.2
    have key : p ∈ W ∨ p.swap ∈ W := by
      simp only [hW, mem_union, mem_product, mem_inter, Prod.fst_swap, Prod.snd_swap]
      tauto
    rcases key with c | c
    · exact mem_union_left _ c
    · exact mem_union_right _ (mem_image.2 ⟨p.swap, c, Prod.swap_swap _⟩)
  have Wc : (sym W).card ≤ 2 * ((s.X ∩ t.X).card * (s.Y ∩ t.Y).card
      + (s.X ∩ t.Y).card * (s.Y ∩ t.X).card) := by
    have c1 := card_union_le W (W.image Prod.swap)
    have c2 : (W.image Prod.swap).card ≤ W.card := card_image_le
    have c3 : W.card ≤ (s.X ∩ t.X).card * (s.Y ∩ t.Y).card
        + (s.X ∩ t.Y).card * (s.Y ∩ t.X).card := by
      rw [← card_product, ← card_product]; exact card_union_le _ _
    simp only [hsym]; omega
  have un := card_union_add_card_inter (sym (Pset s)) (sym (Pset t))
  have le := card_le_card (union_subset sA sB)
  have ic := card_le_card int
  have key : 2 * (Pset s).card + 2 * (Pset t).card ≤ (MA ∩ MB).card
      + 2 * ((s.X ∩ t.X).card * (s.Y ∩ t.Y).card + (s.X ∩ t.Y).card * (s.Y ∩ t.X).card) := by
    omega
  have keyZ : 2 * ((Pset s).card : ℤ) + 2 * (Pset t).card ≤ (MA ∩ MB).card
      + 2 * (((s.X ∩ t.X).card : ℤ) * (s.Y ∩ t.Y).card
        + ((s.X ∩ t.Y).card : ℤ) * (s.Y ∩ t.X).card) := by exact_mod_cast key
  have c1 := count_C s t
  have c2 := count_C t s
  rw [inter_comm t.Y s.X, inter_comm t.X s.X, inter_comm t.Y s.Y] at c2
  nlinarith [sq_nonneg (((s.Y ∩ t.X).card : ℤ) - (s.X ∩ t.Y).card)]

/-- 8.6 and 8.7: the setting is contradictory. -/
lemma no_setting (h : Setting G k S A B) (cd : MaxCD G k S A B C D) : False := by
  obtain ⟨s⟩ := exists_side h
  obtain ⟨t⟩ := exists_side h.symm
  obtain ⟨o⟩ := exists_ord s C D
  obtain ⟨o'⟩ := exists_ord t C D
  have cd' : MaxCD G k S B A C D := ⟨cd.sep, cd.pr, cd.small, fun U W a b c => by
    simp only [Pl_comm A B]; exact cd.max U W a b c⟩
  have b1 := side_bound s o h cd
  have b2 := side_bound t o' h.symm cd'
  have s1 := one_side s h
  have s2 := one_side t h.symm
  have m := count_M s t
  have n1 := new_edges s o h
  have n2 := new_edges t o' h.symm
  have tc := count_T s o h cd t o'
  rw [Tset_comm] at n2
  rw [inter_comm B A] at s2
  set L := Lk G k S A B with hL
  set L' := Lk G k S B A with hL'
  set I' := A ∩ B with hI
  set MA := Mset G I' L with hMA
  set MB := Mset G I' L' with hMB
  -- the graphs `G_A` contain the pairs of `F_A` as new edges
  have addF : ∀ (A' B' : Finset V) (s : Side G k S A' B'),
      e2 G (A' \ Lk G k S A' B') (A' \ Lk G k S A' B') + 2 * (Fset s).card
      ≤ e2 (GA s) (A' \ Lk G k S A' B') (A' \ Lk G k S A' B') := by
    intro A' B' s
    set S' := A' \ Lk G k S A' B' with hS'
    have mF : ∀ p ∈ Fset s, p.1 ∈ S' ∧ p.2 ∈ S' ∧ p.1 ∈ s.X ∧ p.2 ∈ s.Y := by
      intro p hp
      obtain ⟨x1, y1, _, _, _, xl, yl⟩ := mem_Fset s hp
      exact ⟨mem_sdiff.2 ⟨(mem_inter.1 (s.Xsub x1)).1, xl⟩,
        mem_sdiff.2 ⟨(mem_inter.1 (s.Ysub y1)).1, yl⟩, x1, y1⟩
    have d : Disjoint (Fset s) ((Fset s).image Prod.swap) := by
      refine disjoint_left.2 fun p a b => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 b
      exact disjoint_left.1 s.disj (mF _ a).2.2.1 (mF q hq).2.2.2
    have d' : Disjoint ((S' ×ˢ S').filter fun p => G.Adj p.1 p.2)
        (Fset s ∪ (Fset s).image Prod.swap) := by
      refine disjoint_left.2 fun p a b => ?_
      have g := (mem_filter.1 a).2
      rcases mem_union.1 b with b | b
      · exact s.noedge _ (mF _ b).2.2.1 _ (mF _ b).2.2.2 g
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 b
        exact s.noedge _ (mF q hq).2.2.1 _ (mF q hq).2.2.2 g.symm
    have sub : ((S' ×ˢ S').filter fun p => G.Adj p.1 p.2) ∪ (Fset s ∪ (Fset s).image Prod.swap)
        ⊆ (S' ×ˢ S').filter fun p => (GA s).Adj p.1 p.2 := by
      have ne : ∀ p ∈ Fset s, p.1 ≠ p.2 := fun p hp c =>
        disjoint_left.1 s.disj (mF p hp).2.2.1 (c ▸ (mF p hp).2.2.2)
      refine union_subset (fun p hp => ?_) (union_subset (fun p hp => ?_) (fun p hp => ?_))
      · have q := mem_filter.1 hp
        exact mem_filter.2 ⟨q.1, Or.inl q.2⟩
      · exact mem_filter.2 ⟨mem_product.2 ⟨(mF p hp).1, (mF p hp).2.1⟩,
          Or.inr ⟨ne p hp, Or.inl hp⟩⟩
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
        exact mem_filter.2 ⟨mem_product.2 ⟨(mF q hq).2.1, (mF q hq).1⟩,
          Or.inr ⟨(ne q hq).symm, Or.inr hq⟩⟩
    have c := card_le_card sub
    rw [card_union_of_disjoint d', card_union_of_disjoint d,
      card_image_of_injective _ Prod.swap_injective] at c
    rw [e2_card, e2_card]
    have : ((S' ×ˢ S').filter fun p => G.Adj p.1 p.2).card + 2 * (Fset s).card
        ≤ ((S' ×ˢ S').filter fun p => (GA s).Adj p.1 p.2).card := by omega
    exact_mod_cast this
  have f1 := addF A B s
  have f2 := addF B A t
  rw [← hL] at f1
  rw [← hL'] at f2
  -- non-edges of `A ∩ B`
  have nonE : (NE G I').card ≤ (MA ∪ MB).card + (NE G (Tset G k S A B)).card := by
    refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
    by_cases c : (p.1 ∈ L ∨ p.2 ∈ L) ∨ (p.1 ∈ L' ∨ p.2 ∈ L')
    · refine mem_union_left _ ?_
      rcases c with c | c
      · exact mem_union_left _ (mem_filter.2 ⟨hp, c⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hp, c⟩)
    · rw [not_or, not_or, not_or] at c
      have q := mem_NE.1 hp
      refine mem_union_right _ (mem_NE.2 ⟨?_, ?_, q.2.2⟩)
      · exact mem_sdiff.2 ⟨q.1, by rw [mem_union, not_or]; exact ⟨c.1.1, c.2.1⟩⟩
      · exact mem_sdiff.2 ⟨q.2.1, by rw [mem_union, not_or]; exact ⟨c.1.2, c.2.2⟩⟩
  have whole : e2 G S S + e2 G I' I' = e2 G A A + e2 G B B := by
    simp only [e2_ind, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have mA := h.sep.mem a
    have mB := h.sep.mem b
    by_cases g : G.Adj a b
    swap
    · have : I G a b = 0 := by simp [I, g]
      simp [this]
    have key : a ∈ S → b ∈ S → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := by
      intro aS bS
      by_cases aB : a ∈ B
      · by_cases aA : a ∈ A
        · rcases mB.1 bS with q | q
          · exact Or.inl ⟨aA, q⟩
          · exact Or.inr ⟨aB, q⟩
        · exact Or.inr ⟨aB, h.sep.symm.nbr aB aA bS g⟩
      · have aA := (mA.1 aS).resolve_right aB
        exact Or.inl ⟨aA, h.sep.nbr aA aB bS g⟩
    have aI : a ∈ I' ↔ a ∈ A ∧ a ∈ B := by rw [hI, mem_inter]
    have bI : b ∈ I' ↔ b ∈ A ∧ b ∈ B := by rw [hI, mem_inter]
    simp only [aI, bI, mA, mB] at key ⊢
    by_cases p : a ∈ A <;> by_cases q : b ∈ A <;> by_cases r : a ∈ B <;> by_cases t : b ∈ B <;>
      simp [p, q, r, t] at key ⊢
  have AB : (A.card : ℤ) + B.card = S.card + I'.card := by
    have := card_union_add_card_inter A B
    rw [h.sep.1, ← hI] at this
    exact_mod_cast this.symm
  have nc := NE_card (G := G) I'
  have un := card_union_add_card_inter MA MB
  have unZ : ((MA ∪ MB).card : ℤ) + (MA ∩ MB).card = MA.card + MB.card := by exact_mod_cast un
  have nonEZ : ((NE G I').card : ℤ) ≤ (MA ∪ MB).card + (NE G (Tset G k S A B)).card := by
    exact_mod_cast nonE
  have tcZ : ((NE G (Tset G k S A B)).card : ℤ)
      ≤ ((NE G (Tset G k S A B)).filter fun p => (GS s o).Adj p.1 p.2).card
        + ((NE G (Tset G k S A B)).filter fun p => (GS t o').Adj p.1 p.2).card := by
    exact_mod_cast tc
  -- the block sets of the two sides are disjoint
  have psi := Psi_add_le (k := k)
    (F1 := (blocks G k S).filter fun K => K ⊆ A \ L ∧ Clq (GS s o) K)
    (F2 := (blocks G k S).filter fun K => K ⊆ B \ L' ∧ Clq (GS t o') K)
    (F := blocks G k S) (filter_subset _ _) (filter_subset _ _) (by
      refine disjoint_left.2 fun K h1 h2 => ?_
      rw [mem_filter] at h1 h2
      exact not_both (h.toCex.blockSet h1.1).2.1 h.aLt (h1.2.1.trans sdiff_subset)
        (h2.2.1.trans sdiff_subset))
  have bad := h.bad
  have final : E2 G k S + ((k:ℤ) - 1 - I'.card) ^ 2 ≤ Psi k (blocks G k S) := by
    unfold E2 at b1 b2 s1 s2 ⊢
    nlinarith
  have pos : 0 < ((k:ℤ) - 1 - I'.card) ^ 2 := by
    have := h.small
    have := h.hk
    rw [← hI] at *
    have : (0:ℤ) < (k:ℤ) - 1 - I'.card := by omega
    positivity
  omega

/-! ### Theorem M -/

lemma thmM (k : ℕ) (hk : 3 ≤ k) : ∀ n, IH (V := V) k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G S hn hc hq
    by_contra bad
    have h : Cex G k S := ⟨hk, hc, hq, not_le.1 bad, ih S.card hn⟩
    obtain ⟨P, Q, sp, pr, le⟩ := h.sep_le
    obtain ⟨⟨A, B⟩, hAB, amin⟩ := exists_min_image
      (univ.filter fun p : Finset V × Finset V => Sep G S p.1 p.2 ∧ Proper p.1 p.2)
      (fun p => (p.1 ∩ p.2).card) ⟨(P, Q), mem_filter.2 ⟨mem_univ _, sp, pr⟩⟩
    have hAB' := (mem_filter.1 hAB).2
    have amin' : ∀ U W, Sep G S U W → Proper U W → (A ∩ B).card ≤ (U ∩ W).card := fun U W a b =>
      amin (U, W) (mem_filter.2 ⟨mem_univ _, a, b⟩)
    have small : (A ∩ B).card ≤ k - 2 := (amin' P Q sp pr).trans le
    have hs : Setting G k S A B := ⟨h, ⟨hAB'.1, hAB'.2, amin'⟩, small⟩
    obtain ⟨⟨C, D⟩, hCD, cmax⟩ := exists_max_image
      (univ.filter fun p : Finset V × Finset V =>
        Sep G S p.1 p.2 ∧ Proper p.1 p.2 ∧ (p.1 ∩ p.2).card < k)
      (fun p => min (Pl A B p.1 p.2).card (Pl A B p.2 p.1).card)
      ⟨(A, B), mem_filter.2 ⟨mem_univ _, hAB'.1, hAB'.2, hs.aLt⟩⟩
    have hCD' := (mem_filter.1 hCD).2
    have cd : MaxCD G k S A B C D := ⟨hCD'.1, hCD'.2.1, hCD'.2.2, fun U W a b c =>
      cmax (U, W) (mem_filter.2 ⟨mem_univ _, a, b, c⟩)⟩
    exact no_setting hs cd

end

end CIS
