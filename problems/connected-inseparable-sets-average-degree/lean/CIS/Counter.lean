/-
A minimal counterexample to Theorem M: sections 4 (4.1-4.3) and 5.
AI-written. Apache 2.0.
-/
import CIS.Blocks

set_option linter.unusedSectionVars false

namespace CIS

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A counterexample to Theorem M with the fewest vertices. -/
structure Cex (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop where
  hk : 3 ≤ k
  card : k - 1 ≤ S.card
  clq : ∀ K ∈ blocks G k S, Clq G K
  bad : Psi k (blocks G k S) < E2 G k S
  ih : IH (V := V) k S.card

variable {G : SimpleGraph V} {k : ℕ} {S : Finset V}

lemma Cex.k_le (h : Cex G k S) : k ≤ S.card := by
  by_contra hc
  have h1 := E2_le_small G k S
  have h2 := Psi_nonneg k (blocks G k S)
  have h3 := h.card
  have h4 := h.bad
  have h5 := h.hk
  have : (k:ℤ) - 1 - S.card = 0 := by omega
  rw [this] at h1
  omega

lemma Cex.blockSet (h : Cex G k S) {K : Finset V} (hK : K ∈ blocks G k S) :
    Inseparable G k S K ∧ k ≤ K.card ∧ Clq G K :=
  ⟨(mem_blocks.1 hK).1, (mem_blocks.1 hK).2.1, h.clq K hK⟩

/-- 4.1. -/
lemma Cex.degree (h : Cex G k S) {v : V} (hv : v ∈ S) :
    k - 1 ≤ (S.filter (G.Adj v)).card := by
  by_contra hd
  have hk := h.hk
  have hkS := h.k_le
  set S' := S.erase v with hS'
  have hcard : S'.card + 1 = S.card := card_erase_add_one hv
  have t := transfer (G := G) (G' := G) (S := S) (S' := S') (k := k) (n := S.card) h.ih
    (by omega) ?_ ?_
  · have z : max ((k:ℤ) - 1 - S'.card) 0 = 0 := by omega
    rw [z] at t
    have mono : Psi k ((blocks G k S).filter fun K => K ⊆ S' ∧ Clq G K) ≤ Psi k (blocks G k S) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have edges : e2 G S S = e2 G S' S' + 2 * (S.filter (G.Adj v)).card := by
      have un : ({v} ∪ S') = S := by rw [← insert_eq, hS', insert_erase hv]
      have dis : Disjoint {v} S' := by simp [hS']
      have hvv : e2 G {v} {v} = 0 := by simp [e2]
      have h1 : e2 G {v} S' = (S.filter (G.Adj v)).card := by
        have : e2 G {v} S = e2 G {v} S' := by
          rw [← un, e2_union_right G dis, hvv, zero_add]
        rw [← this, card_filter]
        push_cast
        simp [e2, I]
      have := e2_union_self G dis
      rw [un, hvv, h1] at this
      omega
    have hbad := h.bad
    have key : E2 G k S' = E2 G k S - 2 * (S.filter (G.Adj v)).card + (2 * (k:ℤ) - 3) := by
      have : (S'.card : ℤ) = S.card - 1 := by omega
      unfold E2
      rw [edges, this]; ring
    have := sq_nonneg (0:ℤ)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at t
    omega
  · intro J hJ hJk
    refine exists_block ⟨hJ.1.trans (erase_subset _ _), fun P Q s hc => ?_⟩ hJk
    have s' : Sep G S' (P.erase v) (Q.erase v) := by
      refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
      · rw [hS', ← s.1]
        ext x; simp only [mem_union, mem_erase]; tauto
      · rw [mem_erase] at ha hb
        exact s.2 a ha.2 (fun c => ha' (mem_erase.2 ⟨ha.1, c⟩)) b hb.2
          (fun c => hb' (mem_erase.2 ⟨hb.1, c⟩)) hab
    have hc' : (P.erase v ∩ Q.erase v).card < k := by
      refine (card_le_card fun x hx => ?_).trans_lt hc
      simp only [mem_inter, mem_erase] at hx ⊢; tauto
    exact (hJ.2 _ _ s' hc').imp (fun q => q.trans (erase_subset _ _))
      (fun q => q.trans (erase_subset _ _))
  · intro K hK
    have hB := h.blockSet hK
    refine Or.inr ⟨fun x hx => mem_erase.2 ⟨fun e => ?_, hB.1.1 hx⟩, hB.2.2⟩
    subst e
    have : K.erase x ⊆ S.filter (G.Adj x) := by
      intro y hy
      rw [mem_erase] at hy
      exact mem_filter.2 ⟨hB.1.1 hy.2, hB.2.2 x hx y hy.2 hy.1.symm⟩
    have h1 := card_le_card this
    have h2 := card_erase_add_one hx
    have := hB.2.1
    omega

lemma Cex.side_card (h : Cex G k S) {P Q : Finset V} (s : Sep G S P Q) (p : (P \ Q).Nonempty) :
    k ≤ P.card := by
  obtain ⟨v, hv⟩ := p
  rw [mem_sdiff] at hv
  have hd := h.degree (s.left hv.1)
  have : S.filter (G.Adj v) ⊆ P.erase v := by
    intro y hy
    rw [mem_filter] at hy
    exact mem_erase.2 ⟨hy.2.ne', s.nbr hv.1 hv.2 hy.1 hy.2⟩
  have h1 := card_le_card this
  have h2 := card_erase_add_one hv.1
  have := h.hk
  omega

lemma lt_of_proper {P Q : Finset V} (s : Sep G S P Q) (p : (Q \ P).Nonempty) :
    P.card < S.card := by
  obtain ⟨v, hv⟩ := p
  rw [mem_sdiff] at hv
  exact card_lt_card ⟨s.left, fun c => hv.2 (c (s.right hv.1))⟩

lemma Psi_add_le {F1 F2 F : Finset (Finset V)} (h1 : F1 ⊆ F) (h2 : F2 ⊆ F)
    (d : Disjoint F1 F2) : Psi k F1 + Psi k F2 ≤ Psi k F := by
  unfold Psi
  rw [← sum_union d]
  exact sum_le_sum_of_subset_of_nonneg (union_subset h1 h2) fun _ _ _ => sq_nonneg _

/-- 4.2. -/
lemma Cex.not_insep_sep (h : Cex G k S) {P Q : Finset V} (s : Sep G S P Q) (p : Proper P Q)
    (small : (P ∩ Q).card < k) : ¬ Inseparable G k S (P ∩ Q) := by
  intro hT
  have hk := h.hk
  set T := P ∩ Q with hTd
  have hP := h.side_card s p.1
  have hQ := h.side_card s.symm p.2
  have tr : ∀ P Q : Finset V, Sep G S P Q → P ∩ Q = T → k ≤ P.card → P.card < S.card →
      E2 (G ⊔ cl T) k P ≤ Psi k ((blocks G k S).filter fun K => K ⊆ P ∧ Clq (G ⊔ cl T) K) := by
    intro P Q s hPQ hPk hPn
    have t := transfer (G := G) (G' := G ⊔ cl T) (S := S) (S' := P) (k := k) (n := S.card) h.ih
      hPn ?_ ?_
    · have z : max ((k:ℤ) - 1 - P.card) 0 = 0 := by omega
      rw [z] at t
      simpa using t
    · intro J hJ hJk
      refine exists_block ?_ hJk
      rw [← hPQ] at hJ
      exact insep_of_cl s.left s.2 (hPQ ▸ hT) hJ
    · intro K hK
      have hB := h.blockSet hK
      rcases hB.1.2 P Q s (hPQ ▸ small) with c | c
      · exact Or.inr ⟨c, fun a ha b hb hab => Or.inl (hB.2.2 a ha b hb hab)⟩
      · refine Or.inl (lt_of_le_of_lt (card_le_card ?_) (hPQ ▸ small : (P ∩ Q).card < k))
        exact fun x hx => mem_inter.2 ⟨(mem_inter.1 hx).2, c (mem_inter.1 hx).1⟩
  have t1 := tr P Q s hTd.symm hP (lt_of_proper s p.2)
  have t2 := tr Q P s.symm (by rw [inter_comm]) hQ (lt_of_proper s.symm p.1)
  have g := glue s k
  rw [← hTd] at g
  have d : Disjoint ((blocks G k S).filter fun K => K ⊆ P ∧ Clq (G ⊔ cl T) K)
      ((blocks G k S).filter fun K => K ⊆ Q ∧ Clq (G ⊔ cl T) K) := by
    refine disjoint_left.2 fun K h1 h2 => ?_
    rw [mem_filter] at h1 h2
    exact not_both (h.blockSet h1.1).2.1 small h1.2.1 h2.2.1
  have psi := Psi_add_le (k := k) (filter_subset _ _) (filter_subset _ _) d
  have := sq_nonneg ((k:ℤ) - 1 - T.card)
  have := h.bad
  omega

/-- 4.3. -/
lemma Cex.nb_large (h : Cex G k S) {U W X : Finset V} {u w : V → V}
    (m : Matched G S U W X u w) (small : (U ∩ W).card < k) (ne : X.Nonempty)
    (avoid : ∀ K ∈ blocks G k S, Disjoint K X) : k ≤ (Nb G S X).card := by
  by_contra hN
  have hk := h.hk
  set r := X.card with hr
  have hr1 : 1 ≤ r := card_pos.2 ne
  have hXS : X ⊆ S := fun x hx => m.sep.left (mem_inter.1 (m.sub hx)).1
  obtain ⟨x0, hx0⟩ := ne
  have pr : Proper U W := ⟨⟨_, m.umem x0 hx0⟩, ⟨_, m.wmem x0 hx0⟩⟩
  have hU := h.side_card m.sep pr.1
  have hZ : ((U ∩ W) \ X).card + r = (U ∩ W).card := card_sdiff_add_card_eq_card m.sub
  have hUW : r ≤ (U \ W).card := card_le_card_of_injOn u m.umem m.uinj
  have hWU : r ≤ (W \ U).card := card_le_card_of_injOn w m.wmem m.winj
  have hSU : S.card = U.card + (W \ U).card := by
    rw [← m.sep.1, ← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
  have hSX : (S \ X).card + r = S.card := card_sdiff_add_card_eq_card hXS
  obtain ⟨ρ, ρr, ρinj, -⟩ := exists_rank X (fun _ => 0)
  set G' := repl G X u w ρ with hG'
  have exc := repl_excess m ρinj k
  rw [← hG', ← hr] at exc
  have big : E2 G k S + r ≤ E2 G' k (S \ X) := by
    refine le_trans ?_ exc
    have : (1:ℤ) ≤ 2 * (k:ℤ) - 1 - 2 * (Nb G S X).card := by omega
    nlinarith
  have hb : ∀ K ∈ blocks G k S, (K ∩ (S \ X)).card < k ∨ (K ⊆ S \ X ∧ Clq G' K) := by
    intro K hK
    have hB := h.blockSet hK
    refine Or.inr ⟨fun x hx => mem_sdiff.2 ⟨hB.1.1 hx, fun c => ?_⟩,
      fun a ha b hb hab => Or.inl (hB.2.2 a ha b hb hab)⟩
    exact disjoint_left.1 (avoid K hK) hx c
  have nota : ¬ ∀ J, Inseparable G' k (S \ X) J → k ≤ J.card → ∃ K ∈ blocks G k S, J ⊆ K := by
    intro ha
    have t := transfer (G := G) (G' := G') (S := S) (S' := S \ X) (k := k) (n := S.card) h.ih
      (by omega) ha hb
    have z : max ((k:ℤ) - 1 - (S \ X).card) 0 = 0 := by omega
    rw [z] at t
    have mono : Psi k ((blocks G k S).filter fun K => K ⊆ S \ X ∧ Clq G' K)
        ≤ Psi k (blocks G k S) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have := h.bad
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at t
    omega
  push Not at nota
  obtain ⟨J, hJ, hJk, hJn⟩ := nota
  have notG : ¬ Inseparable G k S J := fun c => by
    obtain ⟨K, hK, hJK⟩ := exists_block c hJk
    exact hJn K hK hJK
  have n1 : ¬ J ⊆ U \ X := fun c => notG (repl_insep m (Or.inl c) hJ)
  have n2 : ¬ J ⊆ W \ X := fun c => notG (repl_insep m (Or.inr c) hJ)
  -- the half-graph lemma in `G'`
  set f : V → ℕ := fun a => if c : ∃ x ∈ X, u x = a then r + 1 - ρ c.choose
    else r + 1 + (Fintype.equivFin V a).val with hf
  set g : V → ℕ := fun a => if c : ∃ x ∈ X, w x = a then ρ c.choose
    else r + 1 + (Fintype.equivFin V a).val with hg
  have fx : ∀ x ∈ X, f (u x) = r + 1 - ρ x := by
    intro x hx
    have c : ∃ y ∈ X, u y = u x := ⟨x, hx, rfl⟩
    simp only [hf, dite_eq_left c]
    rw [m.uinj c.choose_spec.1 hx c.choose_spec.2]
  have gx : ∀ x ∈ X, g (w x) = ρ x := by
    intro x hx
    have c : ∃ y ∈ X, w y = w x := ⟨x, hx, rfl⟩
    simp only [hg, dite_eq_left c]
    rw [m.winj c.choose_spec.1 hx c.choose_spec.2]
  have finj : Function.Injective f := by
    intro a b hab
    simp only [hf] at hab
    split at hab <;> split at hab
    · rename_i c d
      have p1 := ρr _ c.choose_spec.1
      have p2 := ρr _ d.choose_spec.1
      have : c.choose = d.choose := ρinj c.choose_spec.1 d.choose_spec.1 (by omega)
      rw [← c.choose_spec.2, ← d.choose_spec.2, this]
    · rename_i c d
      have p1 := ρr _ c.choose_spec.1
      omega
    · rename_i c d
      have p2 := ρr _ d.choose_spec.1
      omega
    · exact (Fintype.equivFin V).injective (Fin.ext (by omega))
  have ginj : Function.Injective g := by
    intro a b hab
    simp only [hg] at hab
    split at hab <;> split at hab
    · rename_i c d
      have : c.choose = d.choose := ρinj c.choose_spec.1 d.choose_spec.1 hab
      rw [← c.choose_spec.2, ← d.choose_spec.2, this]
    · rename_i c d
      have p1 := ρr _ c.choose_spec.1
      omega
    · rename_i c d
      have p2 := ρr _ d.choose_spec.1
      omega
    · exact (Fintype.equivFin V).injective (Fin.ext (by omega))
  have f1 : ∀ a, 1 ≤ f a := by
    intro a
    simp only [hf]
    split
    · rename_i c
      have := ρr _ c.choose_spec.1
      omega
    · omega
  have g1 : ∀ a, 1 ≤ g a := by
    intro a
    simp only [hg]
    split
    · rename_i c
      exact (ρr _ c.choose_spec.1).1
    · omega
  have dU : (U \ X) \ (W \ X) = U \ W := by
    ext v
    have : v ∈ X → v ∈ W := fun c => (mem_inter.1 (m.sub c)).2
    simp only [mem_sdiff]; tauto
  have dW : (W \ X) \ (U \ X) = W \ U := by
    ext v
    have : v ∈ X → v ∈ U := fun c => (mem_inter.1 (m.sub c)).1
    simp only [mem_sdiff]; tauto
  have iUW : (U \ X) ∩ (W \ X) = (U ∩ W) \ X := by
    ext v; simp only [mem_inter, mem_sdiff]; tauto
  have un : (U \ X) ∪ (W \ X) = S \ X := by
    rw [← m.sep.1]; ext v; simp only [mem_union, mem_sdiff]; tauto
  have half := halfGraph (G := G') (k := k) (S := S \ X) (U := U \ X) (W := W \ X) (J := J)
    un f g finj.injOn ginj.injOn (fun a _ => f1 a) (fun a _ => g1 a) (r + 1)
    (by rw [iUW]; omega) (by rw [iUW]; omega) (by
      intro a ha b hb hab
      rw [dU] at ha
      rw [dW] at hb
      rcases repl_adj hab with c | ⟨x, hx, y, hy, le, hcase, _, _⟩
      · rw [mem_sdiff] at ha hb
        exact absurd c (m.sep.2 a ha.1 ha.2 b hb.1 hb.2)
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [fx x hx, gx y hy]
          have := ρr x hx
          omega
        · exact absurd (mem_sdiff.1 (m.umem x hx)).1 (mem_sdiff.1 hb).2) hJ hJk
  rcases half with c | c | ⟨ceq, csub⟩
  · exact n1 c
  · exact n2 c
  rw [iUW] at ceq csub
  set Z := (U ∩ W) \ X with hZd
  have ZU : Z ⊆ U \ X := fun v hv => by
    rw [hZd, mem_sdiff, mem_inter] at hv; exact mem_sdiff.2 ⟨hv.1.1, hv.2⟩
  have Zins : Inseparable G k S Z := repl_insep m (Or.inl ZU) (hJ.mono csub)
  have Zc : Z.card + r + 1 = k := by omega
  have s' : Sep G (S \ X) (U \ X) (W \ X) := by
    refine ⟨un, fun a ha ha' b hb hb' hab => ?_⟩
    have a' := mem_sdiff.1 (dU ▸ mem_sdiff.2 ⟨ha, ha'⟩)
    have b' := mem_sdiff.1 (dW ▸ mem_sdiff.2 ⟨hb, hb'⟩)
    exact m.sep.2 a a'.1 a'.2 b b'.1 b'.2 hab
  have tr : ∀ U W : Finset V, Sep G S U W → (U ∩ W) \ X = Z → (U ∩ W).card < k →
      r ≤ (U \ W).card → (W \ U).Nonempty → X ⊆ U ∩ W →
      E2 (G ⊔ cl Z) k (U \ X) ≤ Psi k ((blocks G k S).filter fun K =>
        K ⊆ U \ X ∧ Clq (G ⊔ cl Z) K) := by
    intro U W s hz sm hc ne sub
    have cardU : (U \ X).card = (U \ W).card + Z.card := by
      have : U \ X = (U \ W) ∪ Z := by
        rw [← hz]
        ext v
        have h1 : v ∈ X → v ∈ W := fun c => (mem_inter.1 (sub c)).2
        simp only [mem_union, mem_sdiff, mem_inter]; tauto
      rw [this, card_union_of_disjoint]
      refine disjoint_left.2 fun v h1 h2 => ?_
      rw [← hz, mem_sdiff, mem_inter] at h2
      exact (mem_sdiff.1 h1).2 h2.1.2
    have lt : (U \ X).card < S.card :=
      (card_le_card sdiff_subset).trans_lt (lt_of_proper s ne)
    have t := transfer (G := G) (G' := G ⊔ cl Z) (S := S) (S' := U \ X) (k := k) (n := S.card) h.ih
      lt ?_ ?_
    · have z : max ((k:ℤ) - 1 - (U \ X).card) 0 = 0 := by omega
      rw [z] at t
      simpa using t
    · intro J hJ hJk
      refine exists_block ?_ hJk
      have e : (U \ X) ∩ (W \ X) = Z := by
        rw [← hz]; ext v; simp only [mem_inter, mem_sdiff]; tauto
      refine insep_of_cl (P := U \ X) (Q := W \ X) (sdiff_subset.trans s.left) ?_ (e ▸ Zins)
        (e ▸ hJ)
      intro a ha ha' b hb hb' hab
      rw [mem_sdiff] at ha hb
      exact s.2 a ha.1 (fun c => ha' (mem_sdiff.2 ⟨c, ha.2⟩)) b hb.1
        (fun c => hb' (mem_sdiff.2 ⟨c, hb.2⟩)) hab
    · intro K hK
      have hB := h.blockSet hK
      rcases hB.1.2 U W s sm with c | c
      · exact Or.inr ⟨fun x hx => mem_sdiff.2 ⟨c hx, fun d => disjoint_left.1 (avoid K hK) hx d⟩,
          fun a ha b hb hab => Or.inl (hB.2.2 a ha b hb hab)⟩
      · refine Or.inl (lt_of_le_of_lt (card_le_card ?_) (by omega : Z.card < k))
        intro x hx
        rw [mem_inter, mem_sdiff] at hx
        rw [← hz, mem_sdiff, mem_inter]
        exact ⟨⟨hx.2.1, c hx.1⟩, hx.2.2⟩
  have t1 := tr U W m.sep rfl small hUW pr.2 m.sub
  have t2 := tr W U m.sep.symm (by rw [inter_comm]) (by rwa [inter_comm]) hWU pr.1
    (by rw [inter_comm]; exact m.sub)
  have del : E2 G k S - (r:ℤ) ^ 2 ≤ E2 G k (S \ X) := by
    have split : e2 G S S = e2 G (S \ X) (S \ X) + e2 G X X + 2 * e2 G X (Nb G S X) := by
      have h1 : e2 G S S = e2 G (X ∪ (S \ X)) (X ∪ (S \ X)) := by rw [union_sdiff_of_subset hXS]
      have h2 : e2 G X (S \ X) = e2 G X (Nb G S X) := by
        unfold e2
        refine sum_congr rfl fun x hx => (sum_subset (filter_subset _ _) fun v hv hvN => ?_).symm
        unfold I
        rw [ite_eq_right]
        exact fun c => hvN (mem_filter.2 ⟨hv, x, hx, c⟩)
      rw [h1, e2_union_self G disjoint_sdiff, h2]; ring
    have b1 := e2_le_complete G X
    rw [← hr] at b1
    have b2 : e2 G X (Nb G S X) ≤ (r:ℤ) * (k - 1) := by
      have : e2 G X (Nb G S X) ≤ ∑ _x ∈ X, ((Nb G S X).card : ℤ) := by
        refine sum_le_sum fun x _ => ?_
        refine (sum_le_sum fun y _ => I_le_one G x y).trans (le_of_eq ?_)
        simp
      rw [sum_const, nsmul_eq_mul, ← hr] at this
      refine this.trans (mul_le_mul_of_nonneg_left (by omega) (by omega))
    have c : ((S \ X).card : ℤ) = S.card - r := by omega
    unfold E2
    rw [c, split]
    nlinarith
  have g := glue s' k
  rw [iUW] at g
  have zr : (k:ℤ) - 1 - Z.card = r := by omega
  rw [zr] at g
  have d : Disjoint ((blocks G k S).filter fun K => K ⊆ U \ X ∧ Clq (G ⊔ cl Z) K)
      ((blocks G k S).filter fun K => K ⊆ W \ X ∧ Clq (G ⊔ cl Z) K) := by
    refine disjoint_left.2 fun K h1 h2 => ?_
    rw [mem_filter] at h1 h2
    exact not_both (h.blockSet h1.1).2.1 small (h1.2.1.trans sdiff_subset)
      (h2.2.1.trans sdiff_subset)
  have psi := Psi_add_le (k := k) (filter_subset _ _) (filter_subset _ _) d
  have := h.bad
  omega

lemma matched_of {U W X : Finset V} (mU : MinSep G S U W) (hX : X ⊆ U ∩ W)
    (h1 : X.card ≤ (U \ W).card) (h2 : X.card ≤ (W \ U).card) :
    ∃ u w, Matched G S U W X u w := by
  obtain ⟨u, ui, um⟩ := matching mU hX h1
  obtain ⟨w, wi, wm⟩ := matching mU.symm (by rwa [inter_comm]) h2
  exact ⟨u, w, mU.1, hX, ui, wi, fun x hx => (um x hx).1, fun x hx => (wm x hx).1,
    fun x hx => (um x hx).2, fun x hx => (wm x hx).2⟩

/-! ### Section 5: there is a proper separation of order at most `k - 2` -/

/-- `C` is admissible. -/
def Adm (G : SimpleGraph V) (k : ℕ) (S C : Finset V) : Prop :=
  C ⊆ S ∧ C.Nonempty ∧ (Nb G S C).card ≤ k - 1 ∧ C ∪ Nb G S C ≠ S

lemma Nb_subset (C : Finset V) : Nb G S C ⊆ S \ C := filter_subset _ _

lemma sep_of_set {C : Finset V} (hC : C ⊆ S) : Sep G S (C ∪ Nb G S C) (S \ C) := by
  refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
  · ext v
    have h1 : v ∈ C → v ∈ S := fun c => hC c
    have h2 : v ∈ Nb G S C → v ∈ S := fun c => (mem_sdiff.1 (Nb_subset C c)).1
    simp only [mem_union, mem_sdiff]; tauto
  · have aC : a ∈ C := by
      rcases mem_union.1 ha with c | c
      · exact c
      · exact absurd (Nb_subset C c) ha'
    rw [mem_union, not_or] at hb'
    exact hb'.2 (mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hb).1, hb'.1⟩, a, aC, hab⟩)

lemma Nb_subset_of {C N : Finset V}
    (h : ∀ x ∈ C, ∀ v ∈ S, v ∉ C → G.Adj x v → v ∈ N) : Nb G S C ⊆ N := by
  intro v hv
  obtain ⟨h1, x, hx, hxv⟩ := mem_filter.1 hv
  rw [mem_sdiff] at h1
  exact h x hx v h1.1 h1.2 hxv

lemma Cex.sep_le (h : Cex G k S) :
    ∃ P Q, Sep G S P Q ∧ Proper P Q ∧ (P ∩ Q).card ≤ k - 2 := by
  by_contra none
  have hk := h.hk
  have big : ∀ P Q, Sep G S P Q → Proper P Q → k - 1 ≤ (P ∩ Q).card := by
    intro P Q s p
    by_contra c
    exact none ⟨P, Q, s, p, by omega⟩
  -- there is a small proper separation
  have ex : ∃ P Q, Sep G S P Q ∧ Proper P Q ∧ (P ∩ Q).card < k := by
    by_contra no
    have ins : Inseparable G k S S := by
      refine ⟨Subset.refl _, fun P Q s c => ?_⟩
      by_contra d
      rw [not_or] at d
      refine no ⟨P, Q, s, ⟨?_, ?_⟩, c⟩
      · obtain ⟨v, hv, hv'⟩ := not_subset.1 d.2
        exact ⟨v, mem_sdiff.2 ⟨((s.mem v).1 hv).resolve_right hv', hv'⟩⟩
      · obtain ⟨v, hv, hv'⟩ := not_subset.1 d.1
        exact ⟨v, mem_sdiff.2 ⟨((s.mem v).1 hv).resolve_left hv', hv'⟩⟩
    have bl : blocks G k S = {S} := by
      ext K
      rw [mem_singleton, mem_blocks]
      constructor
      · exact fun hK => (hK.2.2 S ins hK.1.1).symm
      · rintro rfl
        exact ⟨ins, h.k_le, fun J hJ c => Subset.antisymm hJ.1 c⟩
    have c := h.clq S (by rw [bl]; exact mem_singleton_self _)
    have e := E2_clq c k
    have := h.bad
    rw [bl, e] at this
    have : Psi k {S} = ((k:ℤ) - 1 - S.card) ^ 2 := by
      unfold Psi; rw [sum_singleton]; ring
    omega
  obtain ⟨P0, Q0, s0, p0, c0⟩ := ex
  have adm_eq : ∀ C, Adm G k S C → (Nb G S C).card = k - 1 ∧
      Proper (C ∪ Nb G S C) (S \ C) ∧ (C ∪ Nb G S C) ∩ (S \ C) = Nb G S C := by
    intro C ⟨hC, ne, le, ne'⟩
    have e : (C ∪ Nb G S C) ∩ (S \ C) = Nb G S C := by
      ext v
      have h1 : v ∈ Nb G S C → v ∈ S ∧ v ∉ C := fun c => mem_sdiff.1 (Nb_subset C c)
      simp only [mem_inter, mem_union, mem_sdiff]; tauto
    have pr : Proper (C ∪ Nb G S C) (S \ C) := by
      constructor
      · obtain ⟨v, hv⟩ := ne
        exact ⟨v, mem_sdiff.2 ⟨mem_union_left _ hv, fun c => (mem_sdiff.1 c).2 hv⟩⟩
      · have : ¬ S ⊆ C ∪ Nb G S C := fun c => ne' (Subset.antisymm
          (union_subset hC ((Nb_subset C).trans sdiff_subset)) c)
        obtain ⟨v, hv, hv'⟩ := not_subset.1 this
        exact ⟨v, mem_sdiff.2 ⟨mem_sdiff.2 ⟨hv, fun c => hv' (mem_union_left _ c)⟩, hv'⟩⟩
    have := big _ _ (sep_of_set hC) pr
    rw [e] at this
    exact ⟨by omega, pr, e⟩
  have adm0 : Adm G k S (P0 \ Q0) := by
    have sub : Nb G S (P0 \ Q0) ⊆ P0 ∩ Q0 := by
      refine Nb_subset_of fun x hx v hv hv' hxv => ?_
      rw [mem_sdiff] at hx
      have vP := s0.nbr hx.1 hx.2 hv hxv
      refine mem_inter.2 ⟨vP, ?_⟩
      by_contra c
      exact hv' (mem_sdiff.2 ⟨vP, c⟩)
    refine ⟨sdiff_subset.trans s0.left, p0.1, (card_le_card sub).trans (by omega), fun c => ?_⟩
    obtain ⟨v, hv⟩ := p0.2
    rw [mem_sdiff] at hv
    have := c.symm ▸ s0.right hv.1
    rcases mem_union.1 this with d | d
    · exact hv.2 (mem_sdiff.1 d).1
    · exact hv.2 (mem_inter.1 (sub d)).1
  obtain ⟨C, hC, Cmin⟩ := exists_min_image (univ.filter (Adm G k S)) Finset.card
    ⟨_, mem_filter.2 ⟨mem_univ _, adm0⟩⟩
  replace hC := (mem_filter.1 hC).2
  replace Cmin : ∀ E, Adm G k S E → C.card ≤ E.card := fun E hE =>
    Cmin E (mem_filter.2 ⟨mem_univ _, hE⟩)
  obtain ⟨Tc, prC, eC⟩ := adm_eq C hC
  set T := Nb G S C with hTd
  set D := S \ (C ∪ T) with hDd
  have sT : Sep G S (C ∪ T) (S \ C) := sep_of_set hC.1
  have TS : T ⊆ S := (Nb_subset C).trans sdiff_subset
  have TC : ∀ v ∈ T, v ∉ C := fun v hv => (mem_sdiff.1 (Nb_subset C hv)).2
  have Dne : D.Nonempty := by
    obtain ⟨v, hv⟩ := prC.2
    rw [mem_sdiff, mem_sdiff] at hv
    exact ⟨v, mem_sdiff.2 ⟨hv.1.1, hv.2⟩⟩
  have mD : ∀ v, v ∈ D ↔ v ∈ S ∧ v ∉ C ∧ v ∉ T := by
    intro v; rw [hDd, mem_sdiff, mem_union, not_or]
  -- neighbours of `D` outside `D` lie in `T`
  have ND : ∀ x ∈ D, ∀ v ∈ S, G.Adj x v → v ∉ C := by
    intro x hx v hv hxv c
    have := (mD x).1 hx
    exact this.2.2 (mem_filter.2 ⟨mem_sdiff.2 ⟨this.1, this.2.1⟩, v, c, hxv.symm⟩)
  have notT := h.not_insep_sep sT prC (by rw [eC]; omega)
  rw [eC] at notT
  obtain ⟨U, W, s, cUW, nU, nW⟩ : ∃ U W, Sep G S U W ∧ (U ∩ W).card < k ∧ ¬ T ⊆ U ∧ ¬ T ⊆ W := by
    by_contra no
    refine notT ⟨TS, fun U W s c => ?_⟩
    by_contra d
    rw [not_or] at d
    exact no ⟨U, W, s, c, d.1, d.2⟩
  have prUW : Proper U W := by
    constructor
    · obtain ⟨v, hv, hv'⟩ := not_subset.1 nW
      exact ⟨v, mem_sdiff.2 ⟨((s.mem v).1 (TS hv)).resolve_right hv', hv'⟩⟩
    · obtain ⟨v, hv, hv'⟩ := not_subset.1 nU
      exact ⟨v, mem_sdiff.2 ⟨((s.mem v).1 (TS hv)).resolve_left hv', hv'⟩⟩
  have UWc : (U ∩ W).card = k - 1 := by
    have := big U W s prUW; omega
  have mUW : MinSep G S U W := ⟨s, prUW, fun P Q s' p' => by rw [UWc]; exact big P Q s' p'⟩
  -- the lemmas 5.1, 5.2 for a separation and its mirror image
  have side : ∀ U W : Finset V, Sep G S U W → (U ∩ W).card = k - 1 → ¬ T ⊆ U → ¬ T ⊆ W →
      k ≤ (C ∩ (U ∩ W)).card + (T ∩ (U ∩ W)).card + (T ∩ (U \ W)).card →
      (T ∩ (W \ U)).card < (C ∩ (U ∩ W)).card ∧
      (D ∩ (U ∩ W)).card < (T ∩ (U \ W)).card ∧ D ∩ (W \ U) = ∅ := by
    intro U W s c nU nW big'
    have e1 : (T ∩ (U \ W)).card + (T ∩ (W \ U)).card + (T ∩ (U ∩ W)).card = k - 1 := by
      rw [← Tc]
      zify
      simp only [card_ind, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have : v ∈ T → v ∈ U ∨ v ∈ W := fun q => (s.mem v).1 (TS q)
      by_cases a : v ∈ T <;> by_cases b : v ∈ U <;> by_cases d : v ∈ W <;>
        simp [a, b, d] at this ⊢
    have e2' : (C ∩ (U ∩ W)).card + (T ∩ (U ∩ W)).card + (D ∩ (U ∩ W)).card = k - 1 := by
      rw [← c]
      zify
      simp only [card_ind, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have h1 : v ∈ U ∩ W → v ∈ S := fun q => s.left (mem_inter.1 q).1
      have h2 := mD v
      have h3 := TC v
      simp only [mem_inter (s₁ := C), mem_inter (s₁ := T), mem_inter (s₁ := D)]
      by_cases a : v ∈ T <;> by_cases b : v ∈ C <;> by_cases d : v ∈ U ∩ W <;>
        simp [a, b, d, h2] at h1 h3 ⊢
      simp [h1]
    have a1 : (T ∩ (W \ U)).card < (C ∩ (U ∩ W)).card := by omega
    have a2 : (D ∩ (U ∩ W)).card < (T ∩ (U \ W)).card := by omega
    refine ⟨a1, a2, ?_⟩
    by_contra ne
    replace ne := nonempty_iff_ne_empty.2 ne
    set E := D ∩ (W \ U) with hE
    have NE : Nb G S E ⊆ (T ∩ (W \ U)) ∪ (T ∩ (U ∩ W)) ∪ (D ∩ (U ∩ W)) := by
      refine Nb_subset_of fun x hx v hv hv' hxv => ?_
      rw [hE, mem_inter] at hx
      have hx2 := mem_sdiff.1 hx.2
      have vW := s.symm.nbr hx2.1 hx2.2 hv hxv
      have vC := ND x hx.1 v hv hxv
      by_cases vT : v ∈ T
      · by_cases vU : v ∈ U
        · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨vT, mem_inter.2 ⟨vU, vW⟩⟩))
        · exact mem_union_left _ (mem_union_left _
            (mem_inter.2 ⟨vT, mem_sdiff.2 ⟨vW, vU⟩⟩))
      · have vD : v ∈ D := (mD v).2 ⟨hv, vC, vT⟩
        by_cases vU : v ∈ U
        · exact mem_union_right _ (mem_inter.2 ⟨vD, mem_inter.2 ⟨vU, vW⟩⟩)
        · exact absurd (hE ▸ mem_inter.2 ⟨vD, mem_sdiff.2 ⟨vW, vU⟩⟩) hv'
    have n1 := card_le_card NE
    have n2 := card_union_le ((T ∩ (W \ U)) ∪ (T ∩ (U ∩ W))) (D ∩ (U ∩ W))
    have n3 := card_union_le (T ∩ (W \ U)) (T ∩ (U ∩ W))
    have adm : Adm G k S E := by
      refine ⟨fun v hv => ((mD v).1 (mem_inter.1 hv).1).1, ne, by omega, fun q => ?_⟩
      obtain ⟨v, hv⟩ := hC.2.1
      have := q.symm ▸ hC.1 hv
      rcases mem_union.1 this with d | d
      · exact ((mD v).1 (mem_inter.1 d).1).2.1 hv
      · rcases mem_union.1 (NE d) with d | d
        · rcases mem_union.1 d with d | d <;> exact TC v (mem_inter.1 d).1 hv
        · exact ((mD v).1 (mem_inter.1 d).1).2.1 hv
    have := (adm_eq E adm).1
    omega
  -- a nonempty set inside `T` on one side would be admissible and smaller than `C`
  have onesided : ∀ U W : Finset V, Sep G S U W → (U ∩ W).card = k - 1 → W \ U ⊆ T →
      (W \ U).Nonempty → (∃ v ∈ C, v ∉ W) → (W \ U).card < C.card → False := by
    intro U W s c sub ne ⟨v0, v0C, v0W⟩ lt
    have NW : Nb G S (W \ U) ⊆ U ∩ W := by
      refine Nb_subset_of fun x hx v hv hv' hxv => ?_
      rw [mem_sdiff] at hx
      have vW := s.symm.nbr hx.1 hx.2 hv hxv
      refine mem_inter.2 ⟨?_, vW⟩
      by_contra q
      exact hv' (mem_sdiff.2 ⟨vW, q⟩)
    have adm : Adm G k S (W \ U) := by
      refine ⟨sdiff_subset.trans s.right, ne, (card_le_card NW).trans c.le, fun q => ?_⟩
      have := q.symm ▸ hC.1 v0C
      rcases mem_union.1 this with d | d
      · exact v0W (mem_sdiff.1 d).1
      · exact v0W (mem_inter.1 (NW d)).2
    have := Cmin _ adm
    omega
  have CUW : ∀ U W : Finset V, Sep G S U W → (U ∩ W).card = k - 1 → ¬ T ⊆ U → ¬ T ⊆ W →
      ∀ v ∈ C, v ∈ U → v ∉ W → False := by
    have big1 : ∀ U W : Finset V, Sep G S U W → (U ∩ W).card = k - 1 → ¬ T ⊆ U → ¬ T ⊆ W →
        (C ∩ (U \ W)).Nonempty →
        k ≤ (C ∩ (U ∩ W)).card + (T ∩ (U ∩ W)).card + (T ∩ (U \ W)).card := by
      intro U W s c nU nW ne
      set C1 := C ∩ (U \ W) with hC1
      have C1C : C1 ≠ C := by
        intro e
        refine nW (Subset.trans ?_ (Subset.refl W)) |>.elim
        intro t ht
        obtain ⟨_, x, hx, hxt⟩ := mem_filter.1 ht
        rw [← e, hC1, mem_inter, mem_sdiff] at hx
        have tU := s.nbr hx.2.1 hx.2.2 (TS ht) hxt
        exfalso
        have : T ⊆ U := fun t ht => by
          obtain ⟨_, x, hx, hxt⟩ := mem_filter.1 ht
          rw [← e, hC1, mem_inter, mem_sdiff] at hx
          exact s.nbr hx.2.1 hx.2.2 (TS ht) hxt
        exact nU this
      have N1 : Nb G S C1 ⊆ (T ∩ (U \ W)) ∪ (T ∩ (U ∩ W)) ∪ (C ∩ (U ∩ W)) := by
        refine Nb_subset_of fun x hx v hv hv' hxv => ?_
        rw [hC1, mem_inter, mem_sdiff] at hx
        have vU := s.nbr hx.2.1 hx.2.2 hv hxv
        by_cases vC : v ∈ C
        · by_cases vW : v ∈ W
          · exact mem_union_right _ (mem_inter.2 ⟨vC, mem_inter.2 ⟨vU, vW⟩⟩)
          · exact absurd (hC1 ▸ mem_inter.2 ⟨vC, mem_sdiff.2 ⟨vU, vW⟩⟩) hv'
        · have vT : v ∈ T := mem_filter.2 ⟨mem_sdiff.2 ⟨hv, vC⟩, x, hx.1, hxv⟩
          by_cases vW : v ∈ W
          · exact mem_union_left _ (mem_union_right _
              (mem_inter.2 ⟨vT, mem_inter.2 ⟨vU, vW⟩⟩))
          · exact mem_union_left _ (mem_union_left _
              (mem_inter.2 ⟨vT, mem_sdiff.2 ⟨vU, vW⟩⟩))
      by_contra small
      have n1 := card_le_card N1
      have n2 := card_union_le ((T ∩ (U \ W)) ∪ (T ∩ (U ∩ W))) (C ∩ (U ∩ W))
      have n3 := card_union_le (T ∩ (U \ W)) (T ∩ (U ∩ W))
      have adm : Adm G k S C1 := by
        refine ⟨inter_subset_left.trans hC.1, ne, by omega, fun q => ?_⟩
        obtain ⟨v, hv⟩ := Dne
        have vD := (mD v).1 hv
        have := q.symm ▸ vD.1
        rcases mem_union.1 this with d | d
        · exact vD.2.1 (mem_inter.1 d).1
        · rcases mem_union.1 (N1 d) with d | d
          · rcases mem_union.1 d with d | d <;> exact vD.2.2 (mem_inter.1 d).1
          · exact vD.2.1 (mem_inter.1 d).1
      have := Cmin _ adm
      have lt : C1.card < C.card := card_lt_card
        ⟨inter_subset_left, fun q => C1C (Subset.antisymm inter_subset_left q)⟩
      omega
    intro U W s c nU nW v vC vU vW
    have ne1 : (C ∩ (U \ W)).Nonempty := ⟨v, mem_inter.2 ⟨vC, mem_sdiff.2 ⟨vU, vW⟩⟩⟩
    have b1 := big1 U W s c nU nW ne1
    obtain ⟨a1, a2, a3⟩ := side U W s c nU nW b1
    have muC : (C ∩ (U ∩ W)).card ≤ C.card := card_le_card inter_subset_left
    by_cases ne2 : (C ∩ (W \ U)).Nonempty
    · have b2 := big1 W U s.symm (by rwa [inter_comm]) nW nU ne2
      obtain ⟨c1, c2, c3⟩ := side W U s.symm (by rwa [inter_comm]) nW nU b2
      have Dsub : D ⊆ D ∩ (U ∩ W) := by
        intro x hx
        have hxS := ((mD x).1 hx).1
        have n3 : ¬ (x ∈ D ∩ (W \ U)) := by rw [a3]; exact notMem_empty _
        have n4 : ¬ (x ∈ D ∩ (U \ W)) := by rw [c3]; exact notMem_empty _
        have := (s.mem x).1 hxS
        simp only [mem_inter, mem_sdiff, hx, true_and] at n3 n4 ⊢
        tauto
      have Dc := card_le_card Dsub
      have muC' : (C ∩ (W ∩ U)).card ≤ C.card := card_le_card inter_subset_left
      have tw : (T ∩ (W \ U)).card ≤ T.card := card_le_card inter_subset_left
      have adm : Adm G k S D := by
        have ND' : Nb G S D ⊆ T := by
          refine Nb_subset_of fun x hx v hv hv' hxv => ?_
          by_contra q
          exact hv' ((mD v).2 ⟨hv, ND x hx v hv hxv, q⟩)
        refine ⟨sdiff_subset, Dne, (card_le_card ND').trans Tc.le, fun q => ?_⟩
        obtain ⟨y, hy⟩ := hC.2.1
        have := q.symm ▸ hC.1 hy
        rcases mem_union.1 this with d | d
        · exact ((mD y).1 d).2.1 hy
        · exact TC y (ND' d) hy
      have := Cmin _ adm
      omega
    · have sub : W \ U ⊆ T := by
        intro x hx
        have hxS : x ∈ S := s.right (mem_sdiff.1 hx).1
        by_contra q
        by_cases xC : x ∈ C
        · exact ne2 ⟨x, mem_inter.2 ⟨xC, hx⟩⟩
        · have : x ∈ D ∩ (W \ U) := mem_inter.2 ⟨(mD x).2 ⟨hxS, xC, q⟩, hx⟩
          rw [a3] at this
          exact notMem_empty _ this
      have wne : (W \ U).Nonempty := by
        obtain ⟨y, hy, hy'⟩ := not_subset.1 nU
        exact ⟨y, mem_sdiff.2 ⟨((s.mem y).1 (TS hy)).resolve_left hy', hy'⟩⟩
      refine onesided U W s c sub wne ⟨v, vC, vW⟩ ?_
      have : W \ U ⊆ T ∩ (W \ U) := subset_inter sub (Subset.refl _)
      have := card_le_card this
      omega
  have Csub : C ⊆ U ∩ W := by
    intro v vC
    have vS := hC.1 vC
    refine mem_inter.2 ⟨?_, ?_⟩
    · by_contra q
      exact CUW W U s.symm (by rwa [inter_comm]) nW nU v vC (((s.mem v).1 vS).resolve_left q) q
    · by_contra q
      exact CUW U W s UWc nU nW v vC (((s.mem v).1 vS).resolve_right q) q
  -- 5.3: no block meets `C`
  have avoid : ∀ K ∈ blocks G k S, Disjoint K C := by
    intro K hK
    refine disjoint_left.2 fun x xK xC => ?_
    have hB := h.blockSet hK
    have KCT : K ⊆ C ∪ T := by
      intro y yK
      by_cases e : x = y
      · exact mem_union_left _ (e ▸ xC)
      · by_cases yC : y ∈ C
        · exact mem_union_left _ yC
        · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hB.1.1 yK, yC⟩, x, xC,
            hB.2.2 x xK y yK e⟩)
    have fin : ∀ U W : Finset V, Sep G S U W → (U ∩ W).card = k - 1 → ¬ T ⊆ U → ¬ T ⊆ W →
        C ⊆ U ∩ W → K ⊆ U → False := by
      intro U W s c nU nW Csub KU
      have CC : C ∩ (U ∩ W) = C := inter_eq_left.2 Csub
      have Ks : K ⊆ (C ∩ (U ∩ W)) ∪ (T ∩ (U ∩ W)) ∪ (T ∩ (U \ W)) := by
        intro y yK
        rw [CC]
        rcases mem_union.1 (KCT yK) with d | d
        · exact mem_union_left _ (mem_union_left _ d)
        · by_cases yW : y ∈ W
          · exact mem_union_left _ (mem_union_right _
              (mem_inter.2 ⟨d, mem_inter.2 ⟨KU yK, yW⟩⟩))
          · exact mem_union_right _ (mem_inter.2 ⟨d, mem_sdiff.2 ⟨KU yK, yW⟩⟩)
      have k1 := card_le_card Ks
      have k2 := card_union_le ((C ∩ (U ∩ W)) ∪ (T ∩ (U ∩ W))) (T ∩ (U \ W))
      have k3 := card_union_le (C ∩ (U ∩ W)) (T ∩ (U ∩ W))
      have := hB.2.1
      obtain ⟨a1, _, a3⟩ := side U W s c nU nW (by omega)
      rw [CC] at a1
      have sub : W \ U ⊆ T := by
        intro y hy
        have yS : y ∈ S := s.right (mem_sdiff.1 hy).1
        by_contra q
        by_cases yC : y ∈ C
        · exact (mem_sdiff.1 hy).2 (mem_inter.1 (Csub yC)).1
        · have : y ∈ D ∩ (W \ U) := mem_inter.2 ⟨(mD y).2 ⟨yS, yC, q⟩, hy⟩
          rw [a3] at this
          exact notMem_empty _ this
      have wne : (W \ U).Nonempty := by
        obtain ⟨y, hy, hy'⟩ := not_subset.1 nU
        exact ⟨y, mem_sdiff.2 ⟨((s.mem y).1 (TS hy)).resolve_left hy', hy'⟩⟩
      have le : (W \ U).card ≤ (T ∩ (W \ U)).card :=
        card_le_card (subset_inter sub (Subset.refl _))
      -- `W \ U` is admissible but smaller than `C`
      have NW : Nb G S (W \ U) ⊆ U ∩ W := by
        refine Nb_subset_of fun x hx v hv hv' hxv => ?_
        rw [mem_sdiff] at hx
        have vW := s.symm.nbr hx.1 hx.2 hv hxv
        refine mem_inter.2 ⟨?_, vW⟩
        by_contra q
        exact hv' (mem_sdiff.2 ⟨vW, q⟩)
      have adm : Adm G k S (W \ U) := by
        refine ⟨sdiff_subset.trans s.right, wne, (card_le_card NW).trans c.le, fun q => ?_⟩
        have une : (U \ W).Nonempty := by
          obtain ⟨y, hy, hy'⟩ := not_subset.1 nW
          exact ⟨y, mem_sdiff.2 ⟨((s.mem y).1 (TS hy)).resolve_right hy', hy'⟩⟩
        obtain ⟨y, hy⟩ := une
        rw [mem_sdiff] at hy
        have := q.symm ▸ s.left hy.1
        rcases mem_union.1 this with d | d
        · exact (mem_sdiff.1 d).2 hy.1
        · exact hy.2 (mem_inter.1 (NW d)).2
      have := Cmin _ adm
      omega
    rcases hB.1.2 U W s cUW with c | c
    · exact fin U W s UWc nU nW Csub c
    · exact fin W U s.symm (by rwa [inter_comm]) nW nU (by rwa [inter_comm]) c
  -- 5.4
  have admS : ∀ U W : Finset V, Sep G S U W → (U ∩ W).card = k - 1 → Proper U W →
      C.card ≤ (U \ W).card := by
    intro U W s c p
    have NW : Nb G S (U \ W) ⊆ U ∩ W := by
      refine Nb_subset_of fun x hx v hv hv' hxv => ?_
      rw [mem_sdiff] at hx
      have vU := s.nbr hx.1 hx.2 hv hxv
      refine mem_inter.2 ⟨vU, ?_⟩
      by_contra q
      exact hv' (mem_sdiff.2 ⟨vU, q⟩)
    refine Cmin _ ⟨sdiff_subset.trans s.left, p.1, (card_le_card NW).trans c.le, fun q => ?_⟩
    obtain ⟨y, hy⟩ := p.2
    rw [mem_sdiff] at hy
    have := q.symm ▸ s.right hy.1
    rcases mem_union.1 this with d | d
    · exact hy.2 (mem_sdiff.1 d).1
    · exact hy.2 (mem_inter.1 (NW d)).1
  obtain ⟨u, w, m⟩ := matched_of mUW Csub (admS U W s UWc prUW)
    (admS W U s.symm (by rwa [inter_comm]) prUW.symm)
  have := h.nb_large m cUW hC.2.1 avoid
  rw [← hTd] at this
  omega

end

end CIS
