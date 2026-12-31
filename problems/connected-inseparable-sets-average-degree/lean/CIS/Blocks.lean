/-
Blocks, the matching lemma (2.2), replacement (2.3-2.5), gluing (F2-F5), the transfer
principle (4.0) and the reduction of Theorem A to Theorem M (section 3).
AI-written. Apache 2.0.
-/
import CIS.Basic

set_option linter.unusedSectionVars false

namespace CIS

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Matching lemma (2.2), via Hall's theorem -/

def Proper (P Q : Finset V) : Prop := (P \ Q).Nonempty ∧ (Q \ P).Nonempty

lemma Proper.symm {P Q : Finset V} (h : Proper P Q) : Proper Q P := ⟨h.2, h.1⟩

/-- `(U, W)` has least order among proper separations. -/
def MinSep (G : SimpleGraph V) (S U W : Finset V) : Prop :=
  Sep G S U W ∧ Proper U W ∧ ∀ P Q, Sep G S P Q → Proper P Q → (U ∩ W).card ≤ (P ∩ Q).card

lemma MinSep.symm {G : SimpleGraph V} {S U W : Finset V} (h : MinSep G S U W) : MinSep G S W U :=
  ⟨h.1.symm, h.2.1.symm, fun P Q s p => by rw [inter_comm W U]; exact h.2.2 P Q s p⟩

lemma matching {G : SimpleGraph V} {S U W X : Finset V} (h : MinSep G S U W)
    (hX : X ⊆ U ∩ W) (hc : X.card ≤ (U \ W).card) :
    ∃ f : V → V, Set.InjOn f X ∧ ∀ x ∈ X, f x ∈ U \ W ∧ G.Adj x (f x) := by
  obtain ⟨sep, prop, hmin⟩ := h
  let t : X → Finset V := fun x => (U \ W).filter fun y => G.Adj x.1 y
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    by_contra hcon
    push Not at hcon
    set Z : Finset V := s.image Subtype.val with hZ
    set N := s.biUnion t with hN
    have hZc : Z.card = s.card := card_image_of_injective _ Subtype.val_injective
    have hZX : Z ⊆ X := by
      intro v hv
      rw [hZ, mem_image] at hv
      obtain ⟨x, _, rfl⟩ := hv
      exact x.2
    have hNU : N ⊆ U \ W := by
      intro v hv
      rw [hN, mem_biUnion] at hv
      obtain ⟨x, _, hx⟩ := hv
      exact (mem_filter.1 hx).1
    have sep' : Sep G S (U \ Z) (W ∪ N) := by
      refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
      · ext v
        have h1 := sep.mem v
        have h2 : v ∈ Z → v ∈ W := fun hv => (mem_inter.1 (hX (hZX hv))).2
        have h3 : v ∈ N → v ∈ U := fun hv => (mem_sdiff.1 (hNU hv)).1
        simp only [mem_union, mem_sdiff]; tauto
      · rw [mem_union, not_or] at ha'
        rw [mem_sdiff, not_and_or, not_not] at hb'
        rw [mem_sdiff] at ha
        rcases hb' with hbU | hbZ
        · have hbW : b ∈ W := (mem_union.1 hb).resolve_right fun h => hbU (mem_sdiff.1 (hNU h)).1
          exact sep.2 a ha.1 ha'.1 b hbW hbU hab
        · rw [hZ, mem_image] at hbZ
          obtain ⟨x, hxs, rfl⟩ := hbZ
          refine ha'.2 ?_
          rw [hN, mem_biUnion]
          exact ⟨x, hxs, mem_filter.2 ⟨mem_sdiff.2 ⟨ha.1, ha'.1⟩, hab.symm⟩⟩
    have hNlt : N.card < Z.card := by omega
    have hZle : Z.card ≤ X.card := card_le_card hZX
    have prop' : Proper (U \ Z) (W ∪ N) := by
      constructor
      · have : ¬ (U \ W) ⊆ N := fun h => by have := card_le_card h; omega
        obtain ⟨v, hv, hvN⟩ := not_subset.1 this
        rw [mem_sdiff] at hv
        refine ⟨v, mem_sdiff.2 ⟨mem_sdiff.2 ⟨hv.1, fun hz => ?_⟩, ?_⟩⟩
        · exact hv.2 (mem_inter.1 (hX (hZX hz))).2
        · rw [mem_union]; tauto
      · obtain ⟨v, hv⟩ := prop.2
        rw [mem_sdiff] at hv
        refine ⟨v, mem_sdiff.2 ⟨mem_union_left _ hv.1, fun h => hv.2 (mem_sdiff.1 h).1⟩⟩
    have hle := hmin _ _ sep' prop'
    have hsub : (U \ Z) ∩ (W ∪ N) ⊆ ((U ∩ W) \ Z) ∪ N := by
      intro v hv
      simp only [mem_inter, mem_sdiff, mem_union] at hv ⊢; tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le ((U ∩ W) \ Z) N
    have h3 := card_sdiff_add_card_eq_card (hZX.trans hX)
    omega
  obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun v => if h : v ∈ X then g ⟨v, h⟩ else v, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ X := ha
    have hb' : b ∈ X := hb
    simp only [ha', hb', dite_eq_left] at hab
    exact congrArg Subtype.val (hg hab)
  · intro x hx
    simp only [hx, dite_eq_left]
    exact mem_filter.1 (hgt ⟨x, hx⟩)

/-! ### Replacement (2.3, 2.4, 2.5) -/

/-- The setting of 2.3: `x ∈ X ⊆ U ∩ W` matched to `u x ∈ U \ W` and `w x ∈ W \ U`. -/
structure Matched (G : SimpleGraph V) (S U W X : Finset V) (u w : V → V) : Prop where
  sep : Sep G S U W
  sub : X ⊆ U ∩ W
  uinj : Set.InjOn u X
  winj : Set.InjOn w X
  umem : ∀ x ∈ X, u x ∈ U \ W
  wmem : ∀ x ∈ X, w x ∈ W \ U
  uadj : ∀ x ∈ X, G.Adj x (u x)
  wadj : ∀ x ∈ X, G.Adj x (w x)

def repl (G : SimpleGraph V) (X : Finset V) (u w : V → V) (ρ : V → ℕ) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel fun a b => ∃ x ∈ X, ∃ y ∈ X, ρ y ≤ ρ x ∧ a = u x ∧ b = w y ∧
    G.Adj x (w y) ∧ G.Adj y (u x)

lemma repl_adj {G : SimpleGraph V} {X : Finset V} {u w : V → V} {ρ : V → ℕ} {a b : V}
    (h : (repl G X u w ρ).Adj a b) : G.Adj a b ∨
    ∃ x ∈ X, ∃ y ∈ X, ρ y ≤ ρ x ∧ ((a = u x ∧ b = w y) ∨ (b = u x ∧ a = w y)) ∧
      G.Adj x (w y) ∧ G.Adj y (u x) := by
  rcases h with h | ⟨_, ⟨x, hx, y, hy, h1, h2, h3, h4⟩ | ⟨x, hx, y, hy, h1, h2, h3, h4⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, y, hy, h1, Or.inl ⟨h2, h3⟩, h4⟩
  · exact Or.inr ⟨x, hx, y, hy, h1, Or.inr ⟨h2, h3⟩, h4⟩

/-- 2.4. `Y` is one of the two sides, `v` the matching into the *other* side. -/
lemma repl_insep_aux {G : SimpleGraph V} {k : ℕ} {S X J Y : Finset V} {u w v : V → V}
    {ρ : V → ℕ} (hXS : X ⊆ S)
    (hv : ∀ x ∈ X, v x ∈ S \ X ∧ v x ∉ Y)
    (hcross : ∀ x ∈ X, ∀ y ∈ X, G.Adj x (w y) → G.Adj y (u x) →
      ∀ C D : Finset V, Sep G S C D → ∀ a b, ((a = u x ∧ b = w y) ∨ (b = u x ∧ a = w y)) →
      a ∈ C → a ∉ D → b ∈ D → b ∉ C → ∃ z ∈ X, z ∈ C ∧ z ∈ D ∧ (v z = a ∨ v z = b))
    (hJ : J ⊆ Y \ X) (hins : Inseparable (repl G X u w ρ) k (S \ X) J) :
    Inseparable G k S J := by
  refine ⟨hins.1.trans sdiff_subset, fun C D sep hc => ?_⟩
  set Z := (X ∩ (C ∩ D)).image v with hZ
  have hZS : Z ⊆ S \ X := by
    intro a ha
    rw [hZ, mem_image] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact (hv x (mem_inter.1 hx).1).1
  have hZY : ∀ a ∈ Z, a ∉ Y := by
    intro a ha
    rw [hZ, mem_image] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact (hv x (mem_inter.1 hx).1).2
  have sep' : Sep (repl G X u w ρ) (S \ X) ((C \ X) ∪ Z) ((D \ X) ∪ Z) := by
    refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
    · ext a
      have h1 := sep.mem a
      have h2 : a ∈ Z → a ∈ S ∧ a ∉ X := fun h => mem_sdiff.1 (hZS h)
      simp only [mem_union, mem_sdiff]; tauto
    · rw [mem_union, not_or, mem_sdiff] at ha' hb'
      have haZ := ha'.2
      have hbZ := hb'.2
      have ha1 := mem_sdiff.1 ((mem_union.1 ha).resolve_right haZ)
      have hb1 := mem_sdiff.1 ((mem_union.1 hb).resolve_right hbZ)
      have haD : a ∉ D := fun h => ha'.1 ⟨h, ha1.2⟩
      have hbC : b ∉ C := fun h => hb'.1 ⟨h, hb1.2⟩
      rcases repl_adj hab with h | ⟨x, hx, y, hy, _, hcase, h3, h4⟩
      · exact sep.2 a ha1.1 haD b hb1.1 hbC h
      · obtain ⟨z, hz, hzC, hzD, hzv⟩ :=
          hcross x hx y hy h3 h4 C D sep a b hcase ha1.1 haD hb1.1 hbC
        have : v z ∈ Z := by
          rw [hZ]
          exact mem_image_of_mem _ (mem_inter.2 ⟨hz, mem_inter.2 ⟨hzC, hzD⟩⟩)
        rcases hzv with h | h
        · exact haZ (h ▸ this)
        · exact hbZ (h ▸ this)
  have hcard : (((C \ X) ∪ Z) ∩ ((D \ X) ∪ Z)).card < k := by
    have hsub : ((C \ X) ∪ Z) ∩ ((D \ X) ∪ Z) ⊆ ((C ∩ D) \ X) ∪ Z := by
      intro a ha
      simp only [mem_inter, mem_union, mem_sdiff] at ha ⊢; tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le ((C ∩ D) \ X) Z
    have h3 : Z.card ≤ (X ∩ (C ∩ D)).card := card_image_le
    have h4 := card_sdiff_add_card_inter (C ∩ D) X
    rw [inter_comm (C ∩ D) X] at h4
    omega
  refine (hins.2 _ _ sep' hcard).imp (fun h a ha => ?_) (fun h a ha => ?_)
  all_goals
    have h1 := h ha
    have h2 : a ∉ Z := fun hz => hZY a hz (mem_sdiff.1 (hJ ha)).1
    exact (mem_sdiff.1 ((mem_union.1 h1).resolve_right h2)).1

lemma repl_insep {G : SimpleGraph V} {k : ℕ} {S U W X J : Finset V} {u w : V → V} {ρ : V → ℕ}
    (m : Matched G S U W X u w) (hJ : J ⊆ U \ X ∨ J ⊆ W \ X)
    (hins : Inseparable (repl G X u w ρ) k (S \ X) J) : Inseparable G k S J := by
  have hXS : X ⊆ S := fun x hx => m.sep.left (mem_inter.1 (m.sub hx)).1
  have huS : ∀ x ∈ X, u x ∈ S \ X ∧ u x ∉ W := by
    intro x hx
    have h := mem_sdiff.1 (m.umem x hx)
    exact ⟨mem_sdiff.2 ⟨m.sep.left h.1, fun c => h.2 (mem_inter.1 (m.sub c)).2⟩, h.2⟩
  have hwS : ∀ x ∈ X, w x ∈ S \ X ∧ w x ∉ U := by
    intro x hx
    have h := mem_sdiff.1 (m.wmem x hx)
    exact ⟨mem_sdiff.2 ⟨m.sep.right h.1, fun c => h.2 (mem_inter.1 (m.sub c)).1⟩, h.2⟩
  rcases hJ with hJ | hJ
  · refine repl_insep_aux (v := w) hXS hwS ?_ hJ hins
    intro x hx y hy _ h4 C D sep a b hcase haC haD hbD hbC
    refine ⟨y, hy, ?_⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨sep.nbr haC haD (hXS hy) h4.symm,
        sep.symm.nbr hbD hbC (hXS hy) (m.wadj y hy).symm, Or.inr rfl⟩
    · exact ⟨sep.nbr haC haD (hXS hy) (m.wadj y hy).symm,
        sep.symm.nbr hbD hbC (hXS hy) h4.symm, Or.inl rfl⟩
  · refine repl_insep_aux (v := u) hXS huS ?_ hJ hins
    intro x hx y hy h3 _ C D sep a b hcase haC haD hbD hbC
    refine ⟨x, hx, ?_⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨sep.nbr haC haD (hXS hx) (m.uadj x hx).symm,
        sep.symm.nbr hbD hbC (hXS hx) h3.symm, Or.inl rfl⟩
    · exact ⟨sep.nbr haC haD (hXS hx) h3.symm,
        sep.symm.nbr hbD hbC (hXS hx) (m.uadj x hx).symm, Or.inr rfl⟩

/-- Neighbourhood of `X` in `(G, S)`. -/
def Nb (G : SimpleGraph V) (S X : Finset V) : Finset V := (S \ X).filter fun v => ∃ x ∈ X, G.Adj x v

/-- 2.5. -/
lemma repl_excess {G : SimpleGraph V} {S U W X : Finset V} {u w : V → V} {ρ : V → ℕ}
    (m : Matched G S U W X u w) (hρ : Set.InjOn ρ X) (k : ℕ) :
    E2 G k S + (2 * (k:ℤ) - 1 - 2 * (Nb G S X).card) * X.card
      ≤ E2 (repl G X u w ρ) k (S \ X) := by
  have hXS : X ⊆ S := fun x hx => m.sep.left (mem_inter.1 (m.sub hx)).1
  have hu : ∀ x ∈ X, u x ∈ S \ X ∧ u x ∉ W ∧ u x ∈ U := by
    intro x hx
    have h := mem_sdiff.1 (m.umem x hx)
    exact ⟨mem_sdiff.2 ⟨m.sep.left h.1, fun c => h.2 (mem_inter.1 (m.sub c)).2⟩, h.2, h.1⟩
  have hw : ∀ x ∈ X, w x ∈ S \ X ∧ w x ∉ U ∧ w x ∈ W := by
    intro x hx
    have h := mem_sdiff.1 (m.wmem x hx)
    exact ⟨mem_sdiff.2 ⟨m.sep.right h.1, fun c => h.2 (mem_inter.1 (m.sub c)).1⟩, h.2, h.1⟩
  set N := Nb G S X with hN
  set P := (X ×ˢ X).filter (fun p => ρ p.2 ≤ ρ p.1) with hP
  have memP : ∀ p ∈ P, p.1 ∈ X ∧ p.2 ∈ X ∧ ρ p.2 ≤ ρ p.1 := by
    intro p hp
    rw [hP, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have uN : ∀ x ∈ X, u x ∈ N := fun x hx => mem_filter.2 ⟨(hu x hx).1, x, hx, m.uadj x hx⟩
  have wN : ∀ x ∈ X, w x ∈ N := fun x hx => mem_filter.2 ⟨(hw x hx).1, x, hx, m.wadj x hx⟩
  -- the added edges
  set Q := P.filter (fun p => G.Adj p.1 (w p.2) ∧ G.Adj p.2 (u p.1)) with hQ
  set img := Q.image (fun p => (u p.1, w p.2)) with himg
  have hinj : Set.InjOn (fun p : V × V => (u p.1, w p.2)) P := by
    intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    have hp' := memP p hp
    have hq' := memP q hq
    exact Prod.ext (m.uinj hp'.1 hq'.1 h.1) (m.winj hp'.2.1 hq'.2.1 h.2)
  have himgc : (img.card : ℤ) = ∑ p ∈ P, I G p.1 (w p.2) * I G p.2 (u p.1) := by
    rw [himg, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun p _ => ?_
    unfold I
    by_cases h1 : G.Adj p.1 (w p.2) <;> by_cases h2 : G.Adj p.2 (u p.1) <;> simp [h1, h2]
  have himgm : ∀ q ∈ img, q.1 ∈ S \ X ∧ q.2 ∈ S \ X ∧ q.1 ∉ W ∧ q.2 ∉ U ∧ q.1 ∈ U ∧ q.2 ∈ W ∧
      (repl G X u w ρ).Adj q.1 q.2 := by
    intro q hq
    rw [himg, mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [hQ, mem_filter] at hp
    have hp' := memP p hp.1
    have h1 := hu _ hp'.1
    have h2 := hw _ hp'.2.1
    refine ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2, Or.inr ⟨?_, Or.inl ?_⟩⟩
    · intro e
      change u p.1 = w p.2 at e
      exact h2.2.1 (e ▸ h1.2.2)
    · exact ⟨p.1, hp'.1, p.2, hp'.2.1, hp'.2.2, rfl, rfl, hp.2⟩
  have gain : e2 G (S \ X) (S \ X) + 2 * img.card ≤ e2 (repl G X u w ρ) (S \ X) (S \ X) := by
    have key : ∀ a ∈ S \ X, ∀ b ∈ S \ X, I G a b + ((if (a, b) ∈ img then 1 else 0)
        + (if (b, a) ∈ img then 1 else 0)) ≤ I (repl G X u w ρ) a b := by
      intro a _ b _
      have nG : ∀ a b : V, (a, b) ∈ img → ¬ G.Adj a b := by
        intro a b h hab
        have := himgm _ h
        exact m.sep.2 a this.2.2.2.2.1 this.2.2.1 b this.2.2.2.2.2.1 this.2.2.2.1 hab
      by_cases h1 : (a, b) ∈ img
      · have h2 : (b, a) ∉ img := fun h => (himgm _ h1).2.2.1 (himgm _ h).2.2.2.2.2.1
        have := (himgm _ h1).2.2.2.2.2.2
        rw [ite_eq_left h1, ite_eq_right h2]
        unfold I
        rw [ite_eq_right (nG a b h1), ite_eq_left this]; norm_num
      · by_cases h2 : (b, a) ∈ img
        · have := (himgm _ h2).2.2.2.2.2.2.symm
          have n : ¬ G.Adj a b := fun h => nG b a h2 h.symm
          rw [ite_eq_right h1, ite_eq_left h2]
          unfold I
          rw [ite_eq_right n, ite_eq_left this]; norm_num
        · have : G.Adj a b → (repl G X u w ρ).Adj a b := fun h => Or.inl h
          rw [ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
          unfold I
          by_cases g : G.Adj a b
          · rw [ite_eq_left g, ite_eq_left (this g)]
          · rw [ite_eq_right g]; split <;> norm_num
    have count : ∑ a ∈ S \ X, ∑ b ∈ S \ X, (if (a, b) ∈ img then (1:ℤ) else 0) = img.card := by
      rw [← sum_product', sum_ite_mem, inter_eq_right.2, sum_const, nsmul_eq_mul, mul_one]
      intro q hq
      exact mem_product.2 ⟨(himgm q hq).1, (himgm q hq).2.1⟩
    have count' : ∑ a ∈ S \ X, ∑ b ∈ S \ X, (if (b, a) ∈ img then (1:ℤ) else 0) = img.card := by
      rw [sum_comm]; exact count
    have := sum_le_sum fun a ha => sum_le_sum fun b hb => key a ha b hb
    simp only [sum_add_distrib] at this
    rw [count, count'] at this
    unfold e2; omega
  -- the deleted edges
  have split : e2 G S S = e2 G (S \ X) (S \ X) + e2 G X X + 2 * e2 G X N := by
    have h1 : e2 G S S = e2 G (X ∪ (S \ X)) (X ∪ (S \ X)) := by rw [union_sdiff_of_subset hXS]
    have h2 : e2 G X (S \ X) = e2 G X N := by
      unfold e2
      refine sum_congr rfl fun x hx => (sum_subset (filter_subset _ _) fun v hv hvN => ?_).symm
      unfold I
      rw [ite_eq_right]
      exact fun h => hvN (mem_filter.2 ⟨hv, x, hx, h⟩)
    rw [h1, e2_union_self G disjoint_sdiff, h2]; ring
  have nonedges : e2 G X N + ∑ p ∈ P, ((1 - I G p.1 (w p.2)) + (1 - I G p.2 (u p.1)))
      ≤ (X.card : ℤ) * N.card := by
    set f1 : V × V → V × V := fun p => (p.1, w p.2) with hf1
    set f2 : V × V → V × V := fun p => (p.2, u p.1) with hf2
    have i1 : Set.InjOn f1 P := by
      intro p hp q hq h
      simp only [hf1, Prod.mk.injEq] at h
      exact Prod.ext h.1 (m.winj (memP p hp).2.1 (memP q hq).2.1 h.2)
    have i2 : Set.InjOn f2 P := by
      intro p hp q hq h
      simp only [hf2, Prod.mk.injEq] at h
      exact Prod.ext (m.uinj (memP p hp).1 (memP q hq).1 h.2) h.1
    have dis : Disjoint (P.image f1) (P.image f2) := by
      rw [disjoint_left]
      intro a ha hb
      rw [mem_image] at ha hb
      obtain ⟨p, hp, rfl⟩ := ha
      obtain ⟨q, hq, h⟩ := hb
      simp only [hf1, hf2, Prod.mk.injEq] at h
      exact (hw _ (memP p hp).2.1).2.1 (h.2 ▸ (hu _ (memP q hq).1).2.2)
    have sub : P.image f1 ∪ P.image f2 ⊆ X ×ˢ N := by
      intro a ha
      rw [mem_union, mem_image, mem_image] at ha
      rcases ha with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact mem_product.2 ⟨(memP p hp).1, wN _ (memP p hp).2.1⟩
      · exact mem_product.2 ⟨(memP p hp).2.1, uN _ (memP p hp).1⟩
    have le := sum_le_sum_of_subset_of_nonneg (f := fun q : V × V => 1 - I G q.1 q.2) sub
      (fun q _ _ => by have := I_le_one G q.1 q.2; omega)
    rw [sum_union dis, sum_image i1, sum_image i2] at le
    have tot : ∑ q ∈ X ×ˢ N, (1 - I G q.1 q.2) = (X.card : ℤ) * N.card - e2 G X N := by
      rw [sum_sub_distrib, sum_const, card_product, nsmul_eq_mul, mul_one]
      unfold e2
      rw [← sum_product']
      push_cast; ring
    rw [sum_add_distrib]
    simp only [hf1, hf2] at le
    omega
  have inside : e2 G X X = 2 * ∑ p ∈ P, (if ρ p.2 < ρ p.1 then I G p.1 p.2 else 0) := by
    have h1 : e2 G X X = ∑ p ∈ X ×ˢ X, ((if ρ p.2 < ρ p.1 then I G p.1 p.2 else 0)
        + (if ρ p.1 < ρ p.2 then I G p.1 p.2 else 0)) := by
      unfold e2
      rw [← sum_product']
      refine sum_congr rfl fun p hp => ?_
      rw [mem_product] at hp
      rcases lt_trichotomy (ρ p.1) (ρ p.2) with h | h | h
      · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]
      · rw [hρ hp.1 hp.2 h]; simp
      · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    have h2 : ∑ p ∈ X ×ˢ X, (if ρ p.1 < ρ p.2 then I G p.1 p.2 else 0)
        = ∑ p ∈ X ×ˢ X, (if ρ p.2 < ρ p.1 then I G p.1 p.2 else 0) := by
      rw [sum_product, sum_product, sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [I_comm]
    have h3 : ∑ p ∈ P, (if ρ p.2 < ρ p.1 then I G p.1 p.2 else 0)
        = ∑ p ∈ X ×ˢ X, (if ρ p.2 < ρ p.1 then I G p.1 p.2 else 0) := by
      refine sum_subset (filter_subset _ _) fun p hp hpn => ?_
      rw [ite_eq_right]
      exact fun h => hpn (mem_filter.2 ⟨hp, h.le⟩)
    rw [h1, sum_add_distrib, h2, h3]; ring
  have diag : ∑ p ∈ P, (if p.1 = p.2 then (1:ℤ) else 0) = X.card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : P.filter (fun p => p.1 = p.2) = X.image (fun x => (x, x)) := by
      ext p
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hp, h⟩
        exact ⟨p.1, (memP p hp).1, Prod.ext rfl h⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_filter.2 ⟨mem_product.2 ⟨hx, hx⟩, le_refl _⟩, rfl⟩
    rw [this, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  have point : ∑ p ∈ P, ((if ρ p.2 < ρ p.1 then I G p.1 p.2 else 0)
        + (if p.1 = p.2 then (1:ℤ) else 0))
      ≤ ∑ p ∈ P, ((1 - I G p.1 (w p.2)) + (1 - I G p.2 (u p.1))
        + I G p.1 (w p.2) * I G p.2 (u p.1)) := by
    refine sum_le_sum fun p hp => ?_
    have hp' := memP p hp
    by_cases h : p.1 = p.2
    · have a : I G p.1 (w p.2) = 1 := by rw [← h]; simp [I, m.wadj _ hp'.1]
      have b : I G p.2 (u p.1) = 1 := by rw [← h]; simp [I, m.uadj _ hp'.1]
      rw [a, b, h]; simp
    · rw [ite_eq_right h, add_zero]
      have := I_le_one G p.1 p.2
      have a0 := I_nonneg G p.1 (w p.2)
      have a1 := I_le_one G p.1 (w p.2)
      have b0 := I_nonneg G p.2 (u p.1)
      have b1 := I_le_one G p.2 (u p.1)
      split <;> nlinarith
  rw [sum_add_distrib, sum_add_distrib, diag, ← himgc] at point
  have hS : ((S \ X).card : ℤ) = S.card - X.card := by
    have := card_sdiff_add_card_eq_card hXS
    omega
  unfold E2
  rw [hS]
  nlinarith [point, nonedges, inside, split, gain]

/-! ### Gluing (F3, F4) -/

lemma insep_of_cl {G : SimpleGraph V} {k : ℕ} {S P Q J : Finset V} (hPS : P ⊆ S)
    (sep : ∀ a ∈ P, a ∉ Q → ∀ b ∈ Q, b ∉ P → ¬G.Adj a b)
    (hT : Inseparable G k S (P ∩ Q)) (hJ : Inseparable (G ⊔ cl (P ∩ Q)) k P J) :
    Inseparable G k S J := by
  clear sep
  refine ⟨hJ.1.trans hPS, fun U W s hc => ?_⟩
  have s' : Sep (G ⊔ cl (P ∩ Q)) P (U ∩ P) (W ∩ P) := by
    refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
    · ext v
      have h1 := s.mem v
      have h2 : v ∈ P → v ∈ S := fun h => hPS h
      simp only [mem_union, mem_inter]; tauto
    · rw [mem_inter] at ha ha' hb hb'
      have haW : a ∉ W := fun h => ha' ⟨h, ha.2⟩
      have hbU : b ∉ U := fun h => hb' ⟨h, hb.2⟩
      rcases hab with h | ⟨_, hat, hbt⟩
      · exact s.2 a ha.1 haW b hb.1 hbU h
      · rcases hT.2 U W s hc with h | h
        · exact hbU (h hbt)
        · exact haW (h hat)
  have hc' : ((U ∩ P) ∩ (W ∩ P)).card < k := by
    refine (card_le_card fun v hv => ?_).trans_lt hc
    simp only [mem_inter] at hv ⊢; tauto
  exact (hJ.2 _ _ s' hc').imp (fun h => h.trans inter_subset_left)
    (fun h => h.trans inter_subset_left)

/-- F4. -/
lemma glue {G : SimpleGraph V} {S P Q : Finset V} (s : Sep G S P Q) (k : ℕ) :
    E2 G k S + ((k:ℤ) - 1 - (P ∩ Q).card) ^ 2
      ≤ E2 (G ⊔ cl (P ∩ Q)) k P + E2 (G ⊔ cl (P ∩ Q)) k Q := by
  set T := P ∩ Q with hT
  have hcard : ((P.card : ℤ) + Q.card) = S.card + T.card := by
    have := card_union_add_card_inter P Q
    rw [s.1] at this
    exact_mod_cast this.symm
  have key : e2 G S S + e2 (cl T) T T ≤ e2 (G ⊔ cl T) P P + e2 (G ⊔ cl T) Q Q := by
    simp only [e2_ind, ← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have n1 : ∀ c : Prop, [Decidable c] → (0:ℤ) ≤ if c then I (G ⊔ cl T) a b else 0 := by
      intro c _; split
      · exact I_nonneg _ _ _
      · exact le_refl _
    have up : I G a b ≤ I (G ⊔ cl T) a b := by
      unfold I
      by_cases h : G.Adj a b
      · rw [ite_eq_left h, ite_eq_left (show (G ⊔ cl T).Adj a b from Or.inl h)]
      · rw [ite_eq_right h]; split <;> norm_num
    by_cases hTab : a ∈ T ∧ b ∈ T
    · have h := mem_inter.1 (hT ▸ hTab.1)
      have h' := mem_inter.1 (hT ▸ hTab.2)
      rw [ite_eq_left (show a ∈ P ∧ b ∈ P from ⟨h.1, h'.1⟩),
        ite_eq_left (show a ∈ Q ∧ b ∈ Q from ⟨h.2, h'.2⟩), ite_eq_left hTab]
      have aS : a ∈ S := s.left h.1
      have bS : b ∈ S := s.left h'.1
      rw [ite_eq_left (show a ∈ S ∧ b ∈ S from ⟨aS, bS⟩)]
      by_cases hab : a = b
      · subst hab; simp
      · have c : (cl T).Adj a b := ⟨hab, hTab⟩
        have c' : (G ⊔ cl T).Adj a b := Or.inr c
        have i1 : I (cl T) a b = 1 := by unfold I; rw [ite_eq_left c]
        have i2 : I (G ⊔ cl T) a b = 1 := by unfold I; rw [ite_eq_left c']
        have := I_le_one G a b
        omega
    · rw [ite_eq_right hTab, add_zero]
      by_cases hSab : a ∈ S ∧ b ∈ S
      · rw [ite_eq_left hSab]
        by_cases hG : G.Adj a b
        · have : (a ∈ P ∧ b ∈ P) ∨ (a ∈ Q ∧ b ∈ Q) := by
            by_cases haQ : a ∈ Q
            · by_cases haP : a ∈ P
              · rcases (s.mem b).1 hSab.2 with h | h
                · exact Or.inl ⟨haP, h⟩
                · exact Or.inr ⟨haQ, h⟩
              · exact Or.inr ⟨haQ, s.symm.nbr haQ haP hSab.2 hG⟩
            · have haP := ((s.mem a).1 hSab.1).resolve_right haQ
              exact Or.inl ⟨haP, s.nbr haP haQ hSab.2 hG⟩
          rcases this with h | h
          · rw [ite_eq_left h]; have := n1 (a ∈ Q ∧ b ∈ Q); omega
          · rw [ite_eq_left h]; have := n1 (a ∈ P ∧ b ∈ P); omega
        · have : I G a b = 0 := by simp [I, hG]
          rw [this]
          have := n1 (a ∈ P ∧ b ∈ P); have := n1 (a ∈ Q ∧ b ∈ Q); omega
      · rw [ite_eq_right hSab]
        have := n1 (a ∈ P ∧ b ∈ P); have := n1 (a ∈ Q ∧ b ∈ Q); omega
  have hcl : e2 (cl T) T T = (T.card : ℤ) * ((T.card : ℤ) - 1) :=
    e2_clq fun a ha b hb hab => ⟨hab, ha, hb⟩
  have hQP : (P.card : ℤ) = S.card + T.card - Q.card := by omega
  unfold E2
  rw [hQP]
  nlinarith

/-! ### The minimal counterexample and the transfer principle (4.0) -/

/-- Theorem M holds for all graphs with fewer than `n` vertices. -/
def IH (k n : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) (S : Finset V), S.card < n → k - 1 ≤ S.card →
    (∀ K ∈ blocks G k S, Clq G K) → E2 G k S ≤ Psi k (blocks G k S)

lemma Psi_nonneg (k : ℕ) (F : Finset (Finset V)) : 0 ≤ Psi k F :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma transfer {G G' : SimpleGraph V} {k n : ℕ} {S S' : Finset V} (ih : IH (V := V) k n)
    (hlt : S'.card < n)
    (ha : ∀ J, Inseparable G' k S' J → k ≤ J.card → ∃ K ∈ blocks G k S, J ⊆ K)
    (hb : ∀ K ∈ blocks G k S, (K ∩ S').card < k ∨ (K ⊆ S' ∧ Clq G' K)) :
    E2 G' k S' ≤ Psi k ((blocks G k S).filter fun K => K ⊆ S' ∧ Clq G' K)
      + (max ((k:ℤ) - 1 - S'.card) 0) ^ 2 := by
  set Ib := (blocks G k S).filter fun K => K ⊆ S' ∧ Clq G' K with hIb
  by_cases hs : S'.card < k - 1
  · have h1 := E2_le_small G' k S'
    have h2 := Psi_nonneg k Ib
    have h3 : (0:ℤ) ≤ (k:ℤ) - 1 - S'.card := by omega
    rw [max_eq_left h3]; omega
  have hbl : blocks G' k S' = Ib := by
    ext J
    constructor
    · intro hJ
      have hJ' := mem_blocks.1 hJ
      obtain ⟨K, hK, hJK⟩ := ha J hJ'.1 hJ'.2.1
      have hK' := mem_blocks.1 hK
      have hcard : k ≤ (K ∩ S').card :=
        hJ'.2.1.trans (card_le_card (subset_inter hJK hJ'.1.1))
      obtain ⟨hKS, hclq⟩ := (hb K hK).resolve_left (by omega)
      have : K = J := hJ'.2.2 K (inseparable_of_clq hKS hclq) hJK
      rw [hIb, mem_filter]
      exact this ▸ ⟨hK, hKS, hclq⟩
    · intro hJ
      rw [hIb, mem_filter] at hJ
      obtain ⟨hJ, hJS, hclq⟩ := hJ
      have hJ' := mem_blocks.1 hJ
      have hins : Inseparable G' k S' J := inseparable_of_clq hJS hclq
      obtain ⟨L, hL, hJL⟩ := exists_block hins hJ'.2.1
      have hL' := mem_blocks.1 hL
      obtain ⟨K, hK, hLK⟩ := ha L hL'.1 hL'.2.1
      have : K = J := hJ'.2.2 K (mem_blocks.1 hK).1 (hJL.trans hLK)
      have : L = J := Subset.antisymm (this ▸ hLK) hJL
      exact this ▸ hL
  have h := ih G' S' hlt (by omega) (by
    rw [hbl]
    intro K hK
    rw [hIb, mem_filter] at hK
    exact hK.2.2)
  rw [hbl] at h
  have := sq_nonneg (max ((k:ℤ) - 1 - S'.card) 0)
  omega

/-! ### Blocks in a graph without good sets (section 3) -/

/-- The goal: an inseparable set of at least `k` vertices inducing a connected subgraph. -/
def Good (G : SimpleGraph V) (k : ℕ) (S J : Finset V) : Prop :=
  Inseparable G k S J ∧ k ≤ J.card ∧ (G.induce (J : Set V)).Connected

/-- 3.1: in any non-empty family of blocks one is split off by a small separation. -/
lemma exists_leaf {G : SimpleGraph V} {k : ℕ} {S : Finset V} {F : Finset (Finset V)}
    (hF : F ⊆ blocks G k S) (hne : F.Nonempty) (hk : 0 < k) :
    ∃ K ∈ F, ∃ P Q, Sep G S P Q ∧ (P ∩ Q).card < k ∧ K ⊆ P ∧ ∀ K' ∈ F, K' ≠ K → K' ⊆ Q := by
  have B : ∀ K ∈ F, IsBlock G k S K := fun K hK => mem_blocks.1 (hF hK)
  by_cases h2 : F.card < 2
  · obtain ⟨K, hK⟩ := hne
    refine ⟨K, hK, S, ∅, Sep.trivial G S, by simpa using hk, (B K hK).1.1, fun K' hK' h => ?_⟩
    exact absurd (card_le_one.1 (by omega : F.card ≤ 1) K' hK' K hK) h
  -- `Dist E P Q`: a small separation with two distinct members of `E` on opposite sides
  let Dist : Finset (Finset V) → Finset V × Finset V → Prop := fun E p =>
    Sep G S p.1 p.2 ∧ (p.1 ∩ p.2).card < k ∧ ∃ K1 ∈ E, ∃ K2 ∈ E, K1 ≠ K2 ∧ K1 ⊆ p.1 ∧ K2 ⊆ p.2
  have exD : ∀ E ⊆ F, 2 ≤ E.card → ∃ p, Dist E p ∧ ∀ q, Dist E q → (p.1 ∩ p.2).card ≤ (q.1 ∩ q.2).card := by
    intro E hE h2E
    obtain ⟨K1, h1, K2, h2', hne12⟩ := one_lt_card.1 h2E
    have B1 := B K1 (hE h1)
    have B2 := B K2 (hE h2')
    have : ¬ Inseparable G k S (K1 ∪ K2) := by
      intro h
      have e1 := B1.2.2 _ h subset_union_left
      have e2' := B2.2.2 _ h subset_union_right
      exact hne12 (e1.symm.trans e2')
    have : ∃ p : Finset V × Finset V, Dist E p := by
      by_contra hc
      refine this ⟨union_subset B1.1.1 B2.1.1, fun P Q s hs => ?_⟩
      by_contra hPQ
      rw [not_or] at hPQ
      rcases B1.1.2 P Q s hs with a | a <;> rcases B2.1.2 P Q s hs with b | b
      · exact hPQ.1 (union_subset a b)
      · exact hc ⟨(P, Q), s, hs, K1, h1, K2, h2', hne12, a, b⟩
      · exact hc ⟨(P, Q), s, hs, K2, h2', K1, h1, hne12.symm, b, a⟩
      · exact hPQ.2 (union_subset a b)
    obtain ⟨p, hp⟩ := this
    obtain ⟨q, hq, hmin⟩ := exists_min_image (univ.filter (Dist E)) (fun p => (p.1 ∩ p.2).card)
      ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    exact ⟨q, (mem_filter.1 hq).2, fun r hr => hmin r (mem_filter.2 ⟨mem_univ _, hr⟩)⟩
  have descend : ∀ n (P Q L : Finset V), (F.filter (· ⊆ P)).card = n → Sep G S P Q →
      (P ∩ Q).card < k → L ∈ F → L ⊆ Q → (F.filter (· ⊆ P)).Nonempty →
      (∀ P' Q', Sep G S P' Q' → (P' ∩ Q').card < k → ∀ M ∈ F.filter (· ⊆ P),
        (L ⊆ P' ∧ M ⊆ Q') ∨ (M ⊆ P' ∧ L ⊆ Q') → (P ∩ Q).card ≤ (P' ∩ Q').card) →
      ∃ K ∈ F, ∃ P Q, Sep G S P Q ∧ (P ∩ Q).card < k ∧ K ⊆ P ∧ ∀ K' ∈ F, K' ≠ K → K' ⊆ Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro P Q L hn s hs hL hLQ hSP star
      by_cases h1 : (F.filter (· ⊆ P)).card ≤ 1
      · obtain ⟨K, hK⟩ := hSP
        have hK' := mem_filter.1 hK
        refine ⟨K, hK'.1, P, Q, s, hs, hK'.2, fun K' hK'F hne' => ?_⟩
        rcases (B K' hK'F).1.2 P Q s hs with h | h
        · exact absurd (card_le_one.1 h1 K' (mem_filter.2 ⟨hK'F, h⟩) K hK) hne'
        · exact h
      obtain ⟨⟨U0, W0⟩, ⟨sU0, hU0, J10, hJ10, J20, hJ20, hne0, h10, h20⟩, hmin0⟩ :=
        exD (F.filter (· ⊆ P)) (filter_subset _ _) (by omega)
      obtain ⟨U, W, J1, J2, sU, hU, hJ1, hJ2, hne12, h1U, h2W, hLW, hmin⟩ :
          ∃ U W J1 J2 : Finset V, Sep G S U W ∧ (U ∩ W).card < k ∧ J1 ∈ F.filter (· ⊆ P) ∧
            J2 ∈ F.filter (· ⊆ P) ∧ J1 ≠ J2 ∧ J1 ⊆ U ∧ J2 ⊆ W ∧ L ⊆ W ∧
            ∀ q, Dist (F.filter (· ⊆ P)) q → (U ∩ W).card ≤ (q.1 ∩ q.2).card := by
        rcases (B L hL).1.2 U0 W0 sU0 hU0 with h | h
        · refine ⟨W0, U0, J20, J10, sU0.symm, by rwa [inter_comm], hJ20, hJ10, hne0.symm, h20,
            h10, h, fun q hq => ?_⟩
          rw [inter_comm]; exact hmin0 q hq
        · exact ⟨U0, W0, J10, J20, sU0, hU0, hJ10, hJ20, hne0, h10, h20, h, hmin0⟩
      have hJ1' := mem_filter.1 hJ1
      have hJ2' := mem_filter.1 hJ2
      have big : (P ∩ Q).card ≤ ((P ∪ U) ∩ (Q ∩ W)).card := by
        have sc : Sep G S (Q ∩ W) (P ∪ U) := s.symm.corner sU.symm
        by_cases hsm : ((P ∪ U) ∩ (Q ∩ W)).card < k
        · refine star _ _ sc.symm hsm J1 hJ1 (Or.inr ⟨?_, subset_inter hLQ hLW⟩)
          exact h1U.trans subset_union_right
        · omega
      have corner := corner_card P Q U W (s.1.trans sU.1.symm)
      have small : ((P ∩ U) ∩ (Q ∪ W)).card ≤ (U ∩ W).card := by omega
      have s' : Sep G S (P ∩ U) (Q ∪ W) := s.corner sU
      have J2not : ¬ J2 ⊆ P ∩ U := fun h =>
        not_both (B J2 hJ2'.1).2.1 hU (h.trans inter_subset_right) h2W
      have sub : F.filter (· ⊆ P ∩ U) ⊆ F.filter (· ⊆ P) := by
        intro M hM
        rw [mem_filter] at hM ⊢
        exact ⟨hM.1, hM.2.trans inter_subset_left⟩
      have lt : (F.filter (· ⊆ P ∩ U)).card < n := by
        rw [← hn]
        exact card_lt_card ⟨sub, fun h => J2not (mem_filter.1 (h hJ2)).2⟩
      refine ihn _ lt (P ∩ U) (Q ∪ W) J2 rfl s' (by omega) hJ2'.1
        (h2W.trans subset_union_right)
        ⟨J1, mem_filter.2 ⟨hJ1'.1, subset_inter hJ1'.2 h1U⟩⟩ ?_
      intro P' Q' t ht M hM hsides
      have hMF := sub hM
      have hMJ : M ≠ J2 := fun h => J2not (h ▸ (mem_filter.1 hM).2)
      refine small.trans ?_
      rcases hsides with ⟨a, b⟩ | ⟨a, b⟩
      · exact hmin (P', Q') ⟨t, ht, J2, hJ2, M, hMF, hMJ.symm, a, b⟩
      · exact hmin (P', Q') ⟨t, ht, M, hMF, J2, hJ2, hMJ, a, b⟩
  obtain ⟨⟨P, Q⟩, ⟨s, hs, K1, h1, K2, h2', hne12, h1P, h2Q⟩, hmin⟩ :=
    exD F (Subset.refl _) (by omega)
  refine descend _ P Q K2 rfl s hs h2' h2Q ⟨K1, mem_filter.2 ⟨h1, h1P⟩⟩ ?_
  intro P' Q' t ht M hM hsides
  have hM' := mem_filter.1 hM
  have hMK : M ≠ K2 := fun h => not_both (B K2 h2').2.1 hs (h ▸ hM'.2) h2Q
  rcases hsides with ⟨a, b⟩ | ⟨a, b⟩
  · exact hmin (P', Q') ⟨t, ht, K2, h2', M, hM'.1, hMK.symm, a, b⟩
  · exact hmin (P', Q') ⟨t, ht, M, hM'.1, K2, h2', hMK, a, b⟩

/-- Reachability set of `v` inside `K`, as a set of vertices. -/
def reach (G : SimpleGraph V) (K : Finset V) (v : V) : Finset V :=
  K.filter fun w => ∃ (hv : v ∈ (K : Set V)) (hw : w ∈ (K : Set V)),
    (G.induce (K : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩

lemma mem_reach {G : SimpleGraph V} {K : Finset V} {v w : V} (hv : v ∈ K) (hw : w ∈ K) :
    w ∈ reach G K v ↔ (G.induce (K : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  unfold reach
  rw [mem_filter]
  exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hw, hv, hw, h⟩⟩

lemma reach_subset (G : SimpleGraph V) (K : Finset V) (v : V) : reach G K v ⊆ K :=
  filter_subset _ _

lemma self_mem_reach {G : SimpleGraph V} {K : Finset V} {v : V} (hv : v ∈ K) : v ∈ reach G K v :=
  (mem_reach hv hv).2 (.refl _)

lemma reach_eq {G : SimpleGraph V} {K : Finset V} {v w : V} (hv : v ∈ K)
    (h : w ∈ reach G K v) : reach G K w = reach G K v := by
  have hw := reach_subset _ _ _ h
  have h' := (mem_reach hv hw).1 h
  ext z
  by_cases hz : z ∈ K
  · rw [mem_reach hv hz, mem_reach hw hz]
    exact ⟨fun a => h'.trans a, fun a => h'.symm.trans a⟩
  · exact ⟨fun a => absurd (reach_subset _ _ _ a) hz, fun a => absurd (reach_subset _ _ _ a) hz⟩

lemma reach_connected {G : SimpleGraph V} {K : Finset V} {v : V} (hv : v ∈ K) :
    (G.induce (reach G K v : Set V)).Connected := by
  have lift : ∀ (a b : (K : Set V)) (_ : (G.induce (K : Set V)).Walk a b)
      (ha : a.1 ∈ reach G K v), ∃ hb : b.1 ∈ reach G K v,
      (G.induce (reach G K v : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b p
    induction p with
    | nil => exact fun ha => ⟨ha, .refl _⟩
    | @cons a c b hac p ihp =>
      intro ha
      have hc : c.1 ∈ reach G K v :=
        (mem_reach hv c.2).2 (((mem_reach hv a.2).1 ha).trans hac.reachable)
      obtain ⟨hb, hr⟩ := ihp hc
      refine ⟨hb, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr⟩
      exact hac
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨⟨v, self_mem_reach hv⟩, fun w => ?_⟩
  have hw : w.1 ∈ K := reach_subset _ _ _ w.2
  obtain ⟨p⟩ := (mem_reach hv hw).1 w.2
  obtain ⟨_, h⟩ := lift _ _ p (self_mem_reach hv)
  exact h

lemma comp_arith {ι : Type*} (s : Finset ι) (y g : ι → ℤ) (q : ℤ) (hq : 0 ≤ q)
    (h0 : ∀ i ∈ s, 0 ≤ y i) (hyg : ∀ i ∈ s, y i ≤ g i) (hqg : ∀ i ∈ s, q ≤ g i)
    (hsum : q + 1 ≤ ∑ i ∈ s, y i) : q ^ 2 ≤ ∑ i ∈ s, y i * (2 * g i - y i) := by
  have nn : ∀ i ∈ s, 0 ≤ y i * (2 * g i - y i) := fun i hi =>
    mul_nonneg (h0 i hi) (by have := h0 i hi; have := hyg i hi; omega)
  by_cases h : ∃ i ∈ s, q ≤ y i
  · obtain ⟨i, hi, hqy⟩ := h
    refine le_trans ?_ (single_le_sum nn hi)
    have := hyg i hi
    have := hqg i hi
    nlinarith [mul_nonneg (sub_nonneg.2 hqy) (by omega : (0:ℤ) ≤ 2 * g i - y i - q),
      mul_nonneg hq (by omega : (0:ℤ) ≤ g i - q)]
  · push Not at h
    have : ∑ i ∈ s, y i * q ≤ ∑ i ∈ s, y i * (2 * g i - y i) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi)
      have := h i hi
      have := hqg i hi
      omega
    rw [← sum_mul] at this
    nlinarith

lemma e2_card (G : SimpleGraph V) (A : Finset V) :
    e2 G A A = ((A ×ˢ A).filter fun p => G.Adj p.1 p.2).card := by
  rw [card_filter, sum_product]
  push_cast
  rfl

/-- 3.2. -/
lemma block_excess {G : SimpleGraph V} {k : ℕ} {S K X : Finset V}
    (no : ∀ J, ¬ Good G k S J) (hK : IsBlock G k S K) (hXK : X ⊆ K) (hX : X.card ≤ k - 1)
    (hk : 1 ≤ k) : E2 (G ⊔ cl X) k K ≤ 0 := by
  set C := K.image (reach G K) with hC
  have memC : ∀ c ∈ C, ∃ v ∈ K, reach G K v = c := fun c hc => mem_image.1 hc
  have small : ∀ c ∈ C, c.card ≤ k - 1 := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := memC c hc
    by_contra h
    exact no _ ⟨hK.1.mono (reach_subset _ _ _), by omega, reach_connected hv⟩
  have disj : (C : Set (Finset V)).PairwiseDisjoint id := by
    intro c hc d hd hcd
    obtain ⟨v, hv, rfl⟩ := memC c hc
    obtain ⟨w, hw, rfl⟩ := memC d hd
    refine disjoint_left.2 fun z hz hz' => hcd ?_
    exact (reach_eq hv hz).symm.trans (reach_eq hw hz')
  have cover : C.biUnion id = K := by
    ext v
    rw [mem_biUnion]
    constructor
    · rintro ⟨c, hc, hv⟩
      obtain ⟨w, _, rfl⟩ := memC c hc
      exact reach_subset _ _ _ hv
    · exact fun hv => ⟨_, mem_image_of_mem _ hv, self_mem_reach hv⟩
  set y : Finset V → ℤ := fun c => (c \ X).card with hy
  set t : Finset V → ℤ := fun c => (c ∩ X).card with ht
  have yt : ∀ c, (c.card : ℤ) = y c + t c := by
    intro c
    simp only [hy, ht]
    exact_mod_cast (card_sdiff_add_card_inter c X).symm
  have ysum : (K.card : ℤ) = X.card + ∑ c ∈ C, y c := by
    have h1 : ∑ c ∈ C, (c \ X).card = (K \ X).card := by
      have : K \ X = C.biUnion (fun c => c \ X) := by
        ext v
        conv_lhs => rw [← cover]
        simp only [mem_sdiff, mem_biUnion, id]
        constructor
        · rintro ⟨⟨c, hc, hv⟩, hvX⟩; exact ⟨c, hc, hv, hvX⟩
        · rintro ⟨c, hc, hv, hvX⟩; exact ⟨⟨c, hc, hv⟩, hvX⟩
      rw [this, card_biUnion]
      intro a ha b hb hab
      exact (disj ha hb hab).mono sdiff_subset sdiff_subset
    have h2 := card_sdiff_add_card_eq_card hXK
    simp only [hy]
    rw [← Nat.cast_sum, h1]
    omega
  have edges : e2 (G ⊔ cl X) K K ≤ (X.card : ℤ) * ((X.card:ℤ) - 1)
      + ∑ c ∈ C, ((c.card : ℤ) * ((c.card:ℤ) - 1) - t c * (t c - 1)) := by
    -- complete graphs on `X` and on each component, minus their overlap
    have compl : ∀ A : Finset V, ∑ a, ∑ b, (if a ∈ A ∧ b ∈ A then I (cl univ) a b else 0)
        = (A.card : ℤ) * ((A.card:ℤ) - 1) := by
      intro A
      rw [← e2_ind]
      exact e2_clq fun a _ b _ hab => ⟨hab, mem_univ _, mem_univ _⟩
    have each : ∀ c ∈ C, (c.card : ℤ) * ((c.card:ℤ) - 1) - t c * (t c - 1)
        = ∑ a, ∑ b, ((if a ∈ c ∧ b ∈ c then I (cl univ) a b else 0)
          - (if a ∈ c ∩ X ∧ b ∈ c ∩ X then I (cl univ) a b else 0)) := by
      intro c _
      simp only [sum_sub_distrib]
      rw [compl, compl]
    rw [sum_congr rfl each, ← compl X, e2_ind]
    rw [sum_comm (s := C)]
    simp_rw [sum_comm (s := C)]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have nn : ∀ c ∈ C, (0:ℤ) ≤ (if a ∈ c ∧ b ∈ c then I (cl univ) a b else 0)
          - (if a ∈ c ∩ X ∧ b ∈ c ∩ X then I (cl univ) a b else 0) := by
      intro c _
      have := I_nonneg (cl univ) a b
      by_cases h : a ∈ c ∩ X ∧ b ∈ c ∩ X
      · rw [ite_eq_left h, ite_eq_left ⟨(mem_inter.1 h.1).1, (mem_inter.1 h.2).1⟩]; omega
      · rw [ite_eq_right h]; split <;> omega
    have nnX : (0:ℤ) ≤ if a ∈ X ∧ b ∈ X then I (cl univ) a b else 0 := by
      split
      · exact I_nonneg _ _ _
      · exact le_refl _
    have nns := sum_nonneg nn
    split
    · rename_i hab
      conv_lhs => unfold I
      split
      · rename_i h
        have hne : a ≠ b := h.ne
        have one : I (cl univ) a b = 1 := by
          unfold I; rw [ite_eq_left]; exact ⟨hne, mem_univ _, mem_univ _⟩
        by_cases hX' : a ∈ X ∧ b ∈ X
        · rw [ite_eq_left hX']
          change 1 ≤ I (cl univ) a b + _
          omega
        · have hG : G.Adj a b := by
            rcases h with h | h
            · exact h
            · exact absurd h.2 hX'
          have hb : b ∈ reach G K a :=
            (mem_reach hab.1 hab.2).2 (SimpleGraph.Adj.reachable (show (G.induce (K:Set V)).Adj
              ⟨a, hab.1⟩ ⟨b, hab.2⟩ from hG))
          have hc : reach G K a ∈ C := mem_image_of_mem _ hab.1
          have := single_le_sum nn hc
          have hn : ¬(a ∈ reach G K a ∩ X ∧ b ∈ reach G K a ∩ X) := fun q =>
            hX' ⟨(mem_inter.1 q.1).2, (mem_inter.1 q.2).2⟩
          rw [ite_eq_left (show a ∈ reach G K a ∧ b ∈ reach G K a from ⟨self_mem_reach hab.1, hb⟩),
            ite_eq_right hn, one] at this
          rw [ite_eq_right hX']
          simp only [one]
          omega
      · omega
    · omega
  have main : ((k:ℤ) - 1 - X.card) ^ 2 ≤ ∑ c ∈ C, y c * (2 * ((k:ℤ) - 1 - t c) - y c) := by
    have hXk : (X.card : ℤ) ≤ (k:ℤ) - 1 := by omega
    have hKk := hK.2.1
    refine comp_arith C y (fun c => (k:ℤ) - 1 - t c) _ (by omega) ?_ ?_ ?_ (by omega)
    · intro c _; simp [hy]
    · intro c hc
      have := small c hc
      have := yt c
      omega
    · intro c _
      have : (c ∩ X).card ≤ X.card := card_le_card inter_subset_right
      simp only [ht]; omega
  have total : ∑ c ∈ C, ((c.card : ℤ) * ((c.card:ℤ) - 1) - t c * (t c - 1))
      = (2 * (k:ℤ) - 3) * ∑ c ∈ C, y c - ∑ c ∈ C, y c * (2 * ((k:ℤ) - 1 - t c) - y c) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [yt c]; ring
  unfold E2
  rw [ysum]
  nlinarith

/-- Theorem M implies Theorem A (3.3). -/
lemma thmA_of_thmM {G : SimpleGraph V} {k : ℕ} {S : Finset V} (hk : 3 ≤ k)
    (hS : k - 1 ≤ S.card) (no : ∀ J, ¬ Good G k S J)
    (thmM : ∀ (G : SimpleGraph V), (∀ K ∈ blocks G k S, Clq G K) →
      E2 G k S ≤ Psi k (blocks G k S)) : E2 G k S ≤ 0 := by
  let bl : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ ∃ K ∈ blocks G k S, a ∈ K ∧ b ∈ K
      symm := ⟨fun _ _ ⟨h, K, hK, x, y⟩ => ⟨h.symm, K, hK, y, x⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  set H := G ⊔ bl with hH
  have sepH : ∀ P Q, (P ∩ Q).card < k → (Sep H S P Q ↔ Sep G S P Q) := by
    intro P Q hc
    constructor
    · exact fun s => ⟨s.1, fun a ha ha' b hb hb' h => s.2 a ha ha' b hb hb' (Or.inl h)⟩
    · intro s
      refine ⟨s.1, fun a ha ha' b hb hb' h => ?_⟩
      rcases h with h | ⟨_, K, hK, haK, hbK⟩
      · exact s.2 a ha ha' b hb hb' h
      · rcases (mem_blocks.1 hK).1.2 P Q s hc with h | h
        · exact hb' (h hbK)
        · exact ha' (h haK)
  have insH : ∀ J, Inseparable H k S J ↔ Inseparable G k S J := by
    intro J
    unfold Inseparable
    exact and_congr_right fun _ => forall_congr' fun P => forall_congr' fun Q =>
      ⟨fun h s hc => h ((sepH P Q hc).2 s) hc, fun h s hc => h ((sepH P Q hc).1 s) hc⟩
  have blH : blocks H k S = blocks G k S := by
    unfold blocks
    refine filter_congr fun K _ => ?_
    unfold IsBlock
    simp only [insH]
  have clqH : ∀ K ∈ blocks H k S, Clq H K := by
    intro K hK a ha b hb hab
    exact Or.inr ⟨hab, K, blH ▸ hK, ha, hb⟩
  have hM := thmM H clqH
  rw [blH] at hM
  set N : Finset V → Finset (V × V) := fun K =>
    (K ×ˢ K).filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 with hN
  have addN : ∀ K ∈ blocks G k S, ((K.card:ℤ) - k + 1) ^ 2 = E2 G k K + (N K).card := by
    intro K hK
    have c : Clq H K := clqH K (blH ▸ hK)
    have h1 := E2_clq c k
    have h2 : e2 H K K = e2 G K K + (N K).card := by
      rw [e2_card, e2_card]
      norm_cast
      rw [← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_union, mem_filter, hN]
        constructor
        · rintro ⟨hp, h⟩
          by_cases g : G.Adj p.1 p.2
          · exact Or.inl ⟨hp, g⟩
          · exact Or.inr ⟨hp, h.ne, g⟩
        · rintro (⟨hp, g⟩ | ⟨hp, ne, _⟩)
          · exact ⟨hp, Or.inl g⟩
          · exact ⟨hp, c _ (mem_product.1 hp).1 _ (mem_product.1 hp).2 ne⟩
      · rw [hN]
        exact disjoint_filter.2 fun p _ g h => h.2 g
    have h3 : E2 H k K = E2 G k K + (N K).card := by
      unfold E2; rw [h2]; ring
    rw [← h3, h1]; ring
  have addS : e2 H S S = e2 G S S + ((blocks G k S).biUnion N).card := by
    rw [e2_card, e2_card]
    norm_cast
    rw [← card_union_of_disjoint]
    · congr 1
      ext p
      simp only [mem_union, mem_filter, mem_biUnion, hN, mem_product]
      constructor
      · rintro ⟨hp, h⟩
        by_cases g : G.Adj p.1 p.2
        · exact Or.inl ⟨hp, g⟩
        · rcases h with h | ⟨ne, K, hK, a, b⟩
          · exact absurd h g
          · exact Or.inr ⟨K, hK, ⟨a, b⟩, ne, g⟩
      · rintro (⟨hp, g⟩ | ⟨K, hK, ⟨a, b⟩, ne, g⟩)
        · exact ⟨hp, Or.inl g⟩
        · have KS := (mem_blocks.1 hK).1.1
          exact ⟨⟨KS a, KS b⟩, Or.inr ⟨ne, K, hK, a, b⟩⟩
    · refine disjoint_left.2 fun p hp h => ?_
      obtain ⟨K, _, hK⟩ := mem_biUnion.1 h
      exact (mem_filter.1 hK).2.2 (mem_filter.1 hp).2
  have charge : ∀ n, ∀ F ⊆ blocks G k S, F.card = n →
      ∑ K ∈ F, (E2 G k K + (N K).card) ≤ (F.biUnion N).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro F hF hn
      rcases F.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨K, hK, P, Q, s, hs, hKP, hrest⟩ := exists_leaf hF hne (by omega)
      set X := K ∩ (P ∩ Q) with hX
      have KB := mem_blocks.1 (hF hK)
      have hXc : X.card ≤ k - 1 := by
        have : X.card ≤ (P ∩ Q).card := card_le_card inter_subset_right
        omega
      have leaf := block_excess (X := X) no KB inter_subset_left hXc (by omega)
      have e : E2 (G ⊔ cl X) k K = E2 G k K + (N K ∩ (X ×ˢ X)).card := by
        have h2 : e2 (G ⊔ cl X) K K = e2 G K K + (N K ∩ (X ×ˢ X)).card := by
          rw [e2_card, e2_card]
          norm_cast
          rw [← card_union_of_disjoint]
          · congr 1
            ext p
            simp only [mem_union, mem_filter, mem_inter, hN, mem_product, SimpleGraph.sup_adj,
              cl_adj]
            by_cases g : G.Adj p.1 p.2
            · simp [g, g.ne]
            · simp only [g, false_or, and_false, not_false_eq_true, and_true]
              tauto
          · refine disjoint_left.2 fun p hp h => ?_
            exact (mem_filter.1 (mem_inter.1 h).1).2.2 (mem_filter.1 hp).2
        unfold E2; rw [h2]; ring
      have rest := ih (F.erase K).card (hn ▸ card_erase_lt_of_mem hK) (F.erase K)
        ((erase_subset _ _).trans hF) rfl
      have inter : N K ∩ (F.erase K).biUnion N ⊆ N K ∩ (X ×ˢ X) := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_inter.1 hp
        obtain ⟨K', hK', h3⟩ := mem_biUnion.1 h2
        rw [mem_erase] at hK'
        have K'Q := hrest K' hK'.2 hK'.1
        have a := mem_product.1 (mem_filter.1 h1).1
        have b := mem_product.1 (mem_filter.1 h3).1
        refine mem_inter.2 ⟨h1, mem_product.2 ⟨?_, ?_⟩⟩
        · exact mem_inter.2 ⟨a.1, mem_inter.2 ⟨hKP a.1, K'Q b.1⟩⟩
        · exact mem_inter.2 ⟨a.2, mem_inter.2 ⟨hKP a.2, K'Q b.2⟩⟩
      have hU : F.biUnion N = N K ∪ (F.erase K).biUnion N := by
        conv_lhs => rw [← insert_erase hK]
        rw [biUnion_insert]
      have cu := card_union_add_card_inter (N K) ((F.erase K).biUnion N)
      have ci := card_le_card inter
      rw [← sum_erase_add _ _ hK, hU]
      omega
  have ch := charge _ (blocks G k S) (Subset.refl _) rfl
  have psi : Psi k (blocks G k S) = ∑ K ∈ blocks G k S, (E2 G k K + (N K).card) :=
    sum_congr rfl addN
  have hE : E2 H k S = E2 G k S + ((blocks G k S).biUnion N).card := by
    unfold E2; rw [addS]; ring
  omega

end

end CIS
