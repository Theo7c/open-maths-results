/-
Sections 6 and 7: the two side graphs and their blocks.
AI-written. Apache 2.0.
-/
import CIS.Counter

set_option linter.unusedSectionVars false

namespace CIS

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {k : ℕ} {S A B : Finset V}

/-! ### 6.0 Links and corners, relative to `(A, B)` -/

/-- The `P`-link of `(P, Q)`. -/
def Pl (A B P Q : Finset V) : Finset V := (A ∩ B) ∩ (P \ Q)

/-- The `A`-link of `(P, Q)`. -/
def Al (A B P Q : Finset V) : Finset V := (A \ B) ∩ (P ∩ Q)

/-- `(P, Q)` is `A`-dominant. -/
def Dom (A B P Q : Finset V) : Prop :=
  (Pl A B P Q).card ≤ (Al A B P Q).card ∧ (Pl A B Q P).card ≤ (Al A B P Q).card

lemma Pl_comm (A B P Q : Finset V) : Pl B A P Q = Pl A B P Q := by
  unfold Pl; rw [inter_comm B A]

lemma Al_comm (A B P Q : Finset V) : Al A B Q P = Al A B P Q := by
  unfold Al; rw [inter_comm Q P]

lemma Dom_swap {A B P Q : Finset V} : Dom A B Q P ↔ Dom A B P Q := by
  unfold Dom; rw [Al_comm]; exact and_comm

/-- `(A, B)` is a proper separation of least order, of order at most `k - 2`. -/
structure Setting (G : SimpleGraph V) (k : ℕ) (S A B : Finset V) : Prop extends Cex G k S where
  min : MinSep G S A B
  small : (A ∩ B).card ≤ k - 2

lemma Setting.symm (h : Setting G k S A B) : Setting G k S B A :=
  ⟨h.toCex, h.min.symm, by rw [inter_comm]; exact h.small⟩

lemma Setting.sep (h : Setting G k S A B) : Sep G S A B := h.min.1

lemma Setting.aLt (h : Setting G k S A B) : (A ∩ B).card < k := by
  have := h.small; have := h.hk; omega

/-- The order of `(P, Q)` and of `(A, B)` in terms of links. -/
lemma order_ab {P Q : Finset V} (s : Sep G S P Q) (t : Sep G S A B) :
    (A ∩ B).card = (Pl A B P Q).card + (Pl A B Q P).card + ((A ∩ B) ∩ (P ∩ Q)).card := by
  unfold Pl
  zify
  simp only [card_ind, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have h1 := s.mem v
  have h2 := t.mem v
  have h3 : v ∈ A → v ∈ S := fun c => t.left c
  by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> by_cases c : v ∈ P <;> by_cases d : v ∈ Q <;>
    simp [a, b, c, d] at h1 h2 h3 ⊢
  all_goals simp [h3] at h1 h2

lemma order_pq {P Q : Finset V} (s : Sep G S P Q) (t : Sep G S A B) :
    (P ∩ Q).card = (Al A B P Q).card + (Al B A P Q).card + ((A ∩ B) ∩ (P ∩ Q)).card := by
  unfold Al
  zify
  simp only [card_ind, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have h1 := s.mem v
  have h2 := t.mem v
  have h3 : v ∈ P → v ∈ S := fun c => s.left c
  by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> by_cases c : v ∈ P <;> by_cases d : v ∈ Q <;>
    simp [a, b, c, d] at h1 h2 h3 ⊢
  all_goals simp [h3] at h1 h2

/-- 6.1. -/
lemma nondom (h : Setting G k S A B) {P Q : Finset V} (s : Sep G S P Q) (nd : ¬ Dom A B P Q)
    (le : (Pl A B P Q).card ≤ (Pl A B Q P).card) :
    (Al A B P Q).card < (Pl A B Q P).card ∧ (A \ B) ∩ (P \ Q) = ∅ := by
  have h1 : (Al A B P Q).card < (Pl A B Q P).card := by
    unfold Dom at nd; omega
  refine ⟨h1, ?_⟩
  by_contra ne
  replace ne := nonempty_iff_ne_empty.2 ne
  have c : Sep G S (A ∩ P) (B ∪ Q) := h.sep.corner s
  have card : ((A ∩ P) ∩ (B ∪ Q)).card
      = (Pl A B P Q).card + ((A ∩ B) ∩ (P ∩ Q)).card + (Al A B P Q).card := by
    unfold Pl Al
    zify
    simp only [card_ind, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> by_cases c : v ∈ P <;> by_cases d : v ∈ Q <;>
      simp [a, b, c, d]
  have pr : Proper (A ∩ P) (B ∪ Q) := by
    constructor
    · obtain ⟨v, hv⟩ := ne
      simp only [mem_inter, mem_sdiff] at hv
      exact ⟨v, by simp only [mem_sdiff, mem_inter, mem_union]; tauto⟩
    · obtain ⟨v, hv⟩ := h.min.2.1.2
      rw [mem_sdiff] at hv
      exact ⟨v, by simp only [mem_sdiff, mem_inter, mem_union]; tauto⟩
  have m := h.min.2.2 _ _ c pr
  have := order_ab s h.sep
  omega

/-- Vertices of `A` on the `A`-side of a small non-dominant separation. -/
lemma nondom_card {P Q K : Finset V} (s : Sep G S P Q) (t : Sep G S A B)
    (e : (A \ B) ∩ (P \ Q) = ∅) (KA : K ⊆ A) (KP : K ⊆ P) :
    K.card ≤ (Pl A B P Q).card + ((A ∩ B) ∩ (P ∩ Q)).card + (Al A B P Q).card := by
  have sub : K ⊆ Pl A B P Q ∪ ((A ∩ B) ∩ (P ∩ Q)) ∪ Al A B P Q := by
    intro v hv
    have a := KA hv
    have p := KP hv
    have : v ∉ (A \ B) ∩ (P \ Q) := by rw [e]; exact notMem_empty _
    unfold Pl Al
    simp only [mem_union, mem_inter, mem_sdiff] at this ⊢
    tauto
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have := card_union_le (Pl A B P Q) ((A ∩ B) ∩ (P ∩ Q))
  omega

/-- 6.2: every small proper separation is `A`-dominant or `B`-dominant. -/
lemma dom_or_aux (h : Setting G k S A B) {P Q : Finset V} (s : Sep G S P Q) (pr : Proper P Q)
    (sm : (P ∩ Q).card < k) (le : (Pl A B P Q).card ≤ (Pl A B Q P).card)
    (nA : ¬ Dom A B P Q) (nB : ¬ Dom B A P Q) : False := by
  obtain ⟨la, eA⟩ := nondom h s nA le
  obtain ⟨lb, eB⟩ := nondom h.symm s nB (by simp only [Pl_comm A B]; exact le)
  rw [Pl_comm] at lb
  set X := P \ Q with hX
  have XPl : X = Pl A B P Q := by
    ext v
    have a : v ∉ (A \ B) ∩ (P \ Q) := by rw [eA]; exact notMem_empty _
    have b : v ∉ (B \ A) ∩ (P \ Q) := by rw [eB]; exact notMem_empty _
    have c : v ∈ P → v ∈ A ∨ v ∈ B := fun q => (h.sep.mem v).1 (s.left q)
    unfold Pl
    simp only [hX, mem_inter, mem_sdiff] at a b ⊢
    tauto
  have m := h.min.2.2 _ _ s pr
  have o1 := order_ab s h.sep
  have o2 := order_pq s h.sep
  have Xc : X.card = (Pl A B P Q).card := by rw [XPl]
  have XAB : X ⊆ A ∩ B := by rw [XPl]; exact inter_subset_left
  have c1 : X.card ≤ (A \ B).card := by
    have : (Al A B P Q).card ≤ (A \ B).card := card_le_card inter_subset_left
    omega
  have c2 : X.card ≤ (B \ A).card := by
    have : (Al B A P Q).card ≤ (B \ A).card := card_le_card inter_subset_left
    omega
  obtain ⟨u, w, mt⟩ := matched_of h.min XAB c1 c2
  have avoid : ∀ K ∈ blocks G k S, Disjoint K X := by
    intro K hK
    refine disjoint_left.2 fun x xK xX => ?_
    have hB := h.toCex.blockSet hK
    have KP : K ⊆ P := (hB.1.2 P Q s sm).resolve_right fun c => (mem_sdiff.1 xX).2 (c xK)
    have a := h.aLt
    have kc := hB.2.1
    rcases hB.1.2 A B h.sep h.aLt with KA | KB
    · have := nondom_card s h.sep eA KA KP
      omega
    · have := nondom_card s h.sep.symm eB KB KP
      rw [Pl_comm, inter_comm B A] at this
      omega
  have := h.toCex.nb_large mt h.aLt pr.1 avoid
  have sub : Nb G S X ⊆ P ∩ Q := by
    refine Nb_subset_of fun x hx v hv hv' hxv => ?_
    rw [hX, mem_sdiff] at hx
    have vP := s.nbr hx.1 hx.2 hv hxv
    refine mem_inter.2 ⟨vP, ?_⟩
    by_contra c
    exact hv' (mem_sdiff.2 ⟨vP, c⟩)
  have := card_le_card sub
  omega

lemma dom_or (h : Setting G k S A B) {P Q : Finset V} (s : Sep G S P Q) (pr : Proper P Q)
    (sm : (P ∩ Q).card < k) : Dom A B P Q ∨ Dom B A P Q := by
  by_contra c
  rw [not_or] at c
  rcases le_total (Pl A B P Q).card (Pl A B Q P).card with le | le
  · exact dom_or_aux h s pr sm le c.1 c.2
  · exact dom_or_aux h s.symm pr.symm (by rwa [inter_comm]) le (fun d => c.1 (Dom_swap.1 d))
      (fun d => c.2 (Dom_swap.1 d))

/-! ### 6.3 The sets `L` and the choices -/

/-- `S_A`: small proper separations that are not `A`-dominant, with `[P] ≤ [Q]`. -/
def SS (G : SimpleGraph V) (k : ℕ) (S A B P Q : Finset V) : Prop :=
  Sep G S P Q ∧ Proper P Q ∧ (P ∩ Q).card < k ∧ ¬ Dom A B P Q ∧
    (Pl A B P Q).card ≤ (Pl A B Q P).card

/-- `L_A`. -/
def Lk (G : SimpleGraph V) (k : ℕ) (S A B : Finset V) : Finset V :=
  univ.filter fun v => ∃ P Q, SS G k S A B P Q ∧ v ∈ Pl A B P Q

lemma mem_Lk {v : V} : v ∈ Lk G k S A B ↔ ∃ P Q, SS G k S A B P Q ∧ v ∈ Pl A B P Q := by
  simp [Lk]

lemma Lk_sub : Lk G k S A B ⊆ A ∩ B := by
  intro v hv
  obtain ⟨P, Q, _, h⟩ := mem_Lk.1 hv
  exact (mem_inter.1 h).1

lemma Lk_sub' : Lk G k S B A ⊆ A ∩ B := by
  rw [inter_comm]; exact Lk_sub

/-- A member of `S_B` is `A`-dominant, its `BP`-corner is empty, and `[B] < [Q]`. -/
lemma SB_facts (h : Setting G k S A B) {P Q : Finset V} (hs : SS G k S B A P Q) :
    Dom A B P Q ∧ (B \ A) ∩ (P \ Q) = ∅ ∧ (Al B A P Q).card < (Pl A B Q P).card := by
  obtain ⟨s, pr, sm, nd, le⟩ := hs
  have := nondom h.symm s nd le
  rw [Pl_comm] at this
  exact ⟨(dom_or h s pr sm).resolve_right nd, this.2, this.1⟩

/-- What is needed about `X_A`, `Y_A` and their representatives. -/
structure Side (G : SimpleGraph V) (k : ℕ) (S A B : Finset V) where
  X : Finset V
  Y : Finset V
  Lam : Finset V
  u : V → V
  w : V → V
  rx : V → ℕ
  ry : V → ℕ
  Ycard : Y.card = X.card
  XL : X ⊆ Lk G k S B A
  Xsub : X ⊆ A ∩ B
  Ysub : Y ⊆ A ∩ B
  disj : Disjoint X Y
  noedge : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y
  Lsub : Lam ⊆ B \ A
  bound : Lam.card + (A ∩ B).card ≤ (k - 1) + X.card
  eq5 : 0 < X.card → X.card + (k - 1) = (A ∩ B).card + Lam.card
  nbrL : ∀ v ∈ Lk G k S B A, ((B \ A).filter (G.Adj v)).card ≤ Lam.card
  nbrX : ∀ v ∈ X, ∀ n ∈ B \ A, G.Adj v n → n ∈ Lam
  uinj : Set.InjOn u X
  umem : ∀ x ∈ X, u x ∈ Lam ∧ G.Adj x (u x)
  winj : Set.InjOn w Y
  wmem : ∀ y ∈ Y, w y ∈ B \ A
  wadj : ∀ y ∈ Y, y ∈ Lk G k S B A → G.Adj y (w y)
  wout : ∀ y ∈ Y, y ∉ Lk G k S B A → w y ∈ Lam
  rx_range : ∀ x ∈ X, 1 ≤ rx x ∧ rx x ≤ X.card
  rx_inj : Set.InjOn rx X
  rx_last : ∀ a ∈ X, ∀ b ∈ X, a ∉ Lk G k S A B → b ∈ Lk G k S A B → rx a < rx b
  ry_range : ∀ y ∈ Y, 1 ≤ ry y ∧ ry y ≤ X.card
  ry_inj : Set.InjOn ry Y
  ry_first : ∀ a ∈ Y, ∀ b ∈ Y, a ∉ Lk G k S B A → b ∈ Lk G k S B A → ry a < ry b
  ry_last : ∀ a ∈ Y, ∀ b ∈ Y, w a ∈ Lam → w b ∉ Lam → ry a < ry b
  sepd : X.Nonempty → ∃ U W, SS G k S B A U W ∧ X ⊆ U \ W ∧ Y ⊆ W \ U ∧
    (A ∩ U ∩ W).card + X.card ≤ k - 2 ∧ X.card ≤ (Pl A B U W).card ∧ X.card ≤ (Pl A B W U).card

/-- 6.4 and 6.5: the choices can be made. -/
lemma exists_side (h : Setting G k S A B) : Nonempty (Side G k S A B) := by
  have hk := h.hk
  have asm := h.small
  by_cases ne : (Lk G k S B A).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne
    refine ⟨{
      X := ∅, Y := ∅, Lam := ∅, u := id, w := id, rx := fun _ => 0, ry := fun _ => 0
      Ycard := rfl, XL := empty_subset _, Xsub := empty_subset _, Ysub := empty_subset _
      disj := disjoint_empty_left _, noedge := by simp, Lsub := empty_subset _
      bound := by simp only [card_empty]; omega, eq5 := by simp
      nbrL := fun v hv => by rw [ne] at hv; exact absurd hv (notMem_empty _)
      nbrX := by simp, uinj := by simp, umem := by simp, winj := by simp, wmem := by simp
      wadj := by simp, wout := by simp, rx_range := by simp, rx_inj := by simp
      rx_last := by simp, ry_range := by simp, ry_inj := by simp, ry_first := by simp
      ry_last := by simp, sepd := by simp }⟩
  -- choose a member of `S_B` with non-empty `U`-link and largest `B`-link
  set Cands := univ.filter (fun p : Finset V × Finset V =>
    SS G k S B A p.1 p.2 ∧ (Pl A B p.1 p.2).Nonempty) with hC
  have cne : Cands.Nonempty := by
    obtain ⟨v, hv⟩ := ne
    obtain ⟨P, Q, hs, hv⟩ := mem_Lk.1 hv
    rw [Pl_comm] at hv
    exact ⟨(P, Q), mem_filter.2 ⟨mem_univ _, hs, v, hv⟩⟩
  obtain ⟨⟨U, W⟩, hUW, hmax⟩ := exists_max_image Cands (fun p => (Al B A p.1 p.2).card) cne
  obtain ⟨_, hs, lne⟩ := mem_filter.1 hUW
  dsimp only at hs lne hmax
  obtain ⟨dom, eBP, ltQ⟩ := SB_facts h hs
  have s := hs.1
  have sm := hs.2.2.1
  set Lam := Al B A U W with hLam
  have Lsub : Lam ⊆ B \ A := inter_subset_left
  -- 6.4 (ii)
  have nbr_link : ∀ P Q : Finset V, Sep G S P Q → (B \ A) ∩ (P \ Q) = ∅ → ∀ v ∈ Pl A B P Q,
      ∀ n ∈ B \ A, G.Adj v n → n ∈ Al B A P Q := by
    intro P Q s e v hv n hn hvn
    have hv' := mem_sdiff.1 (mem_inter.1 hv).2
    have nP := s.nbr hv'.1 hv'.2 (h.sep.right (mem_sdiff.1 hn).1) hvn
    refine mem_inter.2 ⟨hn, mem_inter.2 ⟨nP, ?_⟩⟩
    by_contra c
    have : n ∈ (B \ A) ∩ (P \ Q) := mem_inter.2 ⟨hn, mem_sdiff.2 ⟨nP, c⟩⟩
    rw [e] at this
    exact notMem_empty _ this
  -- 6.4 (i), (iii), (iv)
  have o1 := order_ab s h.sep
  have o2 := order_pq s h.sep
  have ltQ : Lam.card < (Pl A B W U).card := ltQ
  have o2 : (U ∩ W).card = Lam.card + (Al A B U W).card + ((A ∩ B) ∩ (U ∩ W)).card := by
    rw [o2, hLam]; omega
  have d1 := dom.1
  have d2 := dom.2
  have b1 : 1 ≤ Lam.card := by
    obtain ⟨v, hv⟩ := lne
    have vAB : v ∈ A ∩ B := (mem_inter.1 hv).1
    have BA : (1:ℕ) ≤ (B \ A).card := card_pos.2 h.min.2.1.2
    obtain ⟨f, _, hf⟩ := matching (X := {v}) h.min.symm
      (by rw [singleton_subset_iff, inter_comm]; exact vAB) (by simpa using BA)
    have := hf v (mem_singleton_self _)
    exact card_pos.2 ⟨_, nbr_link U W s eBP v hv _ this.1 this.2⟩
  set x := Lam.card + (A ∩ B).card - (k - 1) with hx
  have AUW : (A ∩ U ∩ W).card = (Al A B U W).card + ((A ∩ B) ∩ (U ∩ W)).card := by
    unfold Al
    zify
    simp only [card_ind, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ W <;>
      simp [a, b, c, d]
  have xU : x ≤ (Pl A B U W).card := by omega
  have xW : x ≤ (Pl A B W U).card := by omega
  have xiv : (A ∩ U ∩ W).card + x ≤ k - 2 := by omega
  have xlam : x ≤ Lam.card := by omega
  obtain ⟨X, XU, Xc⟩ := exists_subset_card_eq xU
  obtain ⟨Y, YW, Yc⟩ := exists_subset_card_eq xW
  have XAB : X ⊆ A ∩ B := XU.trans inter_subset_left
  have YAB : Y ⊆ A ∩ B := YW.trans inter_subset_left
  have XUW : X ⊆ U \ W := XU.trans inter_subset_right
  have YWU : Y ⊆ W \ U := YW.trans inter_subset_right
  have XL : X ⊆ Lk G k S B A := fun v hv =>
    mem_Lk.2 ⟨U, W, hs, by rw [Pl_comm]; exact XU hv⟩
  have xBA : x ≤ (B \ A).card := xlam.trans (card_le_card Lsub)
  -- 6.4 (v)
  have nbrL : ∀ v ∈ Lk G k S B A, ((B \ A).filter (G.Adj v)).card ≤ Lam.card := by
    intro v hv
    obtain ⟨P, Q, hs', hv⟩ := mem_Lk.1 hv
    rw [Pl_comm] at hv
    have le := hmax (P, Q) (mem_filter.2 ⟨mem_univ _, hs', v, hv⟩)
    refine (card_le_card fun n hn => ?_).trans le
    rw [mem_filter] at hn
    exact nbr_link P Q hs'.1 (SB_facts h hs').2.1 v hv n hn.1 hn.2
  -- 6.5
  obtain ⟨u, ui, um⟩ := matching (X := X) h.min.symm (by rwa [inter_comm])
    (by rw [Xc]; exact xBA)
  have uLam : ∀ a ∈ X, u a ∈ Lam ∧ G.Adj a (u a) := fun a ha =>
    ⟨nbr_link U W s eBP a (XU ha) _ (um a ha).1 (um a ha).2, (um a ha).2⟩
  set YL := Y ∩ Lk G k S B A with hYL
  obtain ⟨w0, wi, wm⟩ := matching (X := YL) h.min.symm
    (by rw [inter_comm]; exact inter_subset_left.trans YAB)
    ((card_le_card inter_subset_left).trans (by rw [Yc]; exact xBA))
  set free := X.image u \ YL.image w0 with hfree
  have room : (Y \ YL).card ≤ free.card := by
    have h1 : (X.image u).card = x := by rw [card_image_of_injOn ui, Xc]
    have h2 : (YL.image w0).card ≤ YL.card := card_image_le
    have h3 := card_sdiff_add_card_eq_card (inter_subset_left : YL ⊆ Y)
    have h4 := le_card_sdiff (YL.image w0) (X.image u)
    rw [← hfree] at h4
    have h5 : (Y \ YL).card + YL.card = x := h3.trans Yc
    omega
  obtain ⟨emb⟩ : Nonempty ((Y \ YL : Finset V) ↪ free) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact room)
  set w : V → V := fun v => if c : v ∈ Y \ YL then (emb ⟨v, c⟩).1 else w0 v with hw
  have wL : ∀ y ∈ Y, y ∈ Lk G k S B A → w y = w0 y ∧ y ∈ YL := by
    intro y hy hl
    have : y ∈ YL := mem_inter.2 ⟨hy, hl⟩
    have n : y ∉ Y \ YL := fun c => (mem_sdiff.1 c).2 this
    exact ⟨by simp only [hw, dite_eq_right n], this⟩
  have wN : ∀ y ∈ Y, y ∉ Lk G k S B A → ∃ c : y ∈ Y \ YL, w y = (emb ⟨y, c⟩).1 := by
    intro y hy hl
    have c : y ∈ Y \ YL := mem_sdiff.2 ⟨hy, fun q => hl (mem_inter.1 q).2⟩
    exact ⟨c, by simp only [hw, dite_eq_left c]⟩
  have freeLam : free ⊆ Lam := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_sdiff.1 hv).1
    exact (uLam a ha).1
  have winj : Set.InjOn w Y := by
    intro a ha b hb e
    have nf : ∀ (p : (Y \ YL : Finset V)) (b : V), b ∈ YL → (emb p).1 ≠ w0 b := by
      intro p b hb e
      exact (mem_sdiff.1 (emb p).2).2 (e ▸ mem_image_of_mem _ hb)
    by_cases la : a ∈ Lk G k S B A <;> by_cases lb : b ∈ Lk G k S B A
    · obtain ⟨e1, m1⟩ := wL a ha la
      obtain ⟨e2', m2⟩ := wL b hb lb
      exact wi m1 m2 (e1.symm.trans (e.trans e2'))
    · obtain ⟨e1, m1⟩ := wL a ha la
      obtain ⟨c, e2'⟩ := wN b hb lb
      exact absurd (e2'.symm.trans (e.symm.trans e1)) (nf _ _ m1)
    · obtain ⟨c, e1⟩ := wN a ha la
      obtain ⟨e2', m2⟩ := wL b hb lb
      exact absurd (e1.symm.trans (e.trans e2')) (nf _ _ m2)
    · obtain ⟨c1, e1⟩ := wN a ha la
      obtain ⟨c2, e2'⟩ := wN b hb lb
      have := emb.injective (Subtype.ext (e1.symm.trans (e.trans e2')))
      exact congrArg Subtype.val this
  obtain ⟨rx, rxr, rxi, rxm⟩ := exists_rank X (fun v => if v ∈ Lk G k S A B then 1 else 0)
  obtain ⟨ry, ryr, ryi, rym⟩ := exists_rank Y
    (fun v => if v ∉ Lk G k S B A then 0 else if w v ∈ Lam then 1 else 2)
  have wout : ∀ y ∈ Y, y ∉ Lk G k S B A → w y ∈ Lam := by
    intro y hy hl
    obtain ⟨c, e⟩ := wN y hy hl
    exact e ▸ freeLam (emb ⟨y, c⟩).2
  have XY : Disjoint X Y := disjoint_left.2 fun v a b =>
    (mem_sdiff.1 (XUW a)).2 (mem_sdiff.1 (YWU b)).1
  refine ⟨{
    X := X, Y := Y, Lam := Lam, u := u, w := w, rx := rx, ry := ry
    Ycard := by omega, XL := XL, Xsub := XAB, Ysub := YAB, disj := XY
    noedge := fun a ha b hb c => ?_
    Lsub := Lsub, bound := by omega, eq5 := by omega, nbrL := nbrL
    nbrX := fun v hv n hn c => nbr_link U W s eBP v (XU hv) n hn c
    uinj := ui, umem := uLam, winj := winj
    wmem := fun y hy => ?_, wadj := fun y hy hl => ?_, wout := wout
    rx_range := rxr, rx_inj := rxi
    rx_last := fun a ha b hb na lb => rxm a ha b hb (by simp [na, lb])
    ry_range := fun y hy => by have := ryr y hy; omega
    ry_inj := ryi
    ry_first := fun a ha b hb na lb => rym a ha b hb (by
      simp only [na, not_false_eq_true, ite_true, lb, not_true, ite_false]
      split <;> omega)
    ry_last := fun a ha b hb la lb => rym a ha b hb (by
      have : b ∈ Lk G k S B A := by_contra fun c => lb (wout b hb c)
      simp only [this, not_true, ite_false, lb, la, ite_true]
      split <;> omega)
    sepd := fun _ => ⟨U, W, hs, XUW, YWU, by omega, by omega, by omega⟩ }⟩
  · have a' := mem_sdiff.1 (XUW ha)
    have b' := mem_sdiff.1 (YWU hb)
    exact s.2 a a'.1 a'.2 b b'.1 b'.2 c
  · by_cases hl : y ∈ Lk G k S B A
    · obtain ⟨e, m⟩ := wL y hy hl
      exact e ▸ (wm y m).1
    · exact Lsub (wout y hy hl)
  · obtain ⟨e, m⟩ := wL y hy hl
    exact e ▸ (wm y m).2

/-! ### 6.6, 6.7 The graphs `G_A` and `G_A*` -/

variable (s : Side G k S A B)

/-- `F_A`. -/
def Fset : Finset (V × V) :=
  (s.X ×ˢ s.Y).filter fun p => G.Adj p.1 (s.w p.2) ∧
    (p.2 ∈ Lk G k S B A → G.Adj p.2 (s.u p.1)) ∧ s.rx p.1 + s.ry p.2 ≤ s.X.card + 1 ∧
    p.1 ∉ Lk G k S A B ∧ p.2 ∉ Lk G k S A B

def GA : SimpleGraph V := G ⊔ SimpleGraph.fromRel fun a b => (a, b) ∈ Fset s

lemma mem_Fset {p : V × V} (hp : p ∈ Fset s) : p.1 ∈ s.X ∧ p.2 ∈ s.Y ∧ G.Adj p.1 (s.w p.2) ∧
    (p.2 ∈ Lk G k S B A → G.Adj p.2 (s.u p.1)) ∧ s.rx p.1 + s.ry p.2 ≤ s.X.card + 1 ∧
    p.1 ∉ Lk G k S A B ∧ p.2 ∉ Lk G k S A B := by
  unfold Fset at hp
  rw [mem_filter, mem_product] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

lemma GA_adj {a b : V} (h : (GA s).Adj a b) : G.Adj a b ∨ (a, b) ∈ Fset s ∨ (b, a) ∈ Fset s := by
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

def Tset (G : SimpleGraph V) (k : ℕ) (S A B : Finset V) : Finset V :=
  (A ∩ B) \ (Lk G k S A B ∪ Lk G k S B A)

def Rset (G : SimpleGraph V) (k : ℕ) (S A B C D : Finset V) : Finset V :=
  (A \ Lk G k S A B) ∩ ((C ∩ D) ∪ Lk G k S B A)

/-- `(C, D)`: a small proper separation whose smaller link is as large as possible. -/
structure MaxCD (G : SimpleGraph V) (k : ℕ) (S A B C D : Finset V) : Prop where
  sep : Sep G S C D
  pr : Proper C D
  small : (C ∩ D).card < k
  max : ∀ U W, Sep G S U W → Proper U W → (U ∩ W).card < k →
    min (Pl A B U W).card (Pl A B W U).card ≤ min (Pl A B C D).card (Pl A B D C).card

/-- Numberings of `T \ D` and `T \ C`, the vertices of `Y_A` first. -/
structure Ord (C D : Finset V) where
  p : V → ℕ
  q : V → ℕ
  p_range : ∀ t ∈ Tset G k S A B \ D, 1 ≤ p t ∧ p t ≤ (Tset G k S A B \ D).card
  p_inj : Set.InjOn p (Tset G k S A B \ D : Finset V)
  p_first : ∀ a ∈ Tset G k S A B \ D, ∀ b ∈ Tset G k S A B \ D, a ∈ s.Y → b ∉ s.Y → p a < p b
  q_range : ∀ t ∈ Tset G k S A B \ C, 1 ≤ q t ∧ q t ≤ (Tset G k S A B \ C).card
  q_inj : Set.InjOn q (Tset G k S A B \ C : Finset V)
  q_first : ∀ a ∈ Tset G k S A B \ C, ∀ b ∈ Tset G k S A B \ C, a ∈ s.Y → b ∉ s.Y → q a < q b

lemma exists_ord (C D : Finset V) : Nonempty (Ord s C D) := by
  obtain ⟨p, pr, pi, pm⟩ := exists_rank (Tset G k S A B \ D) (fun v => if v ∈ s.Y then 0 else 1)
  obtain ⟨q, qr, qi, qm⟩ := exists_rank (Tset G k S A B \ C) (fun v => if v ∈ s.Y then 0 else 1)
  exact ⟨⟨p, q, pr, pi, fun a ha b hb x y => pm a ha b hb (by simp [x, y]), qr, qi,
    fun a ha b hb x y => qm a ha b hb (by simp [x, y])⟩⟩

variable {C D : Finset V} (o : Ord s C D)

/-- The pairs `p_g q_h` with `g + h ≤ k - 1 - |R_A|`. -/
def Half (x y : V) : Prop :=
  x ∈ Tset G k S A B \ D ∧ y ∈ Tset G k S A B \ C ∧
    o.p x + o.q y ≤ k - 1 - (Rset G k S A B C D).card

/-- `G_A*`. -/
def GS : SimpleGraph V :=
  GA s ⊔ cl (Tset G k S A B ∩ C) ⊔ cl (Tset G k S A B ∩ D) ⊔ SimpleGraph.fromRel (Half s o)

lemma GA_le_GS : GA s ≤ GS s o := le_sup_left.trans (le_sup_left.trans le_sup_left)

lemma G_le_GS : G ≤ GS s o := le_trans le_sup_left (GA_le_GS s o)

lemma GS_adj {a b : V} (h : (GS s o).Adj a b) :
    (GA s).Adj a b ∨ (cl (Tset G k S A B ∩ C)).Adj a b ∨ (cl (Tset G k S A B ∩ D)).Adj a b ∨
      Half s o a b ∨ Half s o b a := by
  rcases h with ((h | h) | h) | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- An edge of `G_A*` that is not in `G_A` has both ends in `T`. -/
lemma GS_new {a b : V} (h : (GS s o).Adj a b) :
    (GA s).Adj a b ∨ (a ∈ Tset G k S A B ∧ b ∈ Tset G k S A B) := by
  rcases GS_adj s o h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨(mem_inter.1 h.2.1).1, (mem_inter.1 h.2.2).1⟩
  · exact Or.inr ⟨(mem_inter.1 h.2.1).1, (mem_inter.1 h.2.2).1⟩
  · exact Or.inr ⟨(mem_sdiff.1 h.1).1, (mem_sdiff.1 h.2.1).1⟩
  · exact Or.inr ⟨(mem_sdiff.1 h.2.1).1, (mem_sdiff.1 h.1).1⟩

/-! ### Section 7 -/

/-- 7.1. -/
lemma block_avoids (h : Setting G k S A B) {K : Finset V} (hK : K ∈ blocks G k S) (KA : K ⊆ A) :
    Disjoint K (Lk G k S A B) := by
  refine disjoint_left.2 fun v vK vL => ?_
  obtain ⟨P, Q, ⟨sp, pr, sm, nd, le⟩, vP⟩ := mem_Lk.1 vL
  have hB := h.toCex.blockSet hK
  have KP : K ⊆ P := (hB.1.2 P Q sp sm).resolve_right
    fun c => (mem_sdiff.1 (mem_inter.1 vP).2).2 (c vK)
  obtain ⟨la, e⟩ := nondom h sp nd le
  have c := nondom_card sp h.sep e KA KP
  have := order_ab sp h.sep
  have := h.aLt
  have := hB.2.1
  omega

/-- 7.3. -/
lemma crossing (h : Setting G k S A B) {P Q : Finset V} (hs : SS G k S B A P Q) :
    Tset G k S A B ⊆ Q ∧ ∀ a ∈ A, ∀ b ∈ A, a ∈ P → a ∉ Q → b ∈ Q → b ∉ P → (GS s o).Adj a b →
      ∃ p ∈ Fset s, ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) ∧
        s.u p.1 ∈ Al B A P Q ∧ s.w p.2 ∈ Al B A P Q := by
  have sp := hs.1
  have TQ : Tset G k S A B ⊆ Q := by
    intro t ht
    rw [Tset, mem_sdiff, mem_union, not_or] at ht
    by_contra c
    have tP : t ∈ P := ((sp.mem t).1 (h.sep.left (mem_inter.1 ht.1).1)).resolve_right c
    refine ht.2.2 (mem_Lk.2 ⟨P, Q, hs, ?_⟩)
    rw [Pl_comm]
    exact mem_inter.2 ⟨ht.1, mem_sdiff.2 ⟨tP, c⟩⟩
  refine ⟨TQ, fun a aA b bA aP aQ bQ bP hab => ?_⟩
  have nG : ¬ G.Adj a b := sp.2 a aP aQ b bQ bP
  have F : (a, b) ∈ Fset s ∨ (b, a) ∈ Fset s := by
    rcases GS_new s o hab with c | ⟨aT, _⟩
    · exact (GA_adj s c).resolve_left nG
    · exact absurd (TQ aT) aQ
  obtain ⟨p, pF, e⟩ : ∃ p ∈ Fset s, (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) := by
    rcases F with c | c
    · exact ⟨_, c, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, c, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨x1, y1, xw, yu, _, _, _⟩ := mem_Fset s pF
  have aAB : a ∈ A ∩ B := by
    rcases e with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact s.Xsub x1
    · exact s.Ysub y1
  have aPl : a ∈ Pl A B P Q := mem_inter.2 ⟨aAB, mem_sdiff.2 ⟨aP, aQ⟩⟩
  have aL : a ∈ Lk G k S B A := mem_Lk.2 ⟨P, Q, hs, by rwa [Pl_comm]⟩
  have uB : s.u p.1 ∈ B \ A := s.Lsub (s.umem _ x1).1
  have wB : s.w p.2 ∈ B \ A := s.wmem _ y1
  have adj : G.Adj a (s.u p.1) ∧ G.Adj a (s.w p.2) := by
    rcases e with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨(s.umem _ x1).2, xw⟩
    · exact ⟨yu aL, s.wadj _ y1 aL⟩
  have inB : ∀ n ∈ B \ A, G.Adj a n → n ∈ Al B A P Q := by
    intro n hn an
    have nP := sp.nbr aP aQ (h.sep.right (mem_sdiff.1 hn).1) an
    refine mem_inter.2 ⟨hn, mem_inter.2 ⟨nP, ?_⟩⟩
    by_contra c
    have : n ∈ (B \ A) ∩ (P \ Q) := mem_inter.2 ⟨hn, mem_sdiff.2 ⟨nP, c⟩⟩
    rw [(SB_facts h hs).2.1] at this
    exact notMem_empty _ this
  exact ⟨p, pF, e, inB _ uB adj.1, inB _ wB adj.2⟩

/-- 7.4. -/
lemma avoids_one (h : Setting G k S A B) {J : Finset V}
    (hJ : Inseparable (GS s o) k (A \ Lk G k S A B) J) (hJk : k ≤ J.card) :
    Disjoint J (s.X \ Lk G k S A B) ∨ Disjoint J (s.Y \ Lk G k S A B) := by
  by_cases ne : s.X.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at ne
    exact Or.inl (by rw [ne, empty_sdiff]; exact disjoint_empty_right _)
  obtain ⟨U, W, hs, XU, YW, c, _, _⟩ := s.sepd ne
  have su := hs.1
  set S' := A \ Lk G k S A B with hS'
  set f := pos (s.X \ Lk G k S A B) s.rx 0 s.X.card with hf
  set g := pos (s.Y \ Lk G k S A B) s.ry 0 s.X.card with hg
  have un : (U ∩ S') ∪ (W ∩ S') = S' := by
    ext v
    have : v ∈ S' → v ∈ U ∨ v ∈ W := fun q =>
      (su.mem v).1 (h.sep.left (mem_sdiff.1 q).1)
    simp only [mem_union, mem_inter]; tauto
  have icard : ((U ∩ S') ∩ (W ∩ S')).card ≤ (A ∩ U ∩ W).card := by
    refine card_le_card fun v hv => ?_
    simp only [mem_inter, hS', mem_sdiff] at hv ⊢; tauto
  have hk := h.hk
  have asm : s.X.card ≤ k - 2 := by omega
  have finj : ∀ (t : Finset V), Set.InjOn f t := fun t =>
    pos_injOn (s.rx_inj.mono (coe_subset.2 sdiff_subset))
      (fun a _ ha => (s.rx_range a (mem_sdiff.1 ha).1).1)
      (fun a ha => (s.rx_range a (mem_sdiff.1 ha).1).2)
  have ginj : ∀ (t : Finset V), Set.InjOn g t := fun t =>
    pos_injOn (s.ry_inj.mono (coe_subset.2 sdiff_subset))
      (fun a _ ha => (s.ry_range a (mem_sdiff.1 ha).1).1)
      (fun a ha => (s.ry_range a (mem_sdiff.1 ha).1).2)
  have f1 : ∀ (t : Finset V), ∀ a ∈ t, 1 ≤ f a := fun t =>
    pos_one_le (fun a _ ha => (s.rx_range a (mem_sdiff.1 ha).1).1)
  have g1 : ∀ (t : Finset V), ∀ a ∈ t, 1 ≤ g a := fun t =>
    pos_one_le (fun a _ ha => (s.ry_range a (mem_sdiff.1 ha).1).1)
  have half := halfGraph (G := GS s o) (k := k) (S := S') (U := U ∩ S') (W := W ∩ S') (J := J)
    un f g (finj _) (ginj _) (f1 _) (g1 _) (s.X.card + 1) (by omega) (by omega) (by
      intro a ha b hb hab
      rw [mem_sdiff, mem_inter, mem_inter] at ha hb
      have aS := ha.1.2
      have bS := hb.1.2
      have aU := ha.1.1
      have bW := hb.1.1
      have aW : a ∉ W := fun c => ha.2 ⟨c, aS⟩
      have bU : b ∉ U := fun c => hb.2 ⟨c, bS⟩
      obtain ⟨p, pF, e, _, _⟩ := (crossing s o h hs).2 a (mem_sdiff.1 aS).1 b (mem_sdiff.1 bS).1
        aU aW bW bU hab
      obtain ⟨x1, y1, _, _, le, xl, yl⟩ := mem_Fset s pF
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hf, hg, pos_mem (mem_sdiff.2 ⟨x1, xl⟩), pos_mem (mem_sdiff.2 ⟨y1, yl⟩)]
        omega
      · exact absurd (mem_sdiff.1 (YW y1)).1 aW) hJ hJk
  rcases half with c1 | c1 | ⟨e, _⟩
  · refine Or.inr (disjoint_left.2 fun v vJ vY => ?_)
    exact (mem_sdiff.1 (YW (mem_sdiff.1 vY).1)).2 (mem_inter.1 (c1 vJ)).1
  · refine Or.inl (disjoint_left.2 fun v vJ vX => ?_)
    exact (mem_sdiff.1 (XU (mem_sdiff.1 vX).1)).2 (mem_inter.1 (c1 vJ)).1
  · omega

end

end CIS
