/-
Connected inseparable sets and average degree: definitions and basic tools.
Written proof: ../proof.md. The method is largely J. Devine's (arXiv:2612.22879v1).
AI-written. Apache 2.0.
-/
import Mathlib

set_option linter.unusedSectionVars false

namespace CIS

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Graphs on a vertex set

A "graph" is a pair `(G, S)`: a graph `G` on the ambient type and the vertex set `S`; only the
edges of `G` inside `S` count. -/

/-- A separation `(P, Q)` of the graph `(G, S)`. -/
def Sep (G : SimpleGraph V) (S P Q : Finset V) : Prop :=
  P ∪ Q = S ∧ ∀ a ∈ P, a ∉ Q → ∀ b ∈ Q, b ∉ P → ¬G.Adj a b

/-- `J` is `(<k)`-inseparable in `(G, S)`. -/
def Inseparable (G : SimpleGraph V) (k : ℕ) (S J : Finset V) : Prop :=
  J ⊆ S ∧ ∀ P Q, Sep G S P Q → (P ∩ Q).card < k → J ⊆ P ∨ J ⊆ Q

def IsBlock (G : SimpleGraph V) (k : ℕ) (S K : Finset V) : Prop :=
  Inseparable G k S K ∧ k ≤ K.card ∧ ∀ J, Inseparable G k S J → K ⊆ J → J = K

def blocks (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter (IsBlock G k S)

def Clq (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b

/-- The complete graph on `T`. -/
def cl (T : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ a ∈ T ∧ b ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] lemma cl_adj (T : Finset V) (a b : V) : (cl T).Adj a b ↔ a ≠ b ∧ a ∈ T ∧ b ∈ T := Iff.rfl

/-- Adjacency indicator. -/
def I (G : SimpleGraph V) (a b : V) : ℤ := if G.Adj a b then 1 else 0

/-- Number of adjacent ordered pairs in `A × B`. -/
def e2 (G : SimpleGraph V) (A B : Finset V) : ℤ := ∑ a ∈ A, ∑ b ∈ B, I G a b

/-- Twice `ε(G) = e(G) - (k - 3/2)|G| + (k-1)²/2`. -/
def E2 (G : SimpleGraph V) (k : ℕ) (S : Finset V) : ℤ :=
  e2 G S S - (2 * (k : ℤ) - 3) * S.card + ((k : ℤ) - 1) ^ 2

/-- Twice `Ψ`. -/
def Psi (k : ℕ) (F : Finset (Finset V)) : ℤ := ∑ K ∈ F, ((K.card : ℤ) - k + 1) ^ 2

lemma I_nonneg (G : SimpleGraph V) (a b : V) : 0 ≤ I G a b := by
  unfold I; split <;> norm_num

lemma I_le_one (G : SimpleGraph V) (a b : V) : I G a b ≤ 1 := by
  unfold I; split <;> norm_num

lemma I_comm (G : SimpleGraph V) (a b : V) : I G a b = I G b a := by
  unfold I; simp only [G.adj_comm a b]

@[simp] lemma I_self (G : SimpleGraph V) (a : V) : I G a a = 0 := by simp [I]

lemma card_ind (s : Finset V) : (s.card : ℤ) = ∑ v, if v ∈ s then (1:ℤ) else 0 := by
  simp [Finset.sum_ite_mem]

lemma sum_ind (s : Finset V) (f : V → ℤ) : ∑ v ∈ s, f v = ∑ v, if v ∈ s then f v else 0 := by
  simp [Finset.sum_ite_mem]

lemma e2_ind (G : SimpleGraph V) (A B : Finset V) :
    e2 G A B = ∑ a, ∑ b, if a ∈ A ∧ b ∈ B then I G a b else 0 := by
  unfold e2
  rw [sum_ind A]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A
  · simp only [ha, ite_true, true_and]; exact sum_ind B _
  · simp [ha]

lemma e2_comm (G : SimpleGraph V) (A B : Finset V) : e2 G A B = e2 G B A := by
  unfold e2
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => I_comm _ _ _

lemma e2_union_left (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    e2 G (A ∪ B) C = e2 G A C + e2 G B C := by
  unfold e2; rw [sum_union h]

lemma e2_union_right (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    e2 G C (A ∪ B) = e2 G C A + e2 G C B := by
  rw [e2_comm, e2_union_left G h, e2_comm G A, e2_comm G B]

lemma e2_union_self (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) :
    e2 G (A ∪ B) (A ∪ B) = e2 G A A + e2 G B B + 2 * e2 G A B := by
  rw [e2_union_left G h, e2_union_right G h, e2_union_right G h, e2_comm G B A]; ring

lemma e2_nonneg (G : SimpleGraph V) (A B : Finset V) : 0 ≤ e2 G A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => I_nonneg _ _ _

/-- At most `t(t-1)` ordered adjacent pairs inside a `t`-set. -/
lemma e2_le_complete (G : SimpleGraph V) (A : Finset V) :
    e2 G A A ≤ (A.card : ℤ) * ((A.card : ℤ) - 1) := by
  have : ∀ a ∈ A, ∑ b ∈ A, I G a b ≤ (A.card : ℤ) - 1 := by
    intro a ha
    rw [← sum_erase_add _ _ ha, I_self, add_zero]
    refine (sum_le_sum fun b _ => I_le_one G a b).trans ?_
    have := card_erase_add_one ha
    simp; omega
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]

lemma e2_clq {G : SimpleGraph V} {A : Finset V} (h : Clq G A) :
    e2 G A A = (A.card : ℤ) * ((A.card : ℤ) - 1) := by
  have : ∀ a ∈ A, ∑ b ∈ A, I G a b = (A.card : ℤ) - 1 := by
    intro a ha
    rw [← sum_erase_add _ _ ha, I_self, add_zero]
    have hb : ∀ b ∈ A.erase a, I G a b = 1 := by
      intro b hb
      rw [mem_erase] at hb
      simp [I, h a ha b hb.2 hb.1.symm]
    rw [sum_congr rfl hb]
    have := card_erase_add_one ha
    simp; omega
  unfold e2
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]

lemma E2_le_small (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    E2 G k S ≤ ((k : ℤ) - 1 - S.card) ^ 2 := by
  have := e2_le_complete G S
  unfold E2; nlinarith

lemma E2_clq {G : SimpleGraph V} {S : Finset V} (h : Clq G S) (k : ℕ) :
    E2 G k S = ((k : ℤ) - 1 - S.card) ^ 2 := by
  unfold E2; rw [e2_clq h]; ring

/-! ### Separations and inseparable sets -/

lemma Sep.symm {G : SimpleGraph V} {S P Q : Finset V} (h : Sep G S P Q) : Sep G S Q P :=
  ⟨by rw [union_comm]; exact h.1, fun a ha ha' b hb hb' hab => h.2 b hb hb' a ha ha' hab.symm⟩

lemma Sep.left {G : SimpleGraph V} {S P Q : Finset V} (h : Sep G S P Q) : P ⊆ S :=
  h.1 ▸ subset_union_left

lemma Sep.right {G : SimpleGraph V} {S P Q : Finset V} (h : Sep G S P Q) : Q ⊆ S :=
  h.1 ▸ subset_union_right

lemma Sep.mem {G : SimpleGraph V} {S P Q : Finset V} (h : Sep G S P Q) (v : V) :
    v ∈ S ↔ v ∈ P ∨ v ∈ Q := by rw [← h.1, mem_union]

/-- A neighbour of a vertex of `P \ Q` lies in `P`. -/
lemma Sep.nbr {G : SimpleGraph V} {S P Q : Finset V} (h : Sep G S P Q) {a b : V}
    (ha : a ∈ P) (ha' : a ∉ Q) (hb : b ∈ S) (hab : G.Adj a b) : b ∈ P := by
  by_contra hbP
  have : b ∈ Q := ((h.mem b).1 hb).resolve_left hbP
  exact h.2 a ha ha' b this hbP hab

lemma Sep.trivial (G : SimpleGraph V) (S : Finset V) : Sep G S S ∅ :=
  ⟨by simp, fun _ _ _ b hb => by simp at hb⟩

lemma Inseparable.mono {G : SimpleGraph V} {k : ℕ} {S J J' : Finset V}
    (h : Inseparable G k S J) (h' : J' ⊆ J) : Inseparable G k S J' :=
  ⟨h'.trans h.1, fun P Q hs hc => (h.2 P Q hs hc).imp h'.trans h'.trans⟩

lemma inseparable_of_clq {G : SimpleGraph V} {k : ℕ} {S J : Finset V} (hJ : J ⊆ S)
    (h : Clq G J) : Inseparable G k S J := by
  refine ⟨hJ, fun P Q hs _ => ?_⟩
  by_contra hc
  rw [not_or] at hc
  obtain ⟨a, haJ, haP⟩ := not_subset.1 hc.1
  obtain ⟨b, hbJ, hbQ⟩ := not_subset.1 hc.2
  have haQ : a ∈ Q := ((hs.mem a).1 (hJ haJ)).resolve_left haP
  have hbP : b ∈ P := ((hs.mem b).1 (hJ hbJ)).resolve_right hbQ
  have hab : a ≠ b := fun e => haP (e ▸ hbP)
  exact hs.2 b hbP hbQ a haQ haP (h b hbJ a haJ hab.symm)

lemma mem_blocks {G : SimpleGraph V} {k : ℕ} {S K : Finset V} :
    K ∈ blocks G k S ↔ IsBlock G k S K := by
  unfold blocks
  rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

lemma exists_block {G : SimpleGraph V} {k : ℕ} {S J : Finset V} (h : Inseparable G k S J)
    (hk : k ≤ J.card) : ∃ K ∈ blocks G k S, J ⊆ K := by
  obtain ⟨K, hK, hmax⟩ := exists_max_image
    (S.powerset.filter fun K => Inseparable G k S K ∧ J ⊆ K) card
    ⟨J, by simp [h.1, h]⟩
  rw [mem_filter, mem_powerset] at hK
  refine ⟨K, mem_blocks.2 ⟨hK.2.1, hk.trans (card_le_card hK.2.2), fun J' hJ' hKJ' => ?_⟩, hK.2.2⟩
  refine (eq_of_subset_of_card_le hKJ' (hmax J' ?_)).symm
  rw [mem_filter, mem_powerset]
  exact ⟨hJ'.1, hJ', hK.2.2.trans hKJ'⟩

/-- (F1): a set of at least `k` vertices is not inside a small separator. -/
lemma not_both {P Q K : Finset V} {k : ℕ} (hK : k ≤ K.card) (hPQ : (P ∩ Q).card < k)
    (h1 : K ⊆ P) (h2 : K ⊆ Q) : False := by
  have := card_le_card (subset_inter h1 h2)
  omega

/-- Order formula for corners (F5). -/
lemma corner_card (A B P Q : Finset V) (h : A ∪ B = P ∪ Q) :
    ((A ∩ P) ∩ (B ∪ Q)).card + ((A ∪ P) ∩ (B ∩ Q)).card = (A ∩ B).card + (P ∩ Q).card := by
  zify
  simp only [card_ind, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have := Finset.ext_iff.1 h v
  simp only [mem_union] at this
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> by_cases hP : v ∈ P <;> by_cases hQ : v ∈ Q <;>
    simp [hA, hB, hP, hQ] at this ⊢

lemma Sep.corner {G : SimpleGraph V} {S A B P Q : Finset V} (h : Sep G S A B) (h' : Sep G S P Q) :
    Sep G S (A ∩ P) (B ∪ Q) := by
  refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
  · ext v
    have := h.mem v; have := h'.mem v
    simp only [mem_union, mem_inter]; tauto
  · rw [mem_inter] at ha hb'
    rw [mem_union, not_or] at ha'
    rw [mem_union] at hb
    have hbS : b ∈ S := hb.elim (fun x => h.right x) (fun x => h'.right x)
    exact hb' ⟨h.nbr ha.1 ha'.1 hbS hab, h'.nbr ha.2 ha'.2 hbS hab⟩

/-! ### Half-graph lemma (2.1) -/

lemma card_le_of_injOn_pos {s : Finset V} {f : V → ℕ} {n : ℕ} (hf : Set.InjOn f s)
    (h : ∀ a ∈ s, 1 ≤ f a ∧ f a ≤ n) : s.card ≤ n := by
  have : s.card ≤ (Finset.Icc 1 n).card :=
    card_le_card_of_injOn f (fun a ha => mem_Icc.2 (h a ha)) hf
  simpa using this

lemma halfGraph {G : SimpleGraph V} {k : ℕ} {S U W J : Finset V} (hUW : U ∪ W = S)
    (f g : V → ℕ) (hf : Set.InjOn f (U \ W : Finset V)) (hg : Set.InjOn g (W \ U : Finset V))
    (hf1 : ∀ a ∈ U \ W, 1 ≤ f a) (hg1 : ∀ a ∈ W \ U, 1 ≤ g a)
    (l : ℕ) (hl : (U ∩ W).card + l ≤ k) (hs : (U ∩ W).card < k)
    (he : ∀ a ∈ U \ W, ∀ b ∈ W \ U, G.Adj a b → f a + g b ≤ l)
    (hJ : Inseparable G k S J) (hJk : k ≤ J.card) :
    J ⊆ U ∨ J ⊆ W ∨ ((U ∩ W).card + l = k ∧ U ∩ W ⊆ J) := by
  have mem : ∀ v, v ∈ S ↔ v ∈ U ∨ v ∈ W := fun v => by rw [← hUW, mem_union]
  by_cases h1 : J ⊆ U
  · exact Or.inl h1
  by_cases h2 : J ⊆ W
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  have hne1 : (J ∩ (U \ W)).Nonempty := by
    obtain ⟨v, hv, hv'⟩ := not_subset.1 h2
    have := (mem v).1 (hJ.1 hv)
    exact ⟨v, by simp only [mem_inter, mem_sdiff]; tauto⟩
  have hne2 : (J ∩ (W \ U)).Nonempty := by
    obtain ⟨v, hv, hv'⟩ := not_subset.1 h1
    have := (mem v).1 (hJ.1 hv)
    exact ⟨v, by simp only [mem_inter, mem_sdiff]; tauto⟩
  obtain ⟨u, hu, humax⟩ := exists_max_image _ f hne1
  obtain ⟨w, hw, hwmax⟩ := exists_max_image _ g hne2
  rw [mem_inter] at hu hw
  have hi1 := hf1 u hu.2
  have hj1 := hg1 w hw.2
  have hij : f u + g w ≤ l := by
    by_contra hc
    have hl0 : l ≠ 0 := by
      intro h0
      have sep : Sep G S U W := ⟨hUW, fun a ha ha' b hb hb' hab => by
        have h1 := hf1 a (mem_sdiff.2 ⟨ha, ha'⟩)
        have h2 := he a (mem_sdiff.2 ⟨ha, ha'⟩) b (mem_sdiff.2 ⟨hb, hb'⟩) hab
        omega⟩
      have hsep0 : J ⊆ U ∨ J ⊆ W := hJ.2 U W sep hs
      tauto
    obtain ⟨a, b, ha1, hai, hb1, hbj, hab⟩ :
        ∃ a b, 1 ≤ a ∧ a ≤ f u ∧ 1 ≤ b ∧ b ≤ g w ∧ a + b = l + 1 :=
      ⟨min (f u) l, l + 1 - min (f u) l, by omega, by omega, by omega, by omega, by omega⟩
    set Wa := (W \ U).filter fun v => g v < b with hWa
    set Ua := (U \ W).filter fun v => f v < a with hUa
    have hWac : Wa.card ≤ b - 1 := by
      refine card_le_of_injOn_pos (f := g) (hg.mono (coe_subset.2 (filter_subset _ _))) fun v hv => ?_
      rw [hWa, mem_filter] at hv
      exact ⟨hg1 v hv.1, by omega⟩
    have hUac : Ua.card ≤ a - 1 := by
      refine card_le_of_injOn_pos (f := f) (hf.mono (coe_subset.2 (filter_subset _ _))) fun v hv => ?_
      rw [hUa, mem_filter] at hv
      exact ⟨hf1 v hv.1, by omega⟩
    have sep' : Sep G S (U ∪ Wa) (W ∪ Ua) := by
      refine ⟨?_, fun x hx hx' y hy hy' hxy => ?_⟩
      · ext v
        have := mem v
        simp only [mem_union, hWa, hUa, mem_filter, mem_sdiff]; tauto
      · rw [mem_union, not_or] at hx' hy'
        rw [mem_union] at hx hy
        have hx1 : x ∈ U := hx.resolve_right fun h => by
          rw [hWa, mem_filter, mem_sdiff] at h; exact hx'.1 h.1.1
        have hy1 : y ∈ W := hy.resolve_right fun h => by
          rw [hUa, mem_filter, mem_sdiff] at h; exact hy'.1 h.1.1
        have hxU : x ∈ U \ W := mem_sdiff.2 ⟨hx1, hx'.1⟩
        have hyW : y ∈ W \ U := mem_sdiff.2 ⟨hy1, hy'.1⟩
        have := he x hxU y hyW hxy
        have hfx : ¬ f x < a := fun h => hx'.2 (by rw [hUa, mem_filter]; exact ⟨hxU, h⟩)
        have hgy : ¬ g y < b := fun h => hy'.2 (by rw [hWa, mem_filter]; exact ⟨hyW, h⟩)
        omega
    have hcard : ((U ∪ Wa) ∩ (W ∪ Ua)).card < k := by
      have hsub : (U ∪ Wa) ∩ (W ∪ Ua) ⊆ (U ∩ W) ∪ Wa ∪ Ua := by
        intro v hv
        simp only [mem_inter, mem_union, hWa, hUa, mem_filter, mem_sdiff] at hv ⊢; tauto
      have := card_le_card hsub
      have := card_union_le ((U ∩ W) ∪ Wa) Ua
      have := card_union_le (U ∩ W) Wa
      omega
    rcases hJ.2 _ _ sep' hcard with h | h
    · have := h hw.1
      rw [mem_union] at this
      rcases this with h' | h'
      · exact (mem_sdiff.1 hw.2).2 h'
      · rw [hWa, mem_filter] at h'; omega
    · have := h hu.1
      rw [mem_union] at this
      rcases this with h' | h'
      · exact (mem_sdiff.1 hu.2).2 h'
      · rw [hUa, mem_filter] at h'; omega
  have c1 : (J ∩ (U \ W)).card ≤ f u := by
    refine card_le_of_injOn_pos (f := f) (hf.mono (coe_subset.2 inter_subset_right)) fun v hv => ?_
    exact ⟨hf1 v (mem_inter.1 hv).2, humax v hv⟩
  have c2 : (J ∩ (W \ U)).card ≤ g w := by
    refine card_le_of_injOn_pos (f := g) (hg.mono (coe_subset.2 inter_subset_right)) fun v hv => ?_
    exact ⟨hg1 v (mem_inter.1 hv).2, hwmax v hv⟩
  have hsub : J ⊆ (J ∩ (U ∩ W)) ∪ (J ∩ (U \ W)) ∪ (J ∩ (W \ U)) := by
    intro v hv
    have := (mem v).1 (hJ.1 hv)
    simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have c3 := card_le_card hsub
  have c4 := card_union_le ((J ∩ (U ∩ W)) ∪ (J ∩ (U \ W))) (J ∩ (W \ U))
  have c5 := card_union_le (J ∩ (U ∩ W)) (J ∩ (U \ W))
  have c6 : (J ∩ (U ∩ W)).card ≤ (U ∩ W).card := card_le_card inter_subset_right
  have heq : J ∩ (U ∩ W) = U ∩ W :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨by omega, heq ▸ inter_subset_left⟩

/-- Extend positions given on `A` (all `> z`, shifted down by `z`) by distinct positions above `n`. -/
def pos (A : Finset V) (r : V → ℕ) (z n : ℕ) : V → ℕ :=
  fun a => if a ∈ A then r a - z else n + 1 + (Fintype.equivFin V a).val

lemma pos_mem {A : Finset V} {r : V → ℕ} {z n : ℕ} {a : V} (h : a ∈ A) : pos A r z n a = r a - z :=
  ite_eq_left h

lemma pos_one_le {A s : Finset V} {r : V → ℕ} {z n : ℕ} (h : ∀ a ∈ s, a ∈ A → z < r a) :
    ∀ a ∈ s, 1 ≤ pos A r z n a := by
  intro a ha
  unfold pos
  split
  · rename_i hA; have := h a ha hA; omega
  · omega

lemma pos_injOn {A s : Finset V} {r : V → ℕ} {z n : ℕ} (hr : Set.InjOn r A)
    (h : ∀ a ∈ s, a ∈ A → z < r a) (hn : ∀ a ∈ A, r a ≤ n) : Set.InjOn (pos A r z n) s := by
  intro a ha b hb hab
  unfold pos at hab
  by_cases ha' : a ∈ A <;> by_cases hb' : b ∈ A
  · rw [ite_eq_left ha', ite_eq_left hb'] at hab
    have := h a ha ha'; have := h b hb hb'
    exact hr ha' hb' (by omega)
  · rw [ite_eq_left ha', ite_eq_right hb'] at hab
    have := hn a ha'; omega
  · rw [ite_eq_right ha', ite_eq_left hb'] at hab
    have := hn b hb'; omega
  · rw [ite_eq_right ha', ite_eq_right hb'] at hab
    exact (Fintype.equivFin V).injective (Fin.ext (by omega))

/-- A numbering `1, …, |s|` of `s` that is increasing in `key`. -/
lemma exists_rank (s : Finset V) (key : V → ℕ) :
    ∃ r : V → ℕ, (∀ v ∈ s, 1 ≤ r v ∧ r v ≤ s.card) ∧ Set.InjOn r s ∧
      ∀ a ∈ s, ∀ b ∈ s, key a < key b → r a < r b := by
  let idx : V → ℕ := fun v => (Fintype.equivFin V v).val
  let t : V → ℕ := fun v => key v * Fintype.card V + idx v
  have hidx : ∀ v, idx v < Fintype.card V := fun v => (Fintype.equivFin V v).isLt
  have htinj : Function.Injective t := by
    intro a b h
    have h1 : t a % Fintype.card V = idx a := by
      simp only [t]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hidx a)]
    have h2 : t b % Fintype.card V = idx b := by
      simp only [t]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hidx b)]
    rw [h, h2] at h1
    exact (Fintype.equivFin V).injective (Fin.ext h1.symm)
  have mono : ∀ a ∈ s, ∀ b, t a < t b →
      (s.filter fun u => t u ≤ t a).card < (insert b s |>.filter fun u => t u ≤ t b).card := by
    intro a _ b hab
    refine card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
    · rw [mem_filter] at hu ⊢
      exact ⟨mem_insert_of_mem hu.1, by omega⟩
    · have hb : b ∈ (insert b s |>.filter fun u => t u ≤ t b) := by simp
      have := (mem_filter.1 (h hb)).2
      omega
  have mono' : ∀ a ∈ s, ∀ b ∈ s, t a < t b →
      (s.filter fun u => t u ≤ t a).card < (s.filter fun u => t u ≤ t b).card := by
    intro a ha b hb hab
    have := mono a ha b hab
    rwa [insert_eq_of_mem hb] at this
  refine ⟨fun v => (s.filter fun u => t u ≤ t v).card, fun v hv => ⟨?_, card_filter_le _ _⟩, ?_, ?_⟩
  · exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, le_refl _⟩⟩
  · intro a ha b hb h
    rcases lt_trichotomy (t a) (t b) with h' | h' | h'
    · exact absurd h (mono' a ha b hb h').ne
    · exact htinj h'
    · exact absurd h (mono' b hb a ha h').ne'
  · intro a ha b hb hab
    refine mono' a ha b hb ?_
    simp only [t]
    calc key a * Fintype.card V + idx a < (key a + 1) * Fintype.card V := by
          rw [add_one_mul]; exact Nat.add_lt_add_left (hidx a) _
      _ ≤ key b * Fintype.card V := Nat.mul_le_mul_right _ hab
      _ ≤ _ := Nat.le_add_right _ _

end

end CIS
