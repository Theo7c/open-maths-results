/-
The statements claimed for this problem, in self-contained terms.
Written proof: ../proof.md. AI-written. Apache 2.0.
-/
import CIS.Count

namespace CIS

open Finset

/-- `x` and `y` cannot be separated by deleting fewer than `k` other vertices. -/
def Insep {V : Type} (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  ∀ (S : Set V), S.ncard < k → ∀ (hx : x ∉ S) (hy : y ∉ S),
    (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The pairwise definition of inseparability agrees with the one by separations. -/
lemma inseparable_iff_insep (G : SimpleGraph V) (k : ℕ) (X : Finset V) :
    Inseparable G k univ X ↔ ∀ x ∈ X, ∀ y ∈ X, Insep G k x y := by
  classical
  constructor
  · intro h x hx y hy S hS xS yS
    by_contra nr
    set C : Finset V := univ.filter fun v =>
      ∃ hv : v ∉ S, (G.induce Sᶜ).Reachable ⟨x, xS⟩ ⟨v, hv⟩ with hC
    have memC : ∀ v, v ∈ C ↔ ∃ hv : v ∉ S, (G.induce Sᶜ).Reachable ⟨x, xS⟩ ⟨v, hv⟩ := by
      intro v; simp [hC]
    set T : Finset V := S.toFinite.toFinset with hT
    have memT : ∀ v, v ∈ T ↔ v ∈ S := fun v => by simp [hT]
    have sep : Sep G univ (C ∪ T) (univ \ C) := by
      refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
      · ext v
        by_cases hv : v ∈ C <;> simp [hv]
      · have aC : a ∈ C := by
          by_contra q
          exact ha' (mem_sdiff.2 ⟨mem_univ _, q⟩)
        have bC : b ∉ C := (mem_sdiff.1 hb).2
        have bS : b ∉ S := fun q => hb' (mem_union_right _ ((memT b).2 q))
        obtain ⟨aS, r⟩ := (memC a).1 aC
        have adj : (G.induce Sᶜ).Adj ⟨a, aS⟩ ⟨b, bS⟩ := hab
        exact bC ((memC b).2 ⟨bS, r.trans adj.reachable⟩)
    have card : ((C ∪ T) ∩ (univ \ C)).card < k := by
      have sub : (C ∪ T) ∩ (univ \ C) ⊆ T := by
        intro v hv
        obtain ⟨h1, h2⟩ := mem_inter.1 hv
        exact (mem_union.1 h1).resolve_left (mem_sdiff.1 h2).2
      refine (card_le_card sub).trans_lt ?_
      rwa [hT, ← Set.ncard_eq_toFinset_card S]
    have xC : x ∈ C := (memC x).2 ⟨xS, SimpleGraph.Reachable.refl _⟩
    have yC : y ∉ C := fun q => by
      obtain ⟨_, r⟩ := (memC y).1 q
      exact nr r
    rcases h.2 _ _ sep card with q | q
    · rcases mem_union.1 (q hy) with c | c
      · exact yC c
      · exact yS ((memT y).1 c)
    · exact (mem_sdiff.1 (q hx)).2 xC
  · intro h
    refine ⟨subset_univ _, fun P Q su card => ?_⟩
    by_contra no
    rw [not_or] at no
    obtain ⟨y, hy, yP⟩ := not_subset.1 no.1
    obtain ⟨x, hx, xQ⟩ := not_subset.1 no.2
    have mem : ∀ v, v ∈ P ∨ v ∈ Q := fun v => (su.mem v).1 (mem_univ v)
    have xP : x ∈ P := (mem x).resolve_right xQ
    have yQ : y ∈ Q := (mem y).resolve_left yP
    set S : Set V := ((P ∩ Q : Finset V) : Set V) with hS
    have xS : x ∉ S := fun q => xQ (mem_inter.1 (mem_coe.1 q)).2
    have yS : y ∉ S := fun q => yP (mem_inter.1 (mem_coe.1 q)).1
    have r := h x hx y hy S (by rwa [hS, Set.ncard_coe_finset]) xS yS
    have stay : ∀ u v : ↥(Sᶜ), (G.induce Sᶜ).Walk u v → u.1 ∈ P → u.1 ∉ Q → v.1 ∉ Q := by
      intro u v w
      induction w with
      | nil => exact fun _ q => q
      | @cons u m v adj w ih =>
        intro uP uQ
        have mQ : m.1 ∉ Q := fun q => by
          have mP : m.1 ∉ P := fun p => m.2 (mem_coe.2 (mem_inter.2 ⟨p, q⟩))
          exact su.2 u.1 uP uQ m.1 q mP adj
        exact ih ((mem m.1).resolve_right mQ) mQ
    obtain ⟨w⟩ := r
    exact stay _ _ w xP xQ yQ

/-- Ordered adjacent pairs are twice the number of edges. -/
lemma e2_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    e2 G univ univ = 2 * (G.edgeFinset.card : ℤ) := by
  have h : ∀ a : V, ∑ b, I G a b = (G.degree a : ℤ) := by
    intro a
    unfold I
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
    push_cast
    exact sum_congr rfl fun b _ => by congr
  unfold e2
  simp only [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- **Theorem A.** A graph on at least `k - 1` vertices with no connected `(<k)`-inseparable set
of at least `k` vertices satisfies `2|E| + (k-1)² ≤ (2k-3)|V|`. -/
theorem edge_bound_of_no_connected_inseparable
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k) (hn : k - 1 ≤ Fintype.card V)
    (no : ¬ ∃ X : Finset V, k ≤ X.card ∧ (∀ x ∈ X, ∀ y ∈ X, Insep G k x y) ∧
      (G.induce (X : Set V)).Connected) :
    2 * G.edgeFinset.card + (k - 1) ^ 2 ≤ (2 * k - 3) * Fintype.card V := by
  have no' : ∀ J, ¬ Good G k univ J := fun J g =>
    no ⟨J, g.2.1, (inseparable_iff_insep G k J).1 g.1, g.2.2⟩
  have hS : k - 1 ≤ (univ : Finset V).card := by simpa using hn
  have h := thmA_of_thmM hk hS no' (fun G' hq =>
    thmM k hk (Fintype.card V + 1) G' univ (by simp) hS hq)
  unfold E2 at h
  rw [e2_univ, card_univ] at h
  have c1 : ((2 * k - 3 : ℕ) : ℤ) = 2 * (k:ℤ) - 3 := by omega
  have c2 : ((k - 1 : ℕ) : ℤ) = (k:ℤ) - 1 := by omega
  zify
  rw [c1, c2]
  linarith

/-- **Main theorem** (the average-degree half of the question). For `k ≥ 3`, average degree at
least `2k - 3` forces a `(<k)`-inseparable set of at least `k` vertices inducing a connected
subgraph. -/
theorem connected_inseparable_of_average_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (k : ℕ) (hk : 3 ≤ k)
    (h : (2 * k - 3) * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    ∃ X : Finset V, k ≤ X.card ∧ (∀ x ∈ X, ∀ y ∈ X, Insep G k x y) ∧
      (G.induce (X : Set V)).Connected := by
  by_contra no
  have npos : 0 < Fintype.card V := Fintype.card_pos
  rcases le_or_gt (k - 1) (Fintype.card V) with hn | hn
  · have b := edge_bound_of_no_connected_inseparable G k hk hn no
    have : 0 < (k - 1) ^ 2 := pow_pos (by omega) 2
    omega
  · have deg : ∑ v, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
      sum_le_sum fun v _ => by
        have := G.degree_lt_card_verts v
        omega
    rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at deg
    have : Fintype.card V * (Fintype.card V - 1) < (2 * k - 3) * Fintype.card V := by
      rw [mul_comm (2 * k - 3)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) npos
    omega

/-! ### Sharpness -/

/-- A clique on `k - 1` vertices and `r` further edges `x y`, where `x = (m, false)` is joined to
all of the clique but vertex `0`, and `y = (m, true)` to all of it but vertex `1`. -/
def sharpGraph (k r : ℕ) : SimpleGraph (Fin (k - 1) ⊕ (Fin r × Bool)) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr p => i.val ≠ cond p.2 1 0
    | .inr p, .inl i => i.val ≠ cond p.2 1 0
    | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun a b h => by
    rcases a with i | p <;> rcases b with j | q
    · exact Ne.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h => by
    rcases a with i | p
    · exact h rfl
    · exact h.2 rfl⟩

instance (k r : ℕ) : DecidableRel (sharpGraph k r).Adj := fun a b =>
  match a, b with
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr p => inferInstanceAs (Decidable (i.val ≠ cond p.2 1 0))
  | .inr p, .inl i => inferInstanceAs (Decidable (i.val ≠ cond p.2 1 0))
  | .inr p, .inr q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

lemma card_fin_ne {n c : ℕ} (hc : c < n) : (univ.filter fun i : Fin n => i.val ≠ c).card = n - 1 := by
  have : (univ.filter fun i : Fin n => i.val ≠ c) = univ.erase ⟨c, hc⟩ := by
    ext i; simp [Fin.ext_iff]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- Every vertex outside the clique has degree `k - 1`. -/
lemma sharp_nbrs {k r : ℕ} (hk : 3 ≤ k) (p : Fin r × Bool) :
    (univ.filter fun w => (sharpGraph k r).Adj (.inr p) w).card = k - 1 := by
  have e : (univ.filter fun w => (sharpGraph k r).Adj (.inr p) w)
      = (univ.filter fun i : Fin (k - 1) => i.val ≠ cond p.2 1 0).disjSum {(p.1, !p.2)} := by
    ext w
    rcases w with i | q
    · simp only [mem_filter, mem_univ, true_and, inl_mem_disjSum]
      exact Iff.rfl
    · obtain ⟨m, t⟩ := p
      obtain ⟨m', t'⟩ := q
      simp only [mem_filter, mem_univ, true_and, inr_mem_disjSum, mem_singleton, Prod.mk.injEq]
      show (m = m' ∧ t ≠ t') ↔ (m' = m ∧ t' = !t)
      cases t <;> cases t' <;> simp [eq_comm (a := m)]
  rw [e, card_disjSum, card_singleton, card_fin_ne (by cases p.2 <;> simp <;> omega)]
  omega

lemma sharp_nbhd {k r : ℕ} (hk : 3 ≤ k) (p : Fin r × Bool) {J : Finset (Fin (k - 1) ⊕ (Fin r × Bool))}
    (hJ : Inseparable (sharpGraph k r) k univ J) (hp : .inr p ∈ J) :
    J ⊆ insert (.inr p) (univ.filter fun w => (sharpGraph k r).Adj (.inr p) w) := by
  set N := univ.filter fun w => (sharpGraph k r).Adj (.inr p) w with hN
  have sep : Sep (sharpGraph k r) univ (insert (.inr p) N) (univ.erase (.inr p)) := by
    refine ⟨?_, fun a _ ha' b hb hb' hab => ?_⟩
    · ext w
      by_cases h : w = .inr p <;> simp [h]
    · have ap : a = .inr p := by
        by_contra q
        exact ha' (mem_erase.2 ⟨q, mem_univ _⟩)
      subst ap
      exact hb' (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hab⟩))
  have card : (insert (.inr p) N ∩ univ.erase (.inr p)).card < k := by
    have sub : insert (.inr p) N ∩ univ.erase (.inr p) ⊆ N := by
      intro w hw
      obtain ⟨h1, h2⟩ := mem_inter.1 hw
      exact (mem_insert.1 h1).resolve_left (mem_erase.1 h2).1
    have n : N.card = k - 1 := by
      rw [hN]; convert sharp_nbrs (r := r) hk p
    exact lt_of_le_of_lt ((card_le_card sub).trans_eq n) (by omega)
  refine (hJ.2 _ _ sep card).resolve_right fun q => ?_
  exact (mem_erase.1 (q hp)).1 rfl

/-- The sharpness graph has no `(<k)`-inseparable set of `k` or more vertices at all. -/
lemma sharp_no_block {k r : ℕ} (hk : 3 ≤ k) (J : Finset (Fin (k - 1) ⊕ (Fin r × Bool)))
    (hJ : Inseparable (sharpGraph k r) k univ J) : J.card < k := by
  by_contra big
  rw [not_lt] at big
  obtain ⟨p, hp⟩ : ∃ p, Sum.inr p ∈ J := by
    by_contra no
    have sub : J ⊆ univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro w hw
      rcases w with i | q
      · exact mem_map.2 ⟨i, mem_univ _, rfl⟩
      · exact absurd ⟨q, hw⟩ no
    have := card_le_card sub
    rw [card_map, card_univ, Fintype.card_fin] at this
    omega
  have sub := sharp_nbhd hk p hJ hp
  have eq : J = insert (.inr p) (univ.filter fun w => (sharpGraph k r).Adj (.inr p) w) := by
    refine eq_of_subset_of_card_le sub ((card_insert_le _ _).trans ?_)
    rw [sharp_nbrs hk]
    omega
  set c : Fin (k - 1) := ⟨cond p.2 0 1, by cases p.2 <;> simp <;> omega⟩ with hc
  have cJ : Sum.inl c ∈ J := by
    rw [eq]
    refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
    obtain ⟨m, t⟩ := p
    cases t <;> simp [sharpGraph, hc]
  have wJ : Sum.inr (p.1, !p.2) ∈ J := by
    rw [eq]
    refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
    obtain ⟨m, t⟩ := p
    cases t <;> simp [sharpGraph]
  rcases mem_insert.1 (sharp_nbhd hk _ hJ wJ cJ) with q | q
  · exact Sum.inl_ne_inr q
  · have := (mem_filter.1 q).2
    obtain ⟨m, t⟩ := p
    cases t <;> simp [sharpGraph, hc] at this

/-- The edge count of the sharpness graph: the bound of Theorem A is attained. -/
lemma sharp_edges {k r : ℕ} (hk : 3 ≤ k) :
    2 * (sharpGraph k r).edgeFinset.card + (k - 1) ^ 2
      = (2 * k - 3) * Fintype.card (Fin (k - 1) ⊕ (Fin r × Bool)) := by
  have dr : ∀ p, (sharpGraph k r).degree (.inr p) = k - 1 := fun p => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    convert sharp_nbrs hk p
  have dl : ∀ i : Fin (k - 1), (sharpGraph k r).degree (.inl i)
      = (k - 2) + ∑ p : Fin r × Bool, if i.val ≠ cond p.2 1 0 then 1 else 0 := by
    intro i
    have e : (sharpGraph k r).neighborFinset (.inl i)
        = (univ.filter fun j : Fin (k - 1) => j.val ≠ i.val).disjSum
          (univ.filter fun p : Fin r × Bool => i.val ≠ cond p.2 1 0) := by
      ext w
      rcases w with j | p
      · simp only [SimpleGraph.mem_neighborFinset, inl_mem_disjSum, mem_filter, mem_univ, true_and]
        show i ≠ j ↔ j.val ≠ i.val
        rw [Ne, Ne, Fin.val_inj]
        exact ⟨Ne.symm, Ne.symm⟩
      · simp only [SimpleGraph.mem_neighborFinset, inr_mem_disjSum, mem_filter, mem_univ, true_and]
        exact Iff.rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, e, card_disjSum, card_fin_ne i.2, card_filter]
    congr 1
  have cross : ∑ i : Fin (k - 1), ∑ p : Fin r × Bool, (if i.val ≠ cond p.2 1 0 then 1 else 0)
      = (r * 2) * (k - 2) := by
    rw [sum_comm]
    have : ∀ p : Fin r × Bool,
        (∑ i : Fin (k - 1), if i.val ≠ cond p.2 1 0 then 1 else 0) = k - 2 := by
      intro p
      rw [← card_filter, card_fin_ne (by cases p.2 <;> simp <;> omega)]
      omega
    simp only [this, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
  simp only [dr, dl, sum_add_distrib, cross, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, smul_eq_mul, Fintype.card_sum]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have a : j + 3 - 1 = j + 2 := by omega
  have b : j + 3 - 2 = j + 1 := by omega
  have c : 2 * (j + 3) - 3 = 2 * j + 3 := by omega
  rw [a, b, c]
  ring

/-- **Sharpness.** For every `d < 2k - 3` some finite graph has average degree at least `d` and no
`(<k)`-inseparable set of at least `k` vertices. -/
theorem average_degree_bound_sharp (k : ℕ) (hk : 3 ≤ k) (d : ℝ) (hd : d < 2 * (k:ℝ) - 3) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧
      d * n ≤ 2 * (G.edgeSet.ncard : ℝ) ∧
      ∀ X : Finset (Fin n), (∀ x ∈ X, ∀ y ∈ X, Insep G k x y) → X.card < k := by
  obtain ⟨r, hr⟩ := exists_nat_gt (((k:ℝ) - 1) ^ 2 / (2 * (k:ℝ) - 3 - d))
  set W := Fin (k - 1) ⊕ (Fin r × Bool) with hW
  set e := Fintype.equivFin W with he
  set G := (sharpGraph k r).map e.toEmbedding with hG
  have iso : sharpGraph k r ≃g G := SimpleGraph.Iso.map e _
  have ncard : G.edgeSet.ncard = (sharpGraph k r).edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact (Nat.card_congr iso.mapEdgeSet).symm
  refine ⟨Fintype.card W, G, Fintype.card_pos_iff.2 ⟨.inl ⟨0, by omega⟩⟩, ?_, ?_⟩
  · have E := sharp_edges (r := r) hk
    have c1 : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k:ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have c2 : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have E' := congrArg (fun m : ℕ => (m : ℝ)) E
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, c1, c2] at E'
    rw [ncard]
    have n_ge : (r:ℝ) ≤ Fintype.card W := by
      have : r ≤ Fintype.card W := by simp [hW]; omega
      exact_mod_cast this
    have pos : 0 < 2 * (k:ℝ) - 3 - d := by linarith
    rw [div_lt_iff₀ pos] at hr
    have := mul_le_mul_of_nonneg_right n_ge pos.le
    nlinarith
  · intro X hX
    have h := (inseparable_iff_insep G k X).2 hX
    have back : Inseparable (sharpGraph k r) k univ (X.map e.symm.toEmbedding) := by
      refine ⟨subset_univ _, fun P Q su card => ?_⟩
      have su' : Sep G univ (P.map e.toEmbedding) (Q.map e.toEmbedding) := by
        refine ⟨?_, fun a ha ha' b hb hb' hab => ?_⟩
        · ext v
          have := (su.mem (e.symm v)).1 (mem_univ _)
          simpa using this
        · obtain ⟨u, v, uv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hab
          simp only [Equiv.toEmbedding_apply, mem_map_equiv, Equiv.symm_apply_apply] at ha ha' hb hb'
          exact su.2 u ha ha' v hb hb' uv
      have card' : (P.map e.toEmbedding ∩ Q.map e.toEmbedding).card < k := by
        rwa [← map_inter, card_map]
      rcases h.2 _ _ su' card' with q | q
      · refine Or.inl fun w hw => ?_
        rw [mem_map_equiv, Equiv.symm_symm] at hw
        have := q hw
        rwa [mem_map_equiv, Equiv.symm_apply_apply] at this
      · refine Or.inr fun w hw => ?_
        rw [mem_map_equiv, Equiv.symm_symm] at hw
        have := q hw
        rwa [mem_map_equiv, Equiv.symm_apply_apply] at this
    simpa using sharp_no_block hk _ back

/-! ### Non-vacuity: the hypothesis of the main theorem is met -/

example (k : ℕ) (hk : 3 ≤ k) : ∃ X : Finset (Fin (2 * k - 2)), k ≤ X.card ∧
    (∀ x ∈ X, ∀ y ∈ X, Insep (⊤ : SimpleGraph (Fin (2 * k - 2))) k x y) ∧
    ((⊤ : SimpleGraph (Fin (2 * k - 2))).induce (X : Set (Fin (2 * k - 2)))).Connected := by
  have : Nonempty (Fin (2 * k - 2)) := ⟨⟨0, by omega⟩⟩
  refine connected_inseparable_of_average_degree ⊤ k hk ?_
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  have a : 2 * k - 2 - 1 = 2 * k - 3 := by omega
  rw [a, Nat.mul_div_cancel' ?_, mul_comm]
  exact dvd_mul_of_dvd_left ⟨k - 1, by omega⟩ _

end CIS

#print axioms CIS.connected_inseparable_of_average_degree
#print axioms CIS.edge_bound_of_no_connected_inseparable
#print axioms CIS.average_degree_bound_sharp
