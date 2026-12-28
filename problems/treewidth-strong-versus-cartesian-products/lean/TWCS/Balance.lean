import TWCS.Join

/-! A tree-decomposition gives balanced separations (the "centroid" step of Theorem 1). -/

open Finset

namespace TWCS

section cut
variable {ι : Type*} (T : SimpleGraph ι)

/-- `T` with all edges at the node `c` removed. -/
def cut (c : ι) : SimpleGraph ι where
  Adj a b := T.Adj a b ∧ a ≠ c ∧ b ≠ c
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {T}

theorem cut_isolated {c x : ι} (h : (cut T c).Reachable c x) : x = c := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons h _ => exact (h.2.1 rfl).elim

theorem cut_reach {c : ι} {s : Set ι} (hs : (T.induce s).Connected) (hc : c ∉ s) {x y : ι} (hx : x ∈ s)
    (hy : y ∈ s) : (cut T c).Reachable x y := by
  let f : T.induce s →g cut T c :=
    ⟨Subtype.val, fun {a b} h => ⟨h, fun e => hc (e ▸ a.2), fun e => hc (e ▸ b.2)⟩⟩
  exact (hs.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map f

theorem cut_switch {c y a b : ι} (h : (cut T y).Reachable b a) (hc : ¬ (cut T y).Reachable a c) :
    (cut T c).Reachable b a := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w h p ih =>
    have h1 : (cut T y).Reachable w v := ⟨p.reverse⟩
    have h2 : (cut T y).Reachable w u := h1.trans h.symm.reachable
    have hv : v ≠ c := fun e => hc (e ▸ h1)
    have hu : u ≠ c := fun e => hc (e ▸ h2)
    have : (cut T c).Adj u v := ⟨h.1, hu, hv⟩
    exact this.reachable.trans (ih hc)

theorem cut_bridge (hT : T.IsAcyclic) {c y a : ι} (h : T.Adj y c) (h1 : (cut T c).Reachable a y)
    (h2 : (cut T y).Reachable a c) : False := by
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT h
  rw [SimpleGraph.isBridge_iff] at hb
  apply hb
  have l1 : cut T c ≤ T.deleteEdges {s(y, c)} := by
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨huv.1, fun e => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at e
    rcases e with e | e
    · exact huv.2.2 e.2
    · exact huv.2.1 e.1
  have l2 : cut T y ≤ T.deleteEdges {s(y, c)} := by
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨huv.1, fun e => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at e
    rcases e with e | e
    · exact huv.2.1 e.1
    · exact huv.2.2 e.2
  exact (h1.mono l1).symm.trans (h2.mono l2)

end cut

/-- Grouping weights, each at most half of the total, into two parts of at most two thirds. -/
theorem group {L : Type*} [Fintype L] [DecidableEq L] (w : L → ℕ) (N : ℕ) (h1 : ∀ l, 2 * w l ≤ N)
    (h2 : ∑ l, w l ≤ N) : ∃ J : Finset L, 3 * ∑ l ∈ J, w l ≤ 2 * N ∧ 3 * ∑ l ∈ Jᶜ, w l ≤ 2 * N := by
  obtain ⟨J, hJ, hmax⟩ := exists_max_image (univ.filter fun J : Finset L => 3 * ∑ l ∈ J, w l ≤ 2 * N)
    (fun J => ∑ l ∈ J, w l) ⟨∅, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hJ hmax
  by_cases h : 3 * ∑ l ∈ Jᶜ, w l ≤ 2 * N
  · exact ⟨J, hJ, h⟩
  have hs := sum_add_sum_compl J w
  obtain ⟨l, hl, hwl⟩ : ∃ l ∈ Jᶜ, 0 < w l := by
    by_contra hc
    push Not at hc
    have : ∑ l ∈ Jᶜ, w l = 0 := sum_eq_zero fun l hl => by have := hc l hl; omega
    omega
  have hi : ∑ x ∈ insert l J, w x = w l + ∑ x ∈ J, w x := sum_insert (by simpa using hl)
  have h3 : ¬ 3 * ∑ x ∈ insert l J, w x ≤ 2 * N := by
    intro h3
    have := hmax _ h3
    omega
  have h4 := sum_add_sum_compl {l} w
  rw [sum_singleton] at h4
  have h5 := h1 l
  exact ⟨{l}, by rw [sum_singleton]; omega, by omega⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}

theorem balanced_of_decomp {ι : Type*} [Fintype ι] {T : SimpleGraph ι} (hT : T.IsTree) (D : Decomp Γ T)
    (k : ℕ) (hk : ∀ x, #(D.bag x) ≤ k) : Balanced Γ k := by
  classical
  intro W
  have hn : ∀ v, ∃ x, v ∈ D.bag x := fun v => by
    obtain ⟨x, hx⟩ := (D.conn v).nonempty; exact ⟨x, hx⟩
  choose n hn using hn
  have lab : ∀ v c y, v ∉ D.bag c → v ∈ D.bag y → (cut T c).Reachable (n v) y := fun v c y h1 h2 =>
    cut_reach (D.conn v) h1 (hn v) h2
  let F : ι → ι → Finset V := fun c u => W.filter fun v => v ∉ D.bag c ∧ (cut T c).Reachable (n v) u
  -- a node all of whose branches are light
  obtain ⟨c, hc⟩ : ∃ c, ∀ u, 2 * #(F c u) ≤ #W := by
    by_contra hcon
    push Not at hcon
    have hne : ∀ c u, #W < 2 * #(F c u) → u ≠ c := by
      rintro c u h rfl
      obtain ⟨v, hv⟩ : (F u u).Nonempty := card_pos.1 (by omega)
      have hv := (mem_filter.1 hv).2
      have := cut_isolated hv.2.symm
      exact hv.1 (this ▸ hn v)
    obtain ⟨c0⟩ := hT.connected.nonempty
    obtain ⟨u0, hu0⟩ := hcon c0
    obtain ⟨⟨c, u⟩, hcu, hmin⟩ := exists_min_image
      (univ.filter fun p : ι × ι => #W < 2 * #(F p.1 p.2))
      (fun p => #(univ.filter fun a => (cut T p.1).Reachable a p.2)) ⟨(c0, u0), by simpa using hu0⟩
    simp only [mem_filter, mem_univ, true_and] at hcu hmin
    have huc := hne c u hcu
    obtain ⟨y, hyc, hyu⟩ : ∃ y, T.Adj y c ∧ (cut T c).Reachable y u := by
      obtain ⟨p⟩ := hT.connected.preconnected u c
      obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {a | (cut T c).Reachable a u}
        (SimpleGraph.Reachable.refl _) (fun h => huc (cut_isolated h))
      have h3 : d.fst ≠ c := by
        intro e
        apply huc
        apply cut_isolated
        rw [← e] at h1 ⊢
        exact h1
      by_cases h4 : d.snd = c
      · exact ⟨d.fst, h4 ▸ d.adj, h1⟩
      · refine (h2 ?_).elim
        have : (cut T c).Adj d.snd d.fst := ⟨d.adj.symm, h4, h3⟩
        exact this.reachable.trans h1
    obtain ⟨u', hu'⟩ := hcon y
    have huy := hne y u' hu'
    obtain ⟨v, hv⟩ : (F c u ∩ F y u').Nonempty := by
      rw [← card_pos]
      have h1 := card_union_add_card_inter (F c u) (F y u')
      have h2 : #(F c u ∪ F y u') ≤ #W :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      omega
    rw [mem_inter] at hv
    have v1 := (mem_filter.1 hv.1).2.2
    have v2 := (mem_filter.1 hv.2).2.2
    have hcn : ¬ (cut T y).Reachable (n v) c := fun h =>
      cut_bridge hT.isAcyclic hyc (v1.trans hyu.symm) h
    have := hmin (y, u') hu'
    refine absurd this (not_le.2 (card_lt_card ?_))
    refine (ssubset_iff_of_subset ?_).2 ⟨y, by simpa using hyu, ?_⟩
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact (cut_switch (hb.trans v2.symm) hcn).trans v1
    · simp only [mem_filter, mem_univ, true_and]
      exact fun h => huy (cut_isolated h)
  -- group the branches
  let l : V → (cut T c).ConnectedComponent := fun v => (cut T c).connectedComponentMk (n v)
  let W' := W.filter fun v => v ∉ D.bag c
  have hw : ∀ J : Finset (cut T c).ConnectedComponent,
      ∑ j ∈ J, #(W'.filter fun v => l v = j) = #(W'.filter fun v => l v ∈ J) := fun J =>
    sum_card_fiberwise_eq_card_filter W' J l
  obtain ⟨J, hJ1, hJ2⟩ := group (fun j => #(W'.filter fun v => l v = j)) #W (by
      intro j
      induction j using SimpleGraph.ConnectedComponent.ind with | _ u
      refine le_trans ?_ (hc u)
      gcongr
      intro v hv
      simp only [W', F, l, mem_filter, SimpleGraph.ConnectedComponent.eq] at hv ⊢
      exact ⟨hv.1.1, hv.1.2, hv.2⟩) (by
      rw [hw]
      exact card_le_card ((filter_subset _ _).trans (filter_subset _ _)))
  rw [hw] at hJ1 hJ2
  refine ⟨univ.filter fun v => v ∉ D.bag c ∧ l v ∈ J, D.bag c, univ.filter fun v => v ∉ D.bag c ∧ l v ∉ J,
    ⟨?_, ?_, ?_, ?_, ?_⟩, hk c, ?_, ?_⟩
  · intro v; simp only [mem_filter, mem_univ, true_and]; tauto
  · intro v; simp only [mem_filter, mem_univ, true_and]; tauto
  · intro v; simp only [mem_filter, mem_univ, true_and]; tauto
  · intro v; simp only [mem_filter, mem_univ, true_and]; tauto
  · intro a ha b hb hab
    simp only [mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨y, hy1, hy2⟩ := D.edge a b hab
    have : l a = l b := SimpleGraph.ConnectedComponent.eq.2
      ((lab a c y ha.1 hy1).trans (lab b c y hb.1 hy2).symm)
    exact hb.2 (this ▸ ha.2)
  · refine le_trans ?_ hJ1
    gcongr
    intro v; simp only [W', mem_filter, mem_inter, mem_univ, true_and]; tauto
  · refine le_trans ?_ hJ2
    gcongr
    intro v; simp only [W', mem_filter, mem_inter, mem_univ, true_and, mem_compl]; tauto

end TWCS
