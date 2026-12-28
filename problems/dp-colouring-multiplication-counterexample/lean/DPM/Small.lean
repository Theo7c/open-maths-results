import DPM.Basic

/-! The case `a ≤ 2`. -/
namespace DPM
open Finset

/-- `(1,1)`-DP-colorable graphs have no edges. -/
theorem edgeless {V : Type} {G : SimpleGraph V} (h : DPColorable G 1 1) (u v : V) :
    ¬ G.Adj u v := by
  intro huv
  obtain ⟨S, hS, h1⟩ := h V G (fun v => {v})
    { nonempty := fun u => ⟨u, rfl⟩
      disjoint := fun u v h => Set.disjoint_singleton.2 h
      union := by ext x; simp
      indep := fun u => Set.pairwise_singleton _ _
      edge := by rintro u v - ⟨a, rfl, b, rfl, h⟩; exact h
      matching := by rintro u v - a - b rfl b' rfl - -; rfl } (fun u => Set.ncard_singleton u)
  have hm : ∀ x, x ∈ S := by
    intro x
    obtain ⟨y, hy, hyx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.one_le_iff_ne_zero.1 (h1 x))
    exact Set.mem_singleton_iff.1 hyx ▸ hy
  exact hS (hm u) (hm v) huv.ne huv

theorem z2 : ∀ a b : ZMod 2, a ≠ b → b = a + 1 := by decide
theorem z2' : ∀ a b l : ZMod 2, b = a + l → a = b + l := by decide

/-- `(2,1)`-DP-colorable graphs have no cycles: an edge that is not a bridge gives a bad cover. -/
theorem acyclic {V : Type} {G : SimpleGraph V} (h : DPColorable G 2 1) : G.IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  set l : ZMod 2 := (p.length : ZMod 2) with hl
  let rel : V × ZMod 2 → V × ZMod 2 → Prop := fun a b =>
    if s(a.1, b.1) = s(u, v) then b.2 = a.2 + l else a.2 = b.2
  have rs : ∀ a b, rel a b → rel b a := by
    intro a b hab
    simp only [rel] at hab ⊢
    rw [Sym2.eq_swap]
    split_ifs with hc
    · rw [ite_eq_left hc] at hab; exact z2' _ _ _ hab
    · rw [ite_eq_right hc] at hab; exact hab.symm
  let H : SimpleGraph (V × ZMod 2) :=
    { Adj := fun a b => G.Adj a.1 b.1 ∧ rel a b
      symm := ⟨fun a b hab => ⟨hab.1.symm, rs a b hab.2⟩⟩
      loopless := ⟨fun a ha => G.loopless.irrefl _ ha.1⟩ }
  obtain ⟨S, hS, h1⟩ := h (V × ZMod 2) H (fun v => {a | a.1 = v})
    { nonempty := fun u => ⟨(u, 0), rfl⟩
      disjoint := fun u v h => Set.disjoint_left.2 (by rintro a rfl hb; exact h hb)
      union := by ext x; simp
      indep := by rintro u a rfl b hb - hab; exact hab.1.ne hb.symm
      edge := by rintro u v - ⟨a, rfl, b, rfl, h⟩; exact h.1
      matching := by
        rintro x y - a rfl b rfl b' hb' h h'
        have e : b'.1 = b.1 := hb'
        refine Prod.ext e.symm ?_
        have h := h.2
        have h' := h'.2
        simp only [rel, e] at h h'
        split_ifs at h h' with hc
        · rw [h, h']
        · rw [← h, ← h'] }
    (by
      intro x
      have : {a : V × ZMod 2 | a.1 = x} = (fun i : ZMod 2 => (x, i)) '' Set.univ := by
        ext ⟨a, i⟩; simp [eq_comm]
      rw [this, Set.ncard_image_of_injective _ (fun i j h => (Prod.ext_iff.1 h).2),
        Set.ncard_univ, Nat.card_zmod])
  have hc : ∀ x, ∃ i, (x, i) ∈ S := by
    intro x
    obtain ⟨⟨y, i⟩, hy, hyx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.one_le_iff_ne_zero.1 (h1 x))
    have : y = x := hyx
    exact ⟨i, this ▸ hy⟩
  choose c hc using hc
  have ind : ∀ a b, G.Adj a b → ¬ rel (a, c a) (b, c b) := fun a b hab hr =>
    hS (hc a) (hc b) (fun e => hab.ne (Prod.ext_iff.1 e).1) ⟨hab, hr⟩
  have walk : ∀ (a b : V) (q : (G.deleteEdges {s(u, v)}).Walk a b), c b = c a + (q.length : ZMod 2) := by
    intro a b q
    induction q with
    | nil => simp
    | cons hab q ih =>
      rw [SimpleGraph.deleteEdges_adj] at hab
      have h3 := ind _ _ hab.1
      simp only [rel] at h3
      rw [ite_eq_right (show ¬ s(_, _) = s(u, v) by simpa using hab.2)] at h3
      rw [ih, z2 _ _ h3, SimpleGraph.Walk.length_cons]
      push_cast
      ring
  exact ind u v huv (by simp only [rel, ite_true]; exact walk u v p)

/-- Greedy colouring of a tree by removing leaves. -/
theorem tree_greedy {W : Type} (R : W → W → Prop) (hs : ∀ a b, R a b → R b a) (t : ℕ) (n : ℕ) :
    ∀ (V : Type) [Fintype V], Fintype.card V = n → ∀ (T : SimpleGraph V), T.IsTree →
    ∀ F : V → Finset W, (∀ v, 2 * t ≤ (F v).card) →
    (∀ u v, T.Adj u v → ∀ a ∈ F u, ∀ b ∈ F v, ∀ b' ∈ F v, R a b → R a b' → b = b') →
    ∃ C : V → Finset W, (∀ v, C v ⊆ F v) ∧ (∀ v, (C v).card = t) ∧
      ∀ u v, T.Adj u v → ∀ a ∈ C u, ∀ b ∈ C v, ¬ R a b := by
  classical
  induction n with
  | zero =>
    intro V _ hV T hT
    have := hT.connected.nonempty
    exact absurd hV Fintype.card_ne_zero
  | succ n ih =>
    intro V _ hV T hT F hF hM
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · choose C hC hCc using fun v => exists_subset_card_eq (show t ≤ (F v).card by have := hF v; omega)
      exact ⟨C, hC, hCc, fun u v h => absurd (Subsingleton.elim u v) h.ne⟩
    · obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hvu, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hv
      have hT' : (T.induce ({v}ᶜ : Set V)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
      obtain ⟨C, hC, hCc, hCa⟩ := ih ({v}ᶜ : Set V)
        (by rw [Fintype.card_compl_set, hV]; simp) _ hT' (fun x => F x) (fun x => hF x)
        (fun a b hab => hM a b hab)
      have huv : u ≠ v := hvu.ne'
      let u' : ({v}ᶜ : Set V) := ⟨u, huv⟩
      obtain ⟨F', hF', hc', hn'⟩ := keep (F v) (C u') R
        (fun k hk w hw w' hw' => hM u v hvu.symm k (hC u' hk) w hw w' hw')
      obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq
        (show t ≤ F'.card by have := hF v; have := hCc u'; omega)
      refine ⟨fun x => if hx : x = v then D else C ⟨x, hx⟩, fun x => ?_, fun x => ?_, ?_⟩
      · by_cases hx : x = v
        · subst hx; simpa using hD.trans hF'
        · simpa [hx] using hC ⟨x, hx⟩
      · by_cases hx : x = v
        · simpa [hx] using hDc
        · simpa [hx] using hCc ⟨x, hx⟩
      · intro x y hxy a ha b hb
        dsimp only at ha hb
        by_cases hx : x = v
        · subst hx
          have hy : y = u := hu y hxy
          subst hy
          simp only [dite_eq_left] at ha
          rw [dite_eq_right huv] at hb
          exact fun h => hn' a (hD ha) b hb (hs _ _ h)
        · by_cases hy : y = v
          · subst hy
            have hx' : x = u := hu x hxy.symm
            subst hx'
            simp only [dite_eq_left] at hb
            rw [dite_eq_right hx] at ha
            exact hn' b (hD hb) a ha
          · rw [dite_eq_right hx] at ha
            rw [dite_eq_right hy] at hb
            exact hCa ⟨x, hx⟩ ⟨y, hy⟩ hxy a ha b hb

theorem forest_colorable {V : Type} [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (t : ℕ) (ht : 1 ≤ t) : DPColorable G (2 * t) t := by
  classical
  have := Fintype.ofFinite V
  intro W H L hc hL
  obtain ⟨hf, F, hF, hFc⟩ := fibres (by omega) hL
  obtain ⟨T, hGT, -, hT⟩ := (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    le_top hG
  obtain ⟨C, hC, hCc, hCa⟩ := tree_greedy H.Adj (fun _ _ h => h.symm) t _ V rfl T hT F
    (fun v => (hFc v).ge) (by
      intro u v huv a ha b hb b' hb' h h'
      rw [hF] at ha hb hb'
      exact hc.matching u v (hc.edge u v huv.ne ⟨a, ha, b, hb, h⟩) a ha b hb b' hb' h h')
  exact colorable_of_choice hc hf C (fun v a ha => (hF v a).1 (hC v ha)) (fun v => (hCc v).ge)
    (fun u v h => hCa u v (hGT h))

theorem smallCase : SmallCase := by
  intro V _ _ G a t h1 h2 ht h
  obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
  · intro W H L hc hL
    obtain ⟨hf, F, hF, hFc⟩ := fibres (by omega) hL
    exact colorable_of_choice hc hf F (fun v a ha => (hF v a).1 ha) (fun v => by rw [hFc v]; omega)
      (fun u v huv => absurd huv (edgeless h u v))
  · exact forest_colorable (acyclic h) t ht

end DPM
