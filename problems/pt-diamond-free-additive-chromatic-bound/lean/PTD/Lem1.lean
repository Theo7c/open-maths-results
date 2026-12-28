import PTD.Path
import PTD.Low

/-! # Paper Lemma 1: few vertices lie in two big lines -/

namespace PTD
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `v` lies in two lines meeting `D` in at least `n` vertices. -/
def TwoBig (G : SimpleGraph V) (D : Finset V) (n : ℕ) (v : V) : Prop :=
  ∃ L M, IsLine G L ∧ IsLine G M ∧ L ≠ M ∧ v ∈ L ∧ v ∈ M ∧ n ≤ #(L ∩ D) ∧ n ≤ #(M ∩ D)

/-- The sets `D_i`. -/
noncomputable def DD (G : SimpleGraph V) (K : Finset V) (n : ℕ → ℕ) : ℕ → Finset V
  | 0 => K
  | i + 1 => (DD G K n i).filter fun v => TwoBig G (DD G K n i) (n i) v

theorem DD_succ_subset (K : Finset V) (n : ℕ → ℕ) (i : ℕ) : DD G K n (i + 1) ⊆ DD G K n i :=
  filter_subset _ _

/-- One step of the path construction in Claim 1. -/
theorem path_step (hG : DF G) {L D : Finset V} (hL : IsLine G L) {p : ℕ → V} {j : ℕ}
    (hp : IndPath G p (j + 1)) (hpj : p j ∈ L) (hout : ∀ i < j, p i ∉ L)
    (hbig : j + 1 < #(L ∩ D)) :
    ∃ q : ℕ → V, ∃ x ∈ D, x ∈ L ∧ x ≠ p j ∧ IndPath G q (j + 2) ∧ (∀ i ≤ j, q i = p i) ∧
      q (j + 1) = x := by
  have hex : ∃ x ∈ L ∩ D, x ≠ p j ∧ ∀ i < j, ¬ G.Adj (p i) x := by
    by_contra hcon
    push Not at hcon
    have hch : ∀ x ∈ L ∩ D, ∃ i ∈ range (j + 1), (i = j ∧ x = p j) ∨ (i < j ∧ G.Adj (p i) x) := by
      intro x hx
      by_cases h : x = p j
      · exact ⟨j, by simp, Or.inl ⟨rfl, h⟩⟩
      · obtain ⟨i, hi, h'⟩ := hcon x hx h
        exact ⟨i, by simp; omega, Or.inr ⟨hi, h'⟩⟩
    choose! g hg1 hg2 using hch
    have := card_le_card_of_injOn g hg1 (by
      intro x hx y hy hxy
      have h1 := hg2 x hx
      have h2 := hg2 y hy
      rw [← hxy] at h2
      rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
      · rw [b, d]
      · omega
      · omega
      · exact F1 hG hL (hout _ a) (mem_inter.1 hx).1 (mem_inter.1 hy).1 b d)
    rw [card_range] at this
    omega
  obtain ⟨x, hx, hne, hna⟩ := hex
  obtain ⟨hxL, hxD⟩ := mem_inter.1 hx
  obtain ⟨q, h1, h2, h3⟩ := hp.extend (hL.adj hpj hxL hne.symm)
    fun i hi => ⟨fun e => hout i hi (e ▸ hxL), hna i hi⟩
  exact ⟨q, x, hxD, hxL, hne, h1, h2, h3⟩

/-- Claim 1: `D_{r+1}` is empty when `G` has no induced path on `r + 2` vertices. -/
theorem claim1 (hG : DF G) {r : ℕ} (hpath : ∀ p, ¬ IndPath G p (r + 2)) (K : Finset V)
    (n : ℕ → ℕ) (hn : ∀ i ≤ r, r + 2 ≤ n i) : DD G K n (r + 1) = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
  have main : ∀ j ≤ r, ∃ (p : ℕ → V) (L : Finset V), IndPath G p (j + 1) ∧ IsLine G L ∧
      p j ∈ L ∧ (∀ i < j, p i ∉ L) ∧ n (r - j) ≤ #(L ∩ DD G K n (r - j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨-, L, -, hL, -, -, hvL, -, hb, -⟩ := mem_filter.1 hv
      exact ⟨fun _ => v, L, indPath_one v, hL, hvL, fun i hi => by omega, hb⟩
    | succ j ih =>
      intro hj
      obtain ⟨p, L, hp, hL, hpL, hout, hb⟩ := ih (by omega)
      have h1 := hn (r - j) (by omega)
      obtain ⟨q, x, hxD, hxL, hxp, hq, hqp, hqx⟩ := path_step hG hL hp hpL hout
        (D := DD G K n (r - j)) (by omega)
      rw [show r - j = r - (j + 1) + 1 by omega] at hxD
      obtain ⟨-, M1, M2, hM1, hM2, hM, h1M, h2M, hb1, hb2⟩ := mem_filter.1 hxD
      have : ∃ M, IsLine G M ∧ M ≠ L ∧ x ∈ M ∧ n (r - (j + 1)) ≤ #(M ∩ DD G K n (r - (j + 1))) := by
        by_cases h : M1 = L
        · exact ⟨M2, hM2, fun e => hM (h.trans e.symm), h2M, hb2⟩
        · exact ⟨M1, hM1, h, h1M, hb1⟩
      obtain ⟨M, hMl, hML, hxM, hMb⟩ := this
      refine ⟨q, M, hq, hMl, hqx ▸ hxM, ?_, hMb⟩
      intro i hi hiM
      rcases Nat.lt_or_ge i j with h | h
      · have h2 := hq i (j + 1) (by omega) (by omega)
        rw [hqx] at h2
        have := h2.2.1 (hMl.adj hiM hxM h2.1)
        omega
      · obtain rfl : i = j := by omega
        rw [hqp i le_rfl] at hiM
        exact hML (F2 hG hMl hL hxp hxM hiM hxL hpL)
  obtain ⟨p, L, hp, hL, hpL, hout, hb⟩ := main r le_rfl
  have h1 := hn (r - r) (by omega)
  obtain ⟨q, x, -, -, -, hq, -⟩ := path_step hG hL hp hpL hout (D := DD G K n (r - r)) (by omega)
  exact hpath q hq

/-- Claim 2. -/
theorem claim2 [Fintype V] (K : Finset V) (n : ℕ → ℕ) (i : ℕ) (hn : 2 * n (i + 1) ≤ n i) :
    #(DD G K n (i + 1) \ DD G K n (i + 2)) ≤ #(DD G K n i \ DD G K n (i + 1)) := by
  set D := DD G K n i with hD
  set E := DD G K n (i + 1) with hE
  set F := DD G K n (i + 2) with hF
  have hED : E ⊆ D := DD_succ_subset K n i
  let S := (univ : Finset (Finset V)).filter fun L =>
    IsLine G L ∧ n i ≤ #(L ∩ D) ∧ #(L ∩ E) < n (i + 1)
  have h1 : E \ F ⊆ S.biUnion fun L => L ∩ (E \ F) := by
    intro v hv
    obtain ⟨hvE, hvF⟩ := mem_sdiff.1 hv
    obtain ⟨-, L, M, hL, hM, hLM, hvL, hvM, hbL, hbM⟩ := mem_filter.1 hvE
    rw [mem_biUnion]
    by_cases h : #(L ∩ E) < n (i + 1)
    · exact ⟨L, by simp only [S, mem_filter, mem_univ, true_and]; exact ⟨hL, hbL, h⟩,
        mem_inter.2 ⟨hvL, hv⟩⟩
    by_cases h' : #(M ∩ E) < n (i + 1)
    · exact ⟨M, by simp only [S, mem_filter, mem_univ, true_and]; exact ⟨hM, hbM, h'⟩,
        mem_inter.2 ⟨hvM, hv⟩⟩
    exact absurd (mem_filter.2 ⟨hvE, L, M, hL, hM, hLM, hvL, hvM, not_lt.1 h, not_lt.1 h'⟩) hvF
  have h2 : ∀ L ∈ S, #(L ∩ (E \ F)) ≤ #(L ∩ (D \ E)) := by
    intro L hL
    simp only [S, mem_filter, mem_univ, true_and] at hL
    have a : #(L ∩ (E \ F)) ≤ #(L ∩ E) := card_le_card (inter_subset_inter_left sdiff_subset)
    have b : #(L ∩ D) ≤ #(L ∩ (D \ E)) + #(L ∩ E) := by
      refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
      obtain ⟨x, y⟩ := mem_inter.1 hv
      by_cases h : v ∈ E <;> simp [x, y, h]
    omega
  have h3 : (S : Set (Finset V)).PairwiseDisjoint fun L => L ∩ (D \ E) := by
    intro L hL M hM hLM
    simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hL hM
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨x, y⟩ := mem_inter.1 hv
    obtain ⟨z, -⟩ := mem_inter.1 hv'
    obtain ⟨y1, y2⟩ := mem_sdiff.1 y
    exact y2 (mem_filter.2 ⟨y1, L, M, hL.1, hM.1, hLM, x, z, hL.2.1, hM.2.1⟩)
  calc #(E \ F) ≤ ∑ L ∈ S, #(L ∩ (E \ F)) := (card_le_card h1).trans card_biUnion_le
    _ ≤ ∑ L ∈ S, #(L ∩ (D \ E)) := sum_le_sum h2
    _ = #(S.biUnion fun L => L ∩ (D \ E)) := (card_biUnion h3).symm
    _ ≤ #(D \ E) := card_le_card (biUnion_subset.2 fun L _ => inter_subset_right)

/-- **Paper Lemma 1**, with `t = r + 2` and `N = t * 2 ^ t`. -/
theorem lemma1 [Fintype V] (hG : DF G) {r : ℕ} (hpath : ∀ p, ¬ IndPath G p (r + 2))
    (K : Finset V) :
    #K ≤ (r + 1) * #(K.filter fun v => ¬ TwoBig G K ((r + 2) * 2 ^ (r + 2)) v) := by
  let n : ℕ → ℕ := fun i => (r + 2) * 2 ^ (r + 2 - i)
  have hD := claim1 hG hpath K n fun i _ => Nat.le_mul_of_pos_right _ (by positivity)
  have hA : ∀ i ≤ r, #(DD G K n i \ DD G K n (i + 1)) ≤ #(DD G K n 0 \ DD G K n 1) := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih =>
      intro hi
      refine (claim2 K n i (le_of_eq ?_)).trans (ih (by omega))
      simp only [n]
      rw [show r + 2 - i = r + 2 - (i + 1) + 1 by omega, pow_succ]
      ring
  have hs : ∀ i ≤ r + 1, #K ≤ i * #(DD G K n 0 \ DD G K n 1) + #(DD G K n i) := by
    intro i
    induction i with
    | zero => intro _; simp [DD]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hA i (by omega)
      have h3 := card_sdiff_add_card_eq_card (DD_succ_subset (G := G) K n i)
      rw [Nat.succ_mul]
      omega
  have h := hs (r + 1) le_rfl
  rw [hD, card_empty, add_zero] at h
  have e : DD G K n 0 \ DD G K n 1 = K.filter fun v => ¬ TwoBig G K ((r + 2) * 2 ^ (r + 2)) v := by
    ext v
    constructor
    · intro h'
      obtain ⟨a, b⟩ := mem_sdiff.1 h'
      exact mem_filter.2 ⟨a, fun c => b (mem_filter.2 ⟨a, c⟩)⟩
    · intro h'
      obtain ⟨a, b⟩ := mem_filter.1 h'
      exact mem_sdiff.2 ⟨a, fun c => b (mem_filter.1 c).2⟩
  rwa [e] at h

end PTD
