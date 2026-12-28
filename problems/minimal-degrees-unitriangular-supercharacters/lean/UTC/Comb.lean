import UTC.Defs
/-! Combinatorics of arcs, crossings and chains. -/
namespace UTC
variable {n : ℕ} {Λ : SetPartition n}

lemma IsArc.lt {i j : Fin n} (h : IsArc Λ i j) : i < j := h.1

lemma IsArc.right_unique {i j j' : Fin n} (h : IsArc Λ i j) (h' : IsArc Λ i j') : j = j' := by
  obtain ⟨h1, P, hP, hi, hj, hc⟩ := h
  obtain ⟨h1', P', hP', hi', hj', hc'⟩ := h'
  have : P = P' := Λ.disjoint.elim_finset hP hP' i hi hi'
  subst this
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd ⟨h1, h⟩ (hc' j hj)
  · exact h
  · exact absurd ⟨h1', h⟩ (hc j' hj')

lemma IsArc.left_unique {i i' j : Fin n} (h : IsArc Λ i j) (h' : IsArc Λ i' j) : i = i' := by
  obtain ⟨h1, P, hP, hi, hj, hc⟩ := h
  obtain ⟨h1', P', hP', hi', hj', hc'⟩ := h'
  have : P = P' := Λ.disjoint.elim_finset hP hP' j hj hj'
  subst this
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd ⟨h, h1'⟩ (hc i' hi')
  · exact h
  · exact absurd ⟨h, h1⟩ (hc' i hi)

lemma mem_cN {i j : Fin n} : (i, j) ∈ cN Λ ↔ i < j ∧ ∀ l, IsArc Λ i l → l ≤ j := by
  simp [cN]

lemma mem_Cr {i j : Fin n} :
    (i, j) ∈ Cr Λ ↔ ∃ k l, IsArc Λ i k ∧ IsArc Λ j l ∧ i < j ∧ j < k ∧ k < l := by
  simp [Cr]

/-- all positions above the diagonal -/
def Phi (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

/-- `𝒮 = 𝒩 ∪ Cr(Λ)` -/
def cS (Λ : SetPartition n) : Finset (Fin n × Fin n) := cN Λ ∪ Cr Λ

lemma disjoint_cN_Cr : Disjoint (cN Λ) (Cr Λ) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  obtain ⟨k, l, h3, -, -, h4, -⟩ := mem_Cr.1 h2
  exact absurd ((mem_cN.1 h1).2 k h3) (not_le.2 h4)

lemma card_cS : (cS Λ).card = (cN Λ).card + (Cr Λ).card :=
  Finset.card_union_of_disjoint disjoint_cN_Cr

lemma cS_lt {i j : Fin n} (h : (i, j) ∈ cS Λ) : i < j := by
  rcases Finset.mem_union.1 h with h | h
  · exact (mem_cN.1 h).1
  · obtain ⟨_, _, _, _, h, _⟩ := mem_Cr.1 h; exact h

lemma card_Phi : (Phi n).card = (cN Λ).card + d Λ := by
  classical
  have h1 : Phi n = cN Λ ∪ (arcs Λ).biUnion
      (fun p => (Finset.Ioo p.1 p.2).image fun k => (p.1, k)) := by
    ext ⟨i, j⟩
    simp only [Phi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_cN,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioo, arcs, Prod.mk.injEq, Prod.exists]
    constructor
    · intro h
      by_cases h2 : ∀ l, IsArc Λ i l → l ≤ j
      · exact Or.inl ⟨h, h2⟩
      · push Not at h2
        obtain ⟨l, hl, hl'⟩ := h2
        exact Or.inr ⟨i, l, hl, j, ⟨h, hl'⟩, rfl, rfl⟩
    · rintro (h | ⟨a, b, -, k, ⟨h, -⟩, rfl, rfl⟩)
      · exact h.1
      · exact h
  rw [h1, Finset.card_union_of_disjoint, Finset.card_biUnion, d]
  · congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective p.1), Fin.card_Ioo]
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' hne
    simp only [arcs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨i, j⟩ h h'
    simp only [Finset.mem_image, Prod.mk.injEq] at h h'
    obtain ⟨_, _, rfl, _⟩ := h
    obtain ⟨_, _, rfl, _⟩ := h'
    exact hne (by rw [hp.right_unique hp'])
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h h'
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioo, arcs, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists] at h'
    obtain ⟨a, b, h1, k, ⟨-, h2⟩, rfl, rfl⟩ := h'
    exact absurd ((mem_cN.1 h).2 b h1) (not_le.2 h2)

/-- The 2-chains `(a, b, c, k, l)`, recorded by their second crossing `(b, c)`. -/
def twoChains (Λ : SetPartition n) : Finset (Fin n × Fin n) :=
  (Cr Λ).filter fun p => ∃ a, IsArc Λ a p.2 ∧ a < p.1

lemma maxChains_finite (Λ : SetPartition n) : {c | IsMaxChain Λ c}.Finite := by
  refine (List.finite_length_le (Fin n) n).subset ?_
  rintro c ⟨k, ⟨-, -, h, -⟩, -⟩
  have h2 : c.Nodup := h.imp fun h => ne_of_lt h
  simpa using h2.length_le_card

lemma exists_maxChain {b c : Fin n} (h : (b, c) ∈ Cr Λ) (hno : ¬ ∃ a, IsArc Λ a c ∧ a < b) :
    ∃ t, IsMaxChain Λ (b :: c :: t) := by
  obtain ⟨k, l, h1, h2, h3, h4, h5⟩ := mem_Cr.1 h
  let Q : ℕ → Prop := fun k => ∃ t, IsKChain Λ k (b :: c :: t)
  have hQ1 : Q 1 := by
    refine ⟨[k, l], le_rfl, rfl, ?_, ?_⟩
    · simp [h3, h4, h5, h3.trans h4, h4.trans h5, (h3.trans h4).trans h5]
    · intro j hj
      have : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases this with rfl | rfl
      · exact h1
      · exact h2
  have hb : ∀ k, Q k → k + 3 ≤ n := by
    rintro k ⟨t, -, hl, hp, -⟩
    have h2 : (b :: c :: t).Nodup := hp.imp fun h => ne_of_lt h
    rw [← hl]; simpa using h2.length_le_card
  obtain ⟨k, hk, hk'⟩ : ∃ k, Q k ∧ ¬ Q (k + 1) := by
    by_contra hcon
    push Not at hcon
    have : ∀ k, Q (k + 1) := fun k => by
      induction k with
      | zero => exact hQ1
      | succ k ih => exact hcon _ ih
    have := hb _ (this n)
    omega
  obtain ⟨t, ht⟩ := hk
  refine ⟨t, k, ht, ?_⟩
  rintro c' hc' ⟨s, r, rfl⟩
  have hlen := hc'.2.1
  have hlen' := ht.2.1
  simp only [List.length_append, hlen'] at hlen
  rcases s with _ | ⟨z, s⟩
  · exact hk' ⟨t ++ r, by simpa using hc'⟩
  · simp only [List.length_cons] at hlen
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs
    refine hno ⟨z, ?_, ?_⟩
    · exact hc'.2.2.2 0 (by simp)
    · have := hc'.2.2.1
      simp only [List.cons_append, List.nil_append, List.pairwise_cons] at this
      exact this.1 b (by simp)

/-- `|Cr(Λ)| ≤ m(Λ) + #(2-chains)`. (Equality holds; only this half is used.) -/
lemma card_Cr_le : (Cr Λ).card ≤ m Λ + (twoChains Λ).card := by
  classical
  have h1 : ((Cr Λ).filter fun p => ¬ ∃ a, IsArc Λ a p.2 ∧ a < p.1).card ≤ m Λ := by
    have h2 : ∀ p ∈ (Cr Λ).filter fun p => ¬ ∃ a, IsArc Λ a p.2 ∧ a < p.1,
        ∃ t, IsMaxChain Λ (p.1 :: p.2 :: t) := by
      rintro ⟨b, c⟩ hp
      rw [Finset.mem_filter] at hp
      exact exists_maxChain hp.1 hp.2
    choose! t ht using h2
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun p => p.1 :: p.2 :: t p) (fun p hp => ht p hp) ?_
      (maxChains_finite Λ)
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    simp only [List.cons.injEq] at h
    rw [h.1, h.2.1]
  have := Finset.card_filter_add_card_filter_not (s := Cr Λ)
    (fun p => ∃ a, IsArc Λ a p.2 ∧ a < p.1)
  unfold twoChains
  omega

end UTC
