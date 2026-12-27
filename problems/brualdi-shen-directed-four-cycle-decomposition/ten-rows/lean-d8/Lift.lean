/-
Layer 6: D(8) gives the ten-row statement, and its digraph form for K_{10,n}.
Independent of the checker.
-/
import Tiling

/-! ### From eight rows to ten -/

theorem tenRows_of_D8 (hD : StatementD8) : StatementTenRows := by
  classical
  intro n M hM hr hc
  let ι : Fin 8 ↪ Fin 10 := Fin.castAddEmb 2
  let r : Bool → Fin 10 := fun t => bif t then 8 else 9
  have hsum10 : ∀ g : Fin 10 → ℤ, ∑ i, g i = ∑ i, g (ι i) + (g 8 + g 9) := by
    intro g
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]; rfl
  have hrow : ∀ x : Fin 10, (∃ i, ι i = x) ∨ ∃ t, r t = x := by decide
  have hιr : ∀ i t, ι i ≠ r t := by decide
  have hrinj : Function.Injective r := by decide
  let W : Fin 8 → Fin n → ℤ := fun i j => M (ι i) j
  have hW : ∀ j, ∑ i, W i j = -(M 8 j + M 9 j) := fun j => by
    have := hc j; rw [hsum10] at this; simp only [W]; linarith
  obtain ⟨X, x1, x2, x3, x4⟩ := hD n W (fun i j => hM _ j) (fun i => hr _) (fun j => by
    rw [hW]; rcases hM 8 j with h | h <;> rcases hM 9 j with h' | h' <;> rw [h, h'] <;> norm_num)
  -- a deleted cell lies in a column where the two extra rows agree, with the opposite sign
  have hagree : ∀ p ∈ X, ∀ t, M (r t) p.2 = - W p.1 p.2 := by
    intro p hp t
    have h := x1 p hp
    rw [hW] at h
    have hp' : W p.1 p.2 = 1 ∨ W p.1 p.2 = -1 := hM _ _
    have key : M 8 p.2 = - W p.1 p.2 ∧ M 9 p.2 = - W p.1 p.2 := by
      rcases hp' with h0 | h0 <;> rcases hM 8 p.2 with h1 | h1 <;> rcases hM 9 p.2 with h2 | h2 <;>
        rw [h0, h1, h2] at h ⊢ <;>
        first | (exfalso; norm_num at h; done) | (constructor <;> norm_num)
    cases t
    · exact key.2
    · exact key.1
  -- the other deleted cell of the column
  have hcol : ∀ p ∈ X, (X.filter fun q => q.2 = p.2).card = 2 := by
    intro p hp
    have h := x2 p.2
    have h1 := x1 p hp
    have hp' : W p.1 p.2 = 1 ∨ W p.1 p.2 = -1 := hM _ _
    rcases hp' with h0 | h0 <;> rw [h0] at h1
    · rw [show ∑ i, W i p.2 = 2 by linarith] at h; norm_num at h; exact_mod_cast h
    · rw [show ∑ i, W i p.2 = -2 by linarith] at h; norm_num at h; exact_mod_cast h
  have hκ : ∀ p : X, ∃ q : X, q ≠ p ∧ q.1.2 = p.1.2 ∧ ∀ z ∈ X, z.2 = p.1.2 → z = p.1 ∨ z = q.1 := by
    rintro ⟨p, hp⟩
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (hcol p hp)
    have ha : a ∈ X.filter fun q => q.2 = p.2 := by rw [he]; simp
    have hb : b ∈ X.filter fun q => q.2 = p.2 := by rw [he]; simp
    have hpm : p ∈ X.filter fun q => q.2 = p.2 := Finset.mem_filter.2 ⟨hp, rfl⟩
    have hall : ∀ z ∈ X, z.2 = p.2 → z = a ∨ z = b := by
      intro z hz hz2
      have : z ∈ X.filter fun q => q.2 = p.2 := Finset.mem_filter.2 ⟨hz, hz2⟩
      rw [he] at this; simpa using this
    rw [he] at hpm
    rcases (by simpa using hpm : p = a ∨ p = b) with rfl | rfl
    · exact ⟨⟨b, (Finset.mem_filter.1 hb).1⟩, fun h => hab (congrArg Subtype.val h).symm,
        (Finset.mem_filter.1 hb).2, hall⟩
    · exact ⟨⟨a, (Finset.mem_filter.1 ha).1⟩, fun h => hab (congrArg Subtype.val h),
        (Finset.mem_filter.1 ha).2, fun z hz h => (hall z hz h).symm⟩
  choose κ κ1 κ2 κ3 using hκ
  have κκ : ∀ p, κ (κ p) = p := by
    intro p
    rcases κ3 p _ (κ (κ p)).2 ((κ2 (κ p)).trans (κ2 p)) with h | h
    · exact Subtype.ext h
    · exact absurd (Subtype.ext h) (κ1 (κ p))
  have κW : ∀ p, W (κ p).1.1 (κ p).1.2 = W p.1.1 p.1.2 := by
    intro p
    have h1 := hagree _ (κ p).2 true
    have h2 := hagree _ p.2 true
    rw [κ2 p] at h1 ⊢
    linarith
  -- pairing the deleted cells of a row
  have hρ : ∀ i, ∃ φ : Fin 8 × Fin n → Fin 8 × Fin n, ∀ p ∈ X.filter (fun p => p.1 = i),
      φ p ∈ X.filter (fun p => p.1 = i) ∧ φ (φ p) = p ∧ W (φ p).1 (φ p).2 = - W p.1 p.2 :=
    fun i => exists_flip _ (fun p : Fin 8 × Fin n => W p.1 p.2) (fun p _ => hM _ _) (x3 i)
  choose φ hφ using hρ
  have hφ' : ∀ p : X, φ p.1.1 p.1 ∈ X ∧ (φ p.1.1 p.1).1 = p.1.1 ∧ φ p.1.1 (φ p.1.1 p.1) = p.1 ∧
      W (φ p.1.1 p.1).1 (φ p.1.1 p.1).2 = - W p.1.1 p.1.2 := by
    intro p
    obtain ⟨a1, a2, a3⟩ := hφ p.1.1 p.1 (Finset.mem_filter.2 ⟨p.2, rfl⟩)
    exact ⟨(Finset.mem_filter.1 a1).1, (Finset.mem_filter.1 a1).2, a2, a3⟩
  let ρ : X → X := fun p => ⟨φ p.1.1 p.1, (hφ' p).1⟩
  have ρ1 : ∀ p, (ρ p).1.1 = p.1.1 := fun p => (hφ' p).2.1
  have ρW : ∀ p, W (ρ p).1.1 (ρ p).1.2 = - W p.1.1 p.1.2 := fun p => (hφ' p).2.2.2
  have ρρ : ∀ p, ρ (ρ p) = p := by
    intro p
    apply Subtype.ext
    change φ (ρ p).1.1 (φ p.1.1 p.1) = p.1
    rw [ρ1]; exact (hφ' p).2.2.1
  have Wne : ∀ i j, W i j ≠ - W i j := fun i j h => by
    have : W i j = 1 ∨ W i j = -1 := hM _ _
    omega
  obtain ⟨ψ, hψ⟩ := exists_colour κ ρ κκ ρρ κ1 (fun p h => by
    have := ρW p; rw [h] at this; exact Wne _ _ this)
  -- which of the two extra rows receives a deleted cell
  let χ : X → Bool := fun p => xor (ψ p) (decide (W p.1.1 p.1.2 = 1))
  have χκ : ∀ p, χ (κ p) = !χ p := by
    intro p; simp only [χ, κW, (hψ p).1]; cases ψ p <;> simp
  have χρ : ∀ p, χ (ρ p) = χ p := by
    intro p
    have : W p.1.1 p.1.2 = 1 ∨ W p.1.1 p.1.2 = -1 := hM _ _
    simp only [χ, ρW, (hψ p).2]
    rcases this with h | h <;> rw [h] <;> cases ψ p <;> simp
  let T1 : Finset (Fin 10 × Fin n) :=
    Finset.univ.filter fun p => (∃ t, r t = p.1) ∧ M 8 p.2 ≠ M 9 p.2
  let T2 : Finset (Fin 10 × Fin n) :=
    Finset.univ.filter fun p => ((∃ t, r t = p.1) ∧ M 8 p.2 = M 9 p.2) ∨ ∃ q ∈ X, (ι q.1, q.2) = p
  have s1 : Splits M T1 := by
    have hz : ∑ j ∈ Finset.univ.filter (fun j => M 8 j ≠ M 9 j), M 8 j = 0 := by
      have h1 : ∑ j, (M 8 j - M 9 j) = 0 := by rw [Finset.sum_sub_distrib, hr, hr, sub_zero]
      have h2 : ∑ j, (M 8 j - M 9 j) = 2 * ∑ j ∈ Finset.univ.filter (fun j => M 8 j ≠ M 9 j), M 8 j := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases hM 8 j with h | h <;> rcases hM 9 j with h' | h' <;> rw [h, h'] <;> norm_num
      omega
    obtain ⟨μ, hμ⟩ := exists_flip _ (M 8) (fun j _ => hM 8 j) hz
    let β := {j // M 8 j ≠ M 9 j} × Bool
    have hμ' : ∀ j, M 8 j ≠ M 9 j → M 8 (μ j) ≠ M 9 (μ j) ∧ μ (μ j) = j ∧ M 8 (μ j) = - M 8 j := by
      intro j hj
      obtain ⟨a1, a2, a3⟩ := hμ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
      exact ⟨(Finset.mem_filter.1 a1).2, a2, a3⟩
    have h89 : ∀ j, M 8 j ≠ M 9 j → M 9 j = - M 8 j := by
      intro j hj
      have h := hM 8 j
      have h' := hM 9 j
      omega
    refine splits_of hM (β := β) (fun x => (r x.2, x.1.1)) ?_ (fun x => (x.1, !x.2))
      (fun x => (⟨μ x.1.1, (hμ' _ x.1.2).1⟩, x.2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨j, hj⟩, t⟩ ⟨⟨j', hj'⟩, t'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      rw [hrinj h1]
    · intro x; simp
    · intro x; exact Prod.ext (Subtype.ext (hμ' _ x.1.2).2.1) rfl
    · intro x; rfl
    · intro x; rfl
    · rintro ⟨⟨j, hj⟩, t⟩
      have := h89 j hj
      cases t <;> simp only [r, Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] <;> linarith
    · intro x; rfl
    · rintro ⟨⟨j, hj⟩, t⟩
      obtain ⟨a1, _, a3⟩ := hμ' j hj
      have e1 := h89 j hj
      have e2 := h89 _ a1
      cases t <;> simp only [r, Bool.cond_true, Bool.cond_false] <;> linarith
    · rintro ⟨x, j⟩
      simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨t, rfl⟩, h⟩; exact ⟨(⟨j, h⟩, t), rfl⟩
      · rintro ⟨⟨⟨j', h⟩, t⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨⟨t, rfl⟩, h⟩
  have s2 : Splits M T2 := by
    let c : X × Bool → Fin 10 × Fin n := fun x => (bif x.2 then ι x.1.1.1 else r (χ x.1), x.1.1.2)
    refine splits_of hM (β := X × Bool) c ?_ (fun x => (x.1, !x.2)) (fun x => (ρ x.1, x.2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨p, t⟩ ⟨q, t'⟩ h
      simp only [c, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      cases t <;> cases t' <;> simp only [Bool.cond_true, Bool.cond_false] at h1
      · have h1 := hrinj h1
        rcases κ3 p _ q.2 h2.symm with h | h
        · rw [Subtype.ext h]
        · exfalso
          rw [Subtype.ext h, χκ] at h1
          cases hx : χ p <;> rw [hx] at h1 <;> simp at h1
      · exact absurd h1.symm (hιr _ _)
      · exact absurd h1 (hιr _ _)
      · rw [Subtype.ext (Prod.ext (ι.injective h1) h2)]
    · intro x; simp
    · intro x; simp [ρρ]
    · intro x; rfl
    · intro x; rfl
    · rintro ⟨p, t⟩
      have h := hagree _ p.2 (χ p)
      cases t <;> simp only [c, Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false]
      · rw [h, neg_neg]
      · exact h
    · rintro ⟨p, t⟩
      cases t
      · simp only [c, Bool.cond_false, χρ]
      · simp only [c, Bool.cond_true, ρ1]
    · rintro ⟨p, t⟩
      cases t <;> simp only [c, Bool.cond_true, Bool.cond_false]
      · rw [hagree _ (ρ p).2, hagree _ p.2, ρW]
      · exact ρW p
    · rintro ⟨x, j⟩
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨⟨t, rfl⟩, h⟩ | ⟨q, hq, h⟩)
        · -- the column has a deleted cell of each colour
          have hne : ∃ p : X, p.1.2 = j := by
            have h2 := x2 j
            rw [hW, ← h] at h2
            have : (X.filter fun p => p.2 = j).card ≠ 0 := by
              intro h0; rw [h0] at h2
              rcases hM 8 j with h' | h' <;> rw [h'] at h2 <;> norm_num at h2
            obtain ⟨p, hp⟩ := Finset.card_ne_zero.1 this
            exact ⟨⟨p, (Finset.mem_filter.1 hp).1⟩, (Finset.mem_filter.1 hp).2⟩
          obtain ⟨p, rfl⟩ := hne
          by_cases hp : χ p = t
          · exact ⟨(p, false), by simp only [c, Bool.cond_false, hp]⟩
          · refine ⟨(κ p, false), ?_⟩
            have : χ (κ p) = t := by rw [χκ]; cases t <;> simpa using hp
            simp only [c, Bool.cond_false, this, κ2]
        · exact ⟨(⟨q, hq⟩, true), h⟩
      · rintro ⟨⟨p, t⟩, he⟩
        cases t
        · simp only [c, Bool.cond_false, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          left
          refine ⟨⟨_, rfl⟩, ?_⟩
          have h1 := hagree _ p.2 true
          have h2 := hagree _ p.2 false
          simp only [r, Bool.cond_true, Bool.cond_false] at h1 h2
          rw [h1, h2]
        · exact Or.inr ⟨p.1, p.2, he⟩
  have s3 : Splits M (Xᶜ.map (ι.prodMap (Function.Embedding.refl _))) := Splits.map ι x4
  have m3 : ∀ p : Fin 10 × Fin n, p ∈ Xᶜ.map (ι.prodMap (Function.Embedding.refl _)) ↔
      ∃ q ∉ X, (ι q.1, q.2) = p := by
    intro p
    simp only [Finset.mem_map, Finset.mem_compl]; rfl
  have s12 := s1.union s2 (U := T1 ∪ T2) (by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [T1, T2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨⟨t, ht⟩, h1⟩ := h1
    rcases h2 with h2 | ⟨q, _, rfl⟩
    · exact h1 h2.2
    · exact hιr _ _ ht.symm) (fun p => Finset.mem_union)
  refine s12.union s3 ?_ ?_
  · rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨q, hq, rfl⟩ := (m3 p).1 h2
    simp only [T1, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨⟨t, ht⟩, _⟩ | ⟨⟨t, ht⟩, _⟩ | ⟨q', hq', he⟩
    · exact hιr _ _ ht.symm
    · exact hιr _ _ ht.symm
    · simp only [Prod.mk.injEq] at he
      exact hq (Prod.ext (ι.injective he.1) he.2 ▸ hq')
  · rintro ⟨x, j⟩
    simp only [Finset.mem_univ, true_iff, m3, T1, T2, Finset.mem_union, Finset.mem_filter, true_and]
    rcases hrow x with ⟨i, rfl⟩ | ⟨t, rfl⟩
    · by_cases h : (i, j) ∈ X
      · exact Or.inl (Or.inr (Or.inr ⟨_, h, rfl⟩))
      · exact Or.inr ⟨_, h, rfl⟩
    · by_cases h : M 8 j = M 9 j
      · exact Or.inl (Or.inr (Or.inl ⟨⟨t, rfl⟩, h⟩))
      · exact Or.inl (Or.inl ⟨⟨t, rfl⟩, h⟩)

/-! ### Digraph form -/

namespace OMA.S_brualdi_shen_directed_four_cycle_decomposition

theorem sum_sign {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, q x ↔ ¬ p x) (hc : (Finset.univ.filter p).card = (Finset.univ.filter q).card) :
    ∑ x, (if p x then (1 : ℤ) else -1) = 0 := by
  have h1 : ∀ x, (if p x then (1 : ℤ) else -1) = (if p x then 1 else 0) - (if q x then 1 else 0) := by
    intro x; by_cases hp : p x <;> simp [h, hp]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, hc,
    sub_self]

theorem card_inr {m n : ℕ} (P : Fin m ⊕ Fin n → Prop) [DecidablePred P] (h : ∀ i, ¬ P (Sum.inl i)) :
    (Finset.univ.filter P).card = (Finset.univ.filter fun j => P (Sum.inr j)).card := by
  symm
  refine Finset.card_bij (fun j _ => Sum.inr j) ?_ ?_ ?_
  · intro j hj; simpa using hj
  · intro a _ b _ hab; exact Sum.inr_injective hab
  · rintro (i | j) hj
    · exact absurd (Finset.mem_filter.1 hj).2 (h i)
    · exact ⟨j, by simpa using hj, rfl⟩

theorem card_inl {m n : ℕ} (P : Fin m ⊕ Fin n → Prop) [DecidablePred P] (h : ∀ j, ¬ P (Sum.inr j)) :
    (Finset.univ.filter P).card = (Finset.univ.filter fun i => P (Sum.inl i)).card := by
  symm
  refine Finset.card_bij (fun j _ => Sum.inl j) ?_ ?_ ?_
  · intro j hj; simpa using hj
  · intro a _ b _ hab; exact Sum.inl_injective hab
  · rintro (i | j) hj
    · exact ⟨i, by simpa using hj, rfl⟩
    · exact absurd (Finset.mem_filter.1 hj).2 (h j)

/-- the closed walk a → j → b → l → a -/
def cyc {m n : ℕ} (a b : Fin m) (j l : Fin n) : Fin 4 → Fin m ⊕ Fin n :=
  ![Sum.inl a, Sum.inr j, Sum.inl b, Sum.inr l]

theorem cyc_inj {m n : ℕ} {a b : Fin m} {j l : Fin n} (hab : a ≠ b) (hjl : j ≠ l) :
    Function.Injective (cyc a b j l) := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp [cyc, hab, hjl, hab.symm, hjl.symm] at hxy ⊢

theorem cyc_mem {m n : ℕ} {a b : Fin m} {j l : Fin n} {x : Fin m} {y : Fin n} (t : Fin 4)
    (h : (cyc a b j l t = Sum.inl x ∧ cyc a b j l (t + 1) = Sum.inr y) ∨
      (cyc a b j l t = Sum.inr y ∧ cyc a b j l (t + 1) = Sum.inl x)) :
    (x, y) ∈ ({(a, j), (b, j), (a, l), (b, l)} : Finset (Fin m × Fin n)) := by
  fin_cases t <;> simp [cyc] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

theorem decomp_of_splits {m n : ℕ} {D : Digraph (Fin m ⊕ Fin n)} [DecidableRel D.Adj]
    (hO : IsOrientationOf D (completeBipartiteGraph (Fin m) (Fin n)))
    (hS : Splits (fun i j => if D.Adj (Sum.inl i) (Sum.inr j) then (1 : ℤ) else -1) Finset.univ) :
    HasDirectedFourCycleDecomposition D := by
  classical
  have hK : ∀ i j, (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl i) (Sum.inr j) := by simp
  have hrev : ∀ i j, D.Adj (Sum.inr j) (Sum.inl i) ↔ ¬ D.Adj (Sum.inl i) (Sum.inr j) := by
    intro i j; have := hO.2 _ _ (hK i j); tauto
  have hnl : ∀ i i', ¬ D.Adj (Sum.inl i) (Sum.inl i') := fun i i' h => by simpa using hO.1 _ _ h
  have hnr : ∀ j j', ¬ D.Adj (Sum.inr j) (Sum.inr j') := fun j j' h => by simpa using hO.1 _ _ h
  obtain ⟨R, h1, h2, h3⟩ := hS
  have huniq : ∀ r ∈ R, ∀ r' ∈ R, ∀ p, p ∈ r → p ∈ r' → r = r' := by
    intro r hr r' hr' p hp hp'
    by_contra hne
    exact Finset.disjoint_left.1 (h3 r hr r' hr' hne) hp hp'
  let e : Fin R.card ≃ R := R.equivFin.symm
  have h1' : ∀ i : Fin R.card, ∃ a b j l, D.Adj (Sum.inl a) (Sum.inr j) ∧ ¬ D.Adj (Sum.inl b) (Sum.inr j) ∧
      ¬ D.Adj (Sum.inl a) (Sum.inr l) ∧ D.Adj (Sum.inl b) (Sum.inr l) ∧
      (e i).1 = {(a, j), (b, j), (a, l), (b, l)} := by
    intro i
    obtain ⟨a, b, j, l, w1, w2, w3, w4, w⟩ := h1 _ (e i).2
    refine ⟨a, b, j, l, ?_, ?_, ?_, ?_, w⟩
    · by_contra h; simp [h] at w1
    · intro h; simp [h] at w2
    · intro h; simp [h] at w3
    · by_contra h; simp [h] at w4
  choose a b j l w1 w2 w3 w4 w using h1'
  have hab : ∀ i, a i ≠ b i := fun i h => w2 i (h ▸ w1 i)
  have hjl : ∀ i, j i ≠ l i := fun i h => w3 i (h ▸ w1 i)
  refine ⟨R.card, fun i => cyc (a i) (b i) (j i) (l i), ?_, ?_⟩
  · intro i
    constructor
    · exact cyc_inj (hab i) (hjl i)
    · intro t
      fin_cases t
      · exact w1 i
      · exact (hrev _ _).2 (w2 i)
      · exact w4 i
      · exact (hrev _ _).2 (w3 i)
  · have hidx : ∀ i i' p, p ∈ (e i).1 → p ∈ (e i').1 → i = i' := fun i i' p hp hp' =>
      e.injective (Subtype.ext (huniq _ (e i).2 _ (e i').2 p hp hp'))
    have hget : ∀ p, ∃ i, p ∈ (e i).1 := by
      intro p
      obtain ⟨r, hr, hp⟩ := (h2 p).1 (Finset.mem_univ p)
      exact ⟨e.symm ⟨r, hr⟩, by simpa using hp⟩
    rintro (x | y) (x' | y') huv
    · exact absurd huv (hnl _ _)
    · obtain ⟨i, hi⟩ := hget (x, y')
      have hi' := hi
      rw [w i] at hi'
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi'
      have huni : ∀ t : Fin 4, cyc (a i) (b i) (j i) (l i) t = Sum.inl x → ∀ q : Fin R.card × Fin 4,
          cyc (a q.1) (b q.1) (j q.1) (l q.1) q.2 = Sum.inl x ∧
          cyc (a q.1) (b q.1) (j q.1) (l q.1) (q.2 + 1) = Sum.inr y' → q = (i, t) := by
        rintro t ht ⟨i', t'⟩ hq
        obtain rfl : i' = i := hidx _ _ (x, y') (by rw [w i']; exact cyc_mem t' (Or.inl hq)) hi
        exact congrArg (Prod.mk i') (cyc_inj (hab i') (hjl i') (hq.1.trans ht.symm))
      rcases hi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(i, 0), ⟨rfl, rfl⟩, huni 0 rfl⟩
      · exact absurd huv (w2 i)
      · exact absurd huv (w3 i)
      · exact ⟨(i, 2), ⟨rfl, rfl⟩, huni 2 rfl⟩
    · have huv := (hrev _ _).1 huv
      obtain ⟨i, hi⟩ := hget (x', y)
      have hi' := hi
      rw [w i] at hi'
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi'
      have huni : ∀ t : Fin 4, cyc (a i) (b i) (j i) (l i) t = Sum.inr y → ∀ q : Fin R.card × Fin 4,
          cyc (a q.1) (b q.1) (j q.1) (l q.1) q.2 = Sum.inr y ∧
          cyc (a q.1) (b q.1) (j q.1) (l q.1) (q.2 + 1) = Sum.inl x' → q = (i, t) := by
        rintro t ht ⟨i', t'⟩ hq
        obtain rfl : i' = i := hidx _ _ (x', y) (by rw [w i']; exact cyc_mem t' (Or.inr hq)) hi
        exact congrArg (Prod.mk i') (cyc_inj (hab i') (hjl i') (hq.1.trans ht.symm))
      rcases hi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (w1 i) huv
      · exact ⟨(i, 1), ⟨rfl, rfl⟩, huni 1 rfl⟩
      · exact ⟨(i, 3), ⟨rfl, rfl⟩, huni 3 rfl⟩
      · exact absurd (w4 i) huv
    · exact absurd huv (hnr _ _)

/-- **Layer 6.** D(8) implies the K_{10,n} statement. -/
theorem sizeTen_of_D8 (hD : StatementD8) : SizeTen := by
  intro n _ D _ hO hE
  have hK : ∀ i j, (completeBipartiteGraph (Fin 10) (Fin n)).Adj (Sum.inl i) (Sum.inr j) := by simp
  have hrev : ∀ i j, D.Adj (Sum.inr j) (Sum.inl i) ↔ ¬ D.Adj (Sum.inl i) (Sum.inr j) := by
    intro i j; have := hO.2 _ _ (hK i j); tauto
  have hnl : ∀ i i', ¬ D.Adj (Sum.inl i) (Sum.inl i') := fun i i' h => by simpa using hO.1 _ _ h
  have hnr : ∀ j j', ¬ D.Adj (Sum.inr j) (Sum.inr j') := fun j j' h => by simpa using hO.1 _ _ h
  refine decomp_of_splits hO (tenRows_of_D8 hD n _ ?_ ?_ ?_)
  · intro i j; split <;> simp
  · intro i
    have h := hE (Sum.inl i)
    unfold indegree outdegree at h
    rw [card_inr _ fun i' => hnl i' i, card_inr _ fun i' => hnl i i'] at h
    exact sum_sign _ (fun j => D.Adj (Sum.inr j) (Sum.inl i)) (fun j => hrev i j) h.symm
  · intro j
    have h := hE (Sum.inr j)
    unfold indegree outdegree at h
    rw [card_inl _ fun j' => hnr j' j, card_inl _ fun j' => hnr j j'] at h
    exact sum_sign _ (fun i => D.Adj (Sum.inr j) (Sum.inl i)) (fun i => hrev i j) h

end OMA.S_brualdi_shen_directed_four_cycle_decomposition
#print axioms OMA.S_brualdi_shen_directed_four_cycle_decomposition.sizeTen_of_D8
