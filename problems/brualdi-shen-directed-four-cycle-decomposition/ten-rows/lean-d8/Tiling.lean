/-
Layer 4: general facts about splitting into alternating rectangles.
-/
import Statement

/-- Splitting from two commuting involutions: `v` moves inside the column, `h` inside the row. -/
theorem splits_of {m n : ℕ} {M : Fin m → Fin n → ℤ} (hM : ∀ i j, M i j = 1 ∨ M i j = -1)
    {β : Type} [Fintype β] (c : β → Fin m × Fin n) (hc : Function.Injective c) (v h : β → β)
    (vv : ∀ x, v (v x) = x) (hh : ∀ x, h (h x) = x) (vh : ∀ x, v (h x) = h (v x))
    (vc : ∀ x, (c (v x)).2 = (c x).2) (vM : ∀ x, M (c (v x)).1 (c (v x)).2 = - M (c x).1 (c x).2)
    (hr : ∀ x, (c (h x)).1 = (c x).1) (hM' : ∀ x, M (c (h x)).1 (c (h x)).2 = - M (c x).1 (c x).2)
    {S : Finset (Fin m × Fin n)} (hS : ∀ p, p ∈ S ↔ ∃ x, c x = p) : Splits M S := by
  classical
  let orb : β → Finset (Fin m × Fin n) := fun x => {c x, c (v x), c (h x), c (v (h x))}
  have mem_orb : ∀ x y, c y ∈ orb x ↔ y = x ∨ y = v x ∨ y = h x ∨ y = v (h x) := by
    intro x y; simp [orb, hc.eq_iff]
  have orb_of : ∀ x y, c y ∈ orb x → orb y = orb x := by
    intro x y hy
    ext p
    rcases (mem_orb x y).1 hy with rfl | rfl | rfl | rfl
    · rfl
    · simp only [orb, Finset.mem_insert, Finset.mem_singleton, ← vh, vv]; tauto
    · simp only [orb, Finset.mem_insert, Finset.mem_singleton, hh]; tauto
    · simp only [orb, Finset.mem_insert, Finset.mem_singleton, vv]
      rw [show h (v (h x)) = v x by rw [← vh, hh], vv]; tauto
  have orb_c : ∀ x, ∀ p ∈ orb x, ∃ y, c y = p := by
    intro x p hp
    simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h <;> exact ⟨_, h.symm⟩
  refine ⟨Finset.univ.image orb, ?_, ?_, ?_⟩
  · intro r hr'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hr'
    have e1 : c (v x) = ((c (v x)).1, (c x).2) := Prod.ext rfl (vc x)
    have e2 : c (h x) = ((c x).1, (c (h x)).2) := Prod.ext (hr x) rfl
    have e3 : c (v (h x)) = ((c (v x)).1, (c (h x)).2) :=
      Prod.ext (by rw [vh, hr]) (vc (h x))
    have m1 := vM x
    have m2 := hM' x
    have m3 := vM (h x)
    rw [m2, neg_neg, e3] at m3
    rw [e1] at m1; rw [e2] at m2
    simp only at m1 m2 m3
    rcases hM (c x).1 (c x).2 with hx | hx
    · refine ⟨(c x).1, (c (v x)).1, (c x).2, (c (h x)).2, hx, by rw [m1, hx], by rw [m2, hx],
        by rw [m3, hx], ?_⟩
      simp only [orb]; rw [← e1, ← e2, ← e3]
    · refine ⟨(c (v x)).1, (c x).1, (c x).2, (c (h x)).2, by rw [m1, hx]; norm_num, hx,
        by rw [m3, hx], by rw [m2, hx]; norm_num, ?_⟩
      simp only [orb]; rw [← e1, ← e2, ← e3]
      ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · intro p
    rw [hS]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨orb x, Finset.mem_image_of_mem _ (Finset.mem_univ x), (mem_orb x x).2 (Or.inl rfl)⟩
    · rintro ⟨r, hr', hp⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hr'
      exact orb_c x p hp
  · intro r hr1 r' hr2 hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hr1
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hr2
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨z, rfl⟩ := orb_c x p hp
    exact hne ((orb_of x z hp).symm.trans (orb_of y z hq))

theorem Splits.union {m n : ℕ} {M : Fin m → Fin n → ℤ} {S T U : Finset (Fin m × Fin n)}
    (hS : Splits M S) (hT : Splits M T) (hd : Disjoint S T) (hU : ∀ p, p ∈ U ↔ p ∈ S ∨ p ∈ T) :
    Splits M U := by
  classical
  obtain ⟨R, h1, h2, h3⟩ := hS
  obtain ⟨Q, k1, k2, k3⟩ := hT
  have hRQ : ∀ r ∈ R, ∀ q ∈ Q, Disjoint r q := by
    intro r hr q hq
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact Finset.disjoint_left.1 hd ((h2 p).2 ⟨r, hr, hp⟩) ((k2 p).2 ⟨q, hq, hp'⟩)
  refine ⟨R ∪ Q, ?_, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_union.1 hr with h | h
    · exact h1 r h
    · exact k1 r h
  · intro p
    rw [hU, h2, k2]
    simp only [Finset.mem_union, or_and_right, exists_or]
  · intro r hr r' hr' hne
    rcases Finset.mem_union.1 hr with h | h <;> rcases Finset.mem_union.1 hr' with h' | h'
    · exact h3 r h r' h' hne
    · exact hRQ r h r' h'
    · exact (hRQ r' h' r h).symm
    · exact k3 r h r' h' hne

/-- adding rows keeps a splitting -/
theorem Splits.map {m k n : ℕ} {M : Fin k → Fin n → ℤ} (ι : Fin m ↪ Fin k) {S : Finset (Fin m × Fin n)}
    (hS : Splits (fun i j => M (ι i) j) S) :
    Splits M (S.map (ι.prodMap (Function.Embedding.refl _))) := by
  classical
  let e : Fin m × Fin n ↪ Fin k × Fin n := ι.prodMap (Function.Embedding.refl _)
  obtain ⟨R, h1, h2, h3⟩ := hS
  refine ⟨R.image (fun r => r.map e), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r, hr0, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨a, b, j, l, w1, w2, w3, w4, rfl⟩ := h1 r hr0
    exact ⟨ι a, ι b, j, l, w1, w2, w3, w4, by simp [e, Finset.map_insert]⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨r, hr, hqr⟩ := (h2 q).1 hq
      exact ⟨_, Finset.mem_image_of_mem _ hr, Finset.mem_map_of_mem e hqr⟩
    · rintro ⟨r, hr, hp⟩
      obtain ⟨r, hr0, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
      exact Finset.mem_map_of_mem _ ((h2 q).2 ⟨r, hr0, hq⟩)
  · intro r hr r' hr' hne
    obtain ⟨r, hr0, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨r', hr0', rfl⟩ := Finset.mem_image.1 hr'
    rw [Finset.disjoint_map]
    exact h3 r hr0 r' hr0' fun h => hne (by rw [h])

/-- a finite set of signs with sum zero has a sign-reversing involution -/
theorem exists_flip {α : Type} [DecidableEq α] (J : Finset α) (s : α → ℤ)
    (hs : ∀ x ∈ J, s x = 1 ∨ s x = -1) (h0 : ∑ x ∈ J, s x = 0) :
    ∃ φ : α → α, ∀ x ∈ J, φ x ∈ J ∧ φ (φ x) = x ∧ s (φ x) = - s x := by
  classical
  let P := J.filter (fun x => s x = 1)
  let N := J.filter (fun x => ¬ s x = 1)
  have hcard : P.card = N.card := by
    have h1 := Finset.sum_filter_add_sum_filter_not J (fun x => s x = 1) s
    have h2 : ∑ x ∈ P, s x = P.card := by
      rw [Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 hx).2]; simp [P]
    have h3 : ∑ x ∈ N, s x = -(N.card : ℤ) := by
      rw [Finset.sum_congr rfl fun x hx =>
        (hs x (Finset.mem_filter.1 hx).1).resolve_left (Finset.mem_filter.1 hx).2]; simp [N]
    have h4 : (∑ x ∈ P, s x) + ∑ x ∈ N, s x = 0 := h1.trans h0
    rw [h2, h3] at h4; omega
  let e : P ≃ N := Finset.equivOfCardEq hcard
  refine ⟨fun x => if hx : x ∈ P then (e ⟨x, hx⟩ : α) else if hx : x ∈ N then (e.symm ⟨x, hx⟩ : α) else x, ?_⟩
  intro x hx
  by_cases h1 : x ∈ P
  · have hN := (e ⟨x, h1⟩).2
    have hnP : ((e ⟨x, h1⟩ : N) : α) ∉ P := fun h =>
      (Finset.mem_filter.1 hN).2 (Finset.mem_filter.1 h).2
    refine ⟨?_, ?_, ?_⟩
    · simp only [h1, dite_true]; exact (Finset.mem_filter.1 hN).1
    · simp only [h1, dite_true, hnP, dite_false, hN, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [h1, dite_true]
      rw [(hs _ (Finset.mem_filter.1 hN).1).resolve_left (Finset.mem_filter.1 hN).2,
        (Finset.mem_filter.1 h1).2]
  · have h2 : x ∈ N := Finset.mem_filter.2 ⟨hx, fun h => h1 (Finset.mem_filter.2 ⟨hx, h⟩)⟩
    have hP := (e.symm ⟨x, h2⟩).2
    refine ⟨?_, ?_, ?_⟩
    · simp only [h1, h2, dite_true, dite_false]; exact (Finset.mem_filter.1 hP).1
    · simp only [h1, h2, dite_true, dite_false, hP, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [h1, h2, dite_true, dite_false]
      rw [(hs x hx).resolve_left (Finset.mem_filter.1 h2).2, (Finset.mem_filter.1 hP).2]; norm_num

/-- the union of two perfect matchings is bipartite -/
theorem exists_colour {α : Type} (κ ρ : α → α) (kk : ∀ x, κ (κ x) = x) (rr : ∀ x, ρ (ρ x) = x)
    (hk : ∀ x, κ x ≠ x) (hr : ∀ x, ρ x ≠ x) :
    ∃ ψ : α → Bool, ∀ x, ψ (κ x) = !ψ x ∧ ψ (ρ x) = !ψ x := by
  classical
  let K : Equiv.Perm α := ⟨κ, κ, kk, kk⟩
  let P : Equiv.Perm α := ⟨ρ, ρ, rr, rr⟩
  let π : Equiv.Perm α := K * P
  have hPinv : P⁻¹ = P := rfl
  have hKinv : K⁻¹ = K := rfl
  have hπinv : π⁻¹ = P * K := by simp [π, mul_inv_rev, hPinv, hKinv]
  have hPP : P * P = 1 := by ext x; exact rr x
  have hKK : K * K = 1 := by ext x; exact kk x
  have conj : ∀ m : ℤ, P * π ^ m = π ^ (-m) * P := by
    intro m
    have h1 : P * π * P⁻¹ = π⁻¹ := by rw [hπinv, hPinv]; simp only [π]; rw [mul_assoc, mul_assoc, hPP, mul_one]
    have h2 : P * π ^ m * P⁻¹ = π ^ (-m) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rw [← h2, inv_mul_cancel_right]
  have hno : ∀ x, ¬ π.SameCycle x (ρ x) := by
    rintro x ⟨k, hx⟩
    have hx : (π ^ k) x = P x := hx
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · apply hr ((π ^ m) x)
      change (P * π ^ m) x = _
      rw [conj, Equiv.Perm.mul_apply, ← hx, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; ring
    · apply hk ((π ^ (m + 1)) x)
      have h1 : K = π * P := by simp only [π]; rw [mul_assoc, hPP, mul_one]
      have h2 : K * π ^ (m + 1) = π ^ (-m) * P := by
        rw [h1, mul_assoc, conj, ← mul_assoc, ← zpow_one_add]
        congr 2; ring
      change (K * π ^ (m + 1)) x = _
      rw [h2, Equiv.Perm.mul_apply, ← hx, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; ring
  let st := Equiv.Perm.SameCycle.setoid π
  let q : α → Quotient st := fun x => Quotient.mk st x
  have hq : ∀ x y, q x = q y ↔ π.SameCycle x y := fun x y => Quotient.eq (r := st)
  have q1 : ∀ x, q (κ x) = q (ρ x) := by
    intro x
    refine ((hq _ _).2 ⟨1, ?_⟩).symm
    change κ (ρ (ρ x)) = κ x
    rw [rr]
  have q2 : ∀ x, q (ρ (κ x)) = q x := by
    intro x
    refine (hq _ _).2 ⟨1, ?_⟩
    change κ (ρ (ρ (κ x))) = x
    rw [rr, kk]
  let r : Quotient st → Quotient st → Prop := WellOrderingRel
  have tri : ∀ a b, a ≠ b → (r b a ↔ ¬ r a b) := by
    intro a b hab
    constructor
    · intro h h'; exact asymm_of WellOrderingRel h h'
    · intro h
      rcases trichotomous_of WellOrderingRel a b with h' | h' | h'
      · exact absurd h' h
      · exact absurd h' hab
      · exact h'
  have hne : ∀ x, q x ≠ q (ρ x) := fun x h => hno x ((hq _ _).1 h)
  refine ⟨fun x => decide (r (q x) (q (ρ x))), fun x => ⟨?_, ?_⟩⟩
  · simp only [q1, q2, tri _ _ (hne x), decide_not]
  · simp only [rr, tri _ _ (hne x), decide_not]
