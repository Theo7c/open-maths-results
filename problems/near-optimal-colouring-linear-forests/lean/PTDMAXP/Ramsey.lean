import Mathlib

/-! # A finite Ramsey theorem for families indexed by triples

`tree3`: a finite colouring of pairs of triples `(a, p, s)` becomes, on large subsets of the
indices, a function of the order type of the pair. It replaces all "passing to large subsets". -/

namespace PTDMAXP
open Finset

theorem prehom {κ : Type} [Finite κ] (L : ℕ) : ∃ N, ∀ (c : ℕ → ℕ → κ) (S : Finset ℕ), N ≤ #S →
    ∃ (φ : ℕ → ℕ) (f : ℕ → κ), (∀ s < L, φ s ∈ S) ∧ (∀ s t, s < t → t < L → φ s < φ t) ∧
      ∀ s t, s < t → t < L → c (φ s) (φ t) = f s := by
  classical
  cases nonempty_fintype κ
  induction L with
  | zero => exact ⟨0, fun c S _ => ⟨id, fun s => c s s, by simp, by simp, by simp⟩⟩
  | succ L ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨Fintype.card κ * N + 1, fun c S hS => ?_⟩
    have hne : S.Nonempty := card_pos.1 (by omega)
    let m := S.min' hne
    have hm : m ∈ S := S.min'_mem hne
    have : Nonempty κ := ⟨c 0 0⟩
    obtain ⟨k, -, hk⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := S.erase m)
      (t := (univ : Finset κ)) (f := c m) (n := N) (fun _ _ => mem_univ _) univ_nonempty (by
        rw [card_erase_of_mem hm, card_univ]; omega)
    obtain ⟨φ, f, h1, h2, h3⟩ := hN c _ hk
    have h1' : ∀ s < L, φ s ∈ S ∧ m < φ s ∧ c m (φ s) = k := fun s hs => by
      have := mem_filter.1 (h1 s hs)
      have h' := mem_erase.1 this.1
      exact ⟨h'.2, lt_of_le_of_ne (S.min'_le _ h'.2) (Ne.symm h'.1), this.2⟩
    refine ⟨fun s => if s = 0 then m else φ (s - 1), fun s => if s = 0 then k else f (s - 1),
      ?_, ?_, ?_⟩
    · intro s hs
      by_cases h : s = 0
      · simpa [h] using hm
      · simpa [h] using (h1' (s - 1) (by omega)).1
    · intro s t hst ht
      have h0 : t ≠ 0 := by omega
      by_cases h : s = 0
      · simpa [h, h0] using (h1' (t - 1) (by omega)).2.1
      · simpa [h, h0] using h2 (s - 1) (t - 1) (by omega) (by omega)
    · intro s t hst ht
      have h0 : t ≠ 0 := by omega
      by_cases h : s = 0
      · simpa [h, h0] using (h1' (t - 1) (by omega)).2.2
      · simpa [h, h0] using h3 (s - 1) (t - 1) (by omega) (by omega)

/-- **Ramsey's theorem** for pairs. -/
theorem ramsey2 {κ : Type} [Finite κ] (q : ℕ) : ∃ N, ∀ c : ℕ → ℕ → κ, ∃ φ : ℕ → ℕ,
    (∀ s < q, φ s < N) ∧ (∀ s t, s < t → t < q → φ s < φ t) ∧
      ∃ k, ∀ s t, s < t → t < q → c (φ s) (φ t) = k := by
  classical
  cases nonempty_fintype κ
  obtain ⟨N, hN⟩ := prehom (κ := κ) (Fintype.card κ * q)
  refine ⟨N, fun c => ?_⟩
  have : Nonempty κ := ⟨c 0 0⟩
  obtain ⟨φ, f, h1, h2, h3⟩ := hN c (range N) (by simp)
  obtain ⟨k, -, hk⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := range (Fintype.card κ * q))
      (t := (univ : Finset κ)) (f := f) (n := q) (fun _ _ => mem_univ _) univ_nonempty (by
        rw [card_range, card_univ])
  obtain ⟨T, hT, hTq⟩ := exists_subset_card_eq hk
  let e := T.orderEmbOfFin hTq
  have he : ∀ x, e x < Fintype.card κ * q ∧ f (e x) = k := fun x => by
    have := mem_filter.1 (hT (T.orderEmbOfFin_mem hTq x))
    exact ⟨mem_range.1 this.1, this.2⟩
  refine ⟨fun s => if h : s < q then φ (e ⟨s, h⟩) else 0, ?_, ?_, k, ?_⟩
  · intro s hs
    simpa [hs] using h1 _ (he ⟨s, hs⟩).1
  · intro s t hst ht
    have hs : s < q := by omega
    simp only [hs, ht, dite_true]
    exact h2 _ _ (e.strictMono (by simpa using hst)) (he _).1
  · intro s t hst ht
    have hs : s < q := by omega
    simp only [hs, ht, dite_true]
    rw [h3 _ _ (e.strictMono (by simpa using hst)) (he _).1, (he _).2]

/-- Finitely many sequences at once: the colour of `(i, s), (j, t)` depends only on `i`, `j`, and
for `i = j` on the order of `s`, `t`. -/
theorem ramseyProd {κ ι : Type} [Finite κ] [Finite ι] (q : ℕ) :
    ∃ N, ∀ c : ι → ℕ → ι → ℕ → κ, ∃ φ : ι → ℕ → ℕ,
      (∀ i, ∀ s < q, φ i s < N) ∧ (∀ i s t, s < t → t < q → φ i s < φ i t) ∧
      ∀ i j s t s' t', s < q → t < q → s' < q → t' < q →
        (i = j → (s < t ↔ s' < t') ∧ (t < s ↔ t' < s')) →
        c i (φ i s) j (φ j t) = c i (φ i s') j (φ j t') := by
  classical
  cases nonempty_fintype ι
  let e := Fintype.equivFin ι
  obtain ⟨N, hN⟩ := ramsey2 (κ := ι × ι → κ × κ × κ) (Fintype.card ι * q + 1)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨φ, h1, h2, k, h3⟩ := hN fun x y ij =>
    (c ij.1 x ij.2 y, c ij.1 y ij.2 x, c ij.1 x ij.2 x)
  have hb : ∀ i s, s < q → (e i).val * q + s < Fintype.card ι * q := fun i s hs => by
    calc (e i).val * q + s < (e i).val * q + q := by omega
      _ = ((e i).val + 1) * q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (e i).isLt
  have hlt : ∀ i j s t, s < q → (e i).val < (e j).val →
      (e i).val * q + s < (e j).val * q + t := fun i j s t hs hij => by
    calc (e i).val * q + s < (e i).val * q + q := by omega
      _ = ((e i).val + 1) * q := by ring
      _ ≤ (e j).val * q := Nat.mul_le_mul_right _ hij
      _ ≤ _ := by omega
  have k1 : ∀ i j x y, x < y → y < Fintype.card ι * q → c i (φ x) j (φ y) = (k (i, j)).1 :=
    fun i j x y hxy hy => by
      have := congrFun (h3 x y hxy (by omega)) (i, j)
      rw [← this]
  have k2 : ∀ i j x y, x < y → y < Fintype.card ι * q → c i (φ y) j (φ x) = (k (i, j)).2.1 :=
    fun i j x y hxy hy => by
      have := congrFun (h3 x y hxy (by omega)) (i, j)
      rw [← this]
  have k3 : ∀ i j x, x < Fintype.card ι * q → c i (φ x) j (φ x) = (k (i, j)).2.2 :=
    fun i j x hx => by
      have := congrFun (h3 x _ hx (by omega)) (i, j)
      rw [← this]
  refine ⟨fun i s => φ ((e i).val * q + s), fun i s hs => h1 _ (by have := hb i s hs; omega),
    fun i s t hst ht => h2 _ _ (by omega) (by have := hb i t ht; omega), ?_⟩
  intro i j s t s' t' hs ht hs' ht' hij
  rcases lt_trichotomy (e i).val (e j).val with h | h | h
  · rw [k1 _ _ _ _ (hlt i j s t hs h) (hb _ _ ht), k1 _ _ _ _ (hlt i j s' t' hs' h) (hb _ _ ht')]
  · obtain rfl : i = j := e.injective (Fin.ext h)
    obtain ⟨h4, h5⟩ := hij rfl
    rcases lt_trichotomy s t with h' | h' | h'
    · rw [k1 _ _ _ _ (by omega) (hb _ _ ht), k1 _ _ _ _ (by omega) (hb _ _ ht')]
    · obtain rfl : s = t := h'
      obtain rfl : s' = t' := by omega
      rw [k3 _ _ _ (hb _ _ hs), k3 _ _ _ (hb _ _ hs')]
    · rw [k2 _ _ _ _ (by omega) (hb _ _ hs), k2 _ _ _ _ (by omega) (hb _ _ hs')]
  · rw [k2 _ _ _ _ (hlt j i t s ht h) (hb _ _ hs), k2 _ _ _ _ (hlt j i t' s' ht' h) (hb _ _ hs')]

/-- Two pairs of triples have the same (lexicographic) order type. -/
def ST (a p s b q t a' p' s' b' q' t' : ℕ) : Prop :=
  (a < b ↔ a' < b') ∧ (b < a ↔ b' < a') ∧ (a = b → (p < q ↔ p' < q') ∧ (q < p ↔ q' < p') ∧
    (p = q → (s < t ↔ s' < t') ∧ (t < s ↔ t' < s')))

/-- The Ramsey theorem for families indexed by triples. -/
theorem tree3 {κ : Type} [Finite κ] (Q : ℕ) (hQ : 2 ≤ Q) :
    ∃ N, ∀ c : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → κ, ∃ (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) (γ : ℕ → ℕ → ℕ → ℕ),
      (∀ a < Q, α a < N) ∧ (∀ a < Q, ∀ p < Q, β a p < N) ∧
      (∀ a < Q, ∀ p < Q, ∀ s < Q, γ a p s < N) ∧
      (∀ a b, a < b → b < Q → α a < α b) ∧ (∀ a < Q, ∀ p q, p < q → q < Q → β a p < β a q) ∧
      (∀ a < Q, ∀ p < Q, ∀ s t, s < t → t < Q → γ a p s < γ a p t) ∧
      ∀ a p s b q t a' p' s' b' q' t',
        (a < Q ∧ p < Q ∧ s < Q ∧ b < Q ∧ q < Q ∧ t < Q) →
        (a' < Q ∧ p' < Q ∧ s' < Q ∧ b' < Q ∧ q' < Q ∧ t' < Q) →
        ST a p s b q t a' p' s' b' q' t' →
        c (α a) (β a p) (γ a p s) (α b) (β b q) (γ b q t) =
          c (α a') (β a' p') (γ a' p' s') (α b') (β b' q') (γ b' q' t') := by
  classical
  let κ2 := κ × κ × κ
  let κ1 := κ2 × κ2 × κ2
  obtain ⟨N1, hN1⟩ := ramseyProd (κ := κ1) (ι := Unit) Q
  obtain ⟨N2, hN2⟩ := ramseyProd (κ := κ2) (ι := Fin N1) Q
  obtain ⟨N3, hN3⟩ := ramseyProd (κ := κ) (ι := Fin N1 × Fin N2) Q
  refine ⟨max N1 (max N2 N3), fun c => ?_⟩
  obtain ⟨g, g1, g2, g3⟩ := hN3 fun i s j t => c i.1 i.2 s j.1 j.2 t
  let G : ℕ → ℕ → ℕ → ℕ := fun a p s =>
    if h : a < N1 ∧ p < N2 then g (⟨a, h.1⟩, ⟨p, h.2⟩) s else 0
  let c2 : ℕ → ℕ → ℕ → ℕ → κ2 := fun a p b q =>
    (c a p (G a p 0) b q (G b q 1), c a p (G a p 1) b q (G b q 0), c a p (G a p 0) b q (G b q 0))
  have G3 : ∀ a p b q s t s' t', a < N1 → p < N2 → b < N1 → q < N2 →
      s < Q → t < Q → s' < Q → t' < Q →
      (a = b → p = q → (s < t ↔ s' < t') ∧ (t < s ↔ t' < s')) →
      c a p (G a p s) b q (G b q t) = c a p (G a p s') b q (G b q t') := by
    intro a p b q s t s' t' ha hp hb hq hs ht hs' ht' h
    have := g3 (⟨a, ha⟩, ⟨p, hp⟩) (⟨b, hb⟩, ⟨q, hq⟩) s t s' t' hs ht hs' ht' (fun h' => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h'
      exact h h'.1 h'.2)
    simpa [G, ha, hp, hb, hq] using this
  obtain ⟨f, f1, f2, f3⟩ := hN2 fun i s j t => c2 i s j t
  let F : ℕ → ℕ → ℕ := fun a p => if h : a < N1 then f ⟨a, h⟩ p else 0
  let c1 : ℕ → ℕ → κ1 := fun a b =>
    (c2 a (F a 0) b (F b 1), c2 a (F a 1) b (F b 0), c2 a (F a 0) b (F b 0))
  have F1 : ∀ a p, a < N1 → p < Q → F a p < N2 := fun a p ha hp => by
    simpa [F, ha] using f1 ⟨a, ha⟩ p hp
  have F2 : ∀ a p q, a < N1 → p < q → q < Q → F a p < F a q := fun a p q ha hp hq => by
    simpa [F, ha] using f2 ⟨a, ha⟩ p q hp hq
  have F3 : ∀ a b s t s' t', a < N1 → b < N1 →
      s < Q → t < Q → s' < Q → t' < Q → (a = b → (s < t ↔ s' < t') ∧ (t < s ↔ t' < s')) →
      c2 a (F a s) b (F b t) = c2 a (F a s') b (F b t') := by
    intro a b s t s' t' ha hb hs ht hs' ht' h
    have := f3 ⟨a, ha⟩ ⟨b, hb⟩ s t s' t' hs ht hs' ht' (fun h' => by
      simp only [Fin.mk.injEq] at h'
      exact h h')
    simpa [F, ha, hb] using this
  obtain ⟨α, a1, a2, a3⟩ := hN1 fun _ s _ t => c1 s t
  refine ⟨α (), fun a p => F (α () a) p, fun a p s => G (α () a) (F (α () a) p) s, ?_, ?_, ?_,
    a2 (), ?_, ?_, ?_⟩
  · intro a ha; exact (a1 () a ha).trans_le (le_max_left _ _)
  · intro a ha p hp
    exact (F1 _ _ (a1 () a ha) hp).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  · intro a ha p hp s hs
    have h1 := a1 () a ha
    have h2 := F1 _ p h1 hp
    have := g1 (⟨_, h1⟩, ⟨_, h2⟩) s hs
    simp only [G, h1, h2, and_self, dite_true]
    exact this.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  · intro a ha p q hp hq; exact F2 _ _ _ (a1 () a ha) hp hq
  · intro a ha p hp s t hs ht
    have h1 := a1 () a ha
    have h2 := F1 _ p h1 hp
    have := g2 (⟨_, h1⟩, ⟨_, h2⟩) s t hs ht
    simpa only [G, h1, h2, and_self, dite_true] using this
  · rintro a p s b q t a' p' s' b' q' t' ⟨ha, hp, hs, hb, hq, ht⟩ ⟨ha', hp', hs', hb', hq', ht'⟩
      ⟨o1, o2, o3⟩
    have A : ∀ x, x < Q → α () x < N1 := fun x hx => a1 () x hx
    have inj : ∀ x y, x < Q → y < Q → α () x = α () y → x = y := by
      intro x y hx hy h
      rcases lt_trichotomy x y with h' | h' | h'
      · have := a2 () x y h' hy; omega
      · exact h'
      · have := a2 () y x h' hx; omega
    have injF : ∀ x p q, x < Q → p < Q → q < Q → F (α () x) p = F (α () x) q → p = q := by
      intro x p q hx hp hq h
      rcases lt_trichotomy p q with h' | h' | h'
      · have := F2 (α () x) p q (A x hx) h' hq; omega
      · exact h'
      · have := F2 (α () x) q p (A x hx) h' hp; omega
    have e1 : c1 (α () a) (α () b) = c1 (α () a') (α () b') :=
      a3 () () a b a' b' ha hb ha' hb' fun _ => ⟨o1, o2⟩
    have key : ∀ x y z w, x < Q → y < Q → z < Q → w < Q → ∀ u v, u < Q → v < Q →
        (x = y → (z < w ↔ u < v) ∧ (w < z ↔ v < u)) →
        c2 (α () x) (F (α () x) z) (α () y) (F (α () y) w) =
          c2 (α () x) (F (α () x) u) (α () y) (F (α () y) v) :=
      fun x y z w hx hy hz hw u v hu hv h => F3 _ _ _ _ _ _ (A x hx) (A y hy) hz hw hu hv
        fun h' => h (inj _ _ hx hy h')
    have e2 : c2 (α () a) (F (α () a) p) (α () b) (F (α () b) q) =
        c2 (α () a') (F (α () a') p') (α () b') (F (α () b') q') := by
      by_cases hab : a = b
      · have hab' : a' = b' := by omega
        obtain ⟨o4, o5, -⟩ := o3 hab
        rcases lt_trichotomy p q with h | h | h
        · rw [key a b p q ha hb hp hq 0 1 (by omega) (by omega) (by omega),
            key a' b' p' q' ha' hb' hp' hq' 0 1 (by omega) (by omega) (by omega)]
          exact congrArg (fun z => z.1) e1
        · rw [key a b p q ha hb hp hq 0 0 (by omega) (by omega) (by omega),
            key a' b' p' q' ha' hb' hp' hq' 0 0 (by omega) (by omega) (by omega)]
          exact congrArg (fun z => z.2.2) e1
        · rw [key a b p q ha hb hp hq 1 0 (by omega) (by omega) (by omega),
            key a' b' p' q' ha' hb' hp' hq' 1 0 (by omega) (by omega) (by omega)]
          exact congrArg (fun z => z.2.1) e1
      · have hab' : a' ≠ b' := by omega
        rw [key a b p q ha hb hp hq 0 0 (by omega) (by omega) (by omega),
            key a' b' p' q' ha' hb' hp' hq' 0 0 (by omega) (by omega) (by omega)]
        exact congrArg (fun z => z.2.2) e1
    have key2 : ∀ x y z w u v, x < Q → y < Q → z < Q → w < Q → u < Q → v < Q → ∀ i j,
        i < Q → j < Q → (x = y → z = w → (u < v ↔ i < j) ∧ (v < u ↔ j < i)) →
        c (α () x) (F (α () x) z) (G (α () x) (F (α () x) z) u)
          (α () y) (F (α () y) w) (G (α () y) (F (α () y) w) v) =
        c (α () x) (F (α () x) z) (G (α () x) (F (α () x) z) i)
          (α () y) (F (α () y) w) (G (α () y) (F (α () y) w) j) := by
      intro x y z w u v hx hy hz hw hu hv i j hi hj h
      refine G3 _ _ _ _ _ _ _ _ (A x hx) (F1 _ _ (A x hx) hz) (A y hy) (F1 _ _ (A y hy) hw)
        hu hv hi hj fun h1 h2 => ?_
      obtain rfl := inj _ _ hx hy h1
      exact h rfl (injF _ _ _ hx hz hw h2)
    by_cases hpq : a = b ∧ p = q
    · have hpq' : a' = b' ∧ p' = q' := by
        have := o3 hpq.1; omega
      obtain ⟨-, -, o6⟩ := o3 hpq.1
      obtain ⟨o6, o7⟩ := o6 hpq.2
      rcases lt_trichotomy s t with h | h | h
      · rw [key2 a b p q s t ha hb hp hq hs ht 0 1 (by omega) (by omega) (by omega),
          key2 a' b' p' q' s' t' ha' hb' hp' hq' hs' ht' 0 1 (by omega) (by omega) (by omega)]
        exact congrArg (fun z => z.1) e2
      · rw [key2 a b p q s t ha hb hp hq hs ht 0 0 (by omega) (by omega) (by omega),
          key2 a' b' p' q' s' t' ha' hb' hp' hq' hs' ht' 0 0 (by omega) (by omega) (by omega)]
        exact congrArg (fun z => z.2.2) e2
      · rw [key2 a b p q s t ha hb hp hq hs ht 1 0 (by omega) (by omega) (by omega),
          key2 a' b' p' q' s' t' ha' hb' hp' hq' hs' ht' 1 0 (by omega) (by omega) (by omega)]
        exact congrArg (fun z => z.2.1) e2
    · have hpq' : ¬ (a' = b' ∧ p' = q') := by
        rintro ⟨h1, h2⟩
        have h3 : a = b := by omega
        have := o3 h3; omega
      rw [key2 a b p q s t ha hb hp hq hs ht 0 0 (by omega) (by omega) (by omega),
        key2 a' b' p' q' s' t' ha' hb' hp' hq' hs' ht' 0 0 (by omega) (by omega) (by omega)]
      exact congrArg (fun z => z.2.2) e2

end PTDMAXP
