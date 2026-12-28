import BAND67.Band

/-! Section 4: `T` is the increasing union of the finite subsemigroups `TN n`. -/

namespace BAND67

def D.idx : D → ℕ
  | .g i | .h i | .q i => i
  | _ => 0

def Gen.idx : Gen → ℕ
  | .F j => j
  | _ => 0

theorem idx_act (G : Gen) (d : D) : (act G d).idx ≤ d.idx := by
  cases G <;> cases d <;> simp only [act] <;> (try split_ifs) <;> simp [D.idx]

theorem idx_ev (G : Gen) (l : List Gen) (d : D) : ((ev G l).f d).idx ≤ d.idx := by
  induction l generalizing G with
  | nil => exact idx_act G d
  | cons H l ih => exact (idx_act G _).trans (ih H)

/-- Elements built from points and generators of index at most `n`. -/
def TN (n : ℕ) : Subsemigroup Amb where
  carrier := {x | (∃ d : D, d.idx ≤ n ∧ x = pt d) ∨
    ∃ G l, (∀ H ∈ G :: l, H.idx ≤ n) ∧ x = ev G l}
  mul_mem' := by
    rintro a b (⟨d, hd, rfl⟩ | ⟨G, l, hl, rfl⟩) (⟨d', hd', rfl⟩ | ⟨H, l', hl', rfl⟩)
    · exact Or.inl ⟨d, hd, pt_mul _ _⟩
    · exact Or.inl ⟨d, hd, pt_mul _ _⟩
    · exact Or.inl ⟨_, (idx_ev _ _ _).trans hd', mul_pt _ _⟩
    · refine Or.inr ⟨G, _, ?_, ev_append _ _ _ _⟩
      intro A hA
      rw [← List.cons_append, List.mem_append] at hA
      exact hA.elim (hl A) (hl' A)

theorem TN_le (n : ℕ) : TN n ≤ T := by
  rintro x (⟨d, _, rfl⟩ | ⟨G, l, _, rfl⟩)
  · exact pt_mem d
  · exact ev_mem G l

theorem TN_mono {m n : ℕ} (h : m ≤ n) : TN m ≤ TN n := by
  rintro x (⟨d, hd, rfl⟩ | ⟨G, l, hl, rfl⟩)
  · exact Or.inl ⟨d, hd.trans h, rfl⟩
  · exact Or.inr ⟨G, l, fun H hH => (hl H hH).trans h, rfl⟩

theorem exists_bound (l : List Gen) : ∃ n, ∀ H ∈ l, H.idx ≤ n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons A l ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max A.idx n, fun H hH => ?_⟩
    rcases List.mem_cons.1 hH with rfl | h
    · exact le_max_left _ _
    · exact (hn H h).trans (le_max_right _ _)

theorem mem_TN {x : Amb} (hx : x ∈ T) : ∃ n, x ∈ TN n := by
  rcases hx with ⟨d, rfl⟩ | ⟨G, l, rfl⟩
  · exact ⟨d.idx, Or.inl ⟨d, le_rfl, rfl⟩⟩
  · obtain ⟨n, hn⟩ := exists_bound (G :: l)
    exact ⟨n, Or.inr ⟨G, l, hn, rfl⟩⟩

/-- A product of generators equals one with at most as many factors as its content has types. -/
theorem short (n : ℕ) (G : Gen) (l : List Gen) (h : ∀ H ∈ G :: l, H.idx ≤ n) :
    ∃ G' l', (∀ H ∈ G' :: l', H.idx ≤ n) ∧ (G' :: l').length ≤ (ev G l).c.card ∧
      ev G l = ev G' l' := by
  induction l generalizing G with
  | nil => exact ⟨G, [], h, by simp [ev], rfl⟩
  | cons A l ih =>
    obtain ⟨G', l', h1, h2, h3⟩ := ih A fun H hH => h H (List.mem_cons_of_mem _ hH)
    by_cases hG : G.ty ∈ (ev A l).c
    · have : ev G (A :: l) = ev A l :=
        absorb (Pr.gn G) ⟨A, l, rfl⟩ (by simpa using hG)
      exact ⟨G', l', h1, by rw [this]; exact h2, by rw [this, h3]⟩
    · refine ⟨G, G' :: l', ?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_cons.1 hH with rfl | hH
        · exact h _ List.mem_cons_self
        · exact h1 H hH
      · have : (ev G (A :: l)).c = insert G.ty (ev A l).c := rfl
        rw [this, Finset.card_insert_of_notMem hG]
        simpa using h2
      · change gn G * ev A l = gn G * ev G' l'
        rw [h3]

theorem finite_gen (n : ℕ) : {G : Gen | G.idx ≤ n}.Finite := by
  apply (((Set.finite_Iic n).image Gen.F).union
    (Set.toFinite {Gen.P, Gen.W1, Gen.W2, Gen.C})).subset
  intro G hG
  cases G <;> simp_all [Gen.idx]

theorem finite_D (n : ℕ) : {d : D | d.idx ≤ n}.Finite := by
  apply ((((Set.finite_Iic n).image D.g).union ((Set.finite_Iic n).image D.h)).union
    (((Set.finite_Iic n).image D.q).union (Set.toFinite {D.e, D.z1, D.z2}))).subset
  intro d hd
  cases d <;> simp_all [D.idx]

theorem finite_lists {α : Type*} {s : Set α} (hs : s.Finite) (n : ℕ) :
    {l : List α | l.length ≤ n ∧ ∀ a ∈ l, a ∈ s}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List α)).subset
    rintro l ⟨h, _⟩
    simpa using h
  | succ n ih =>
    apply ((Set.finite_singleton ([] : List α)).union (hs.image2 List.cons ih)).subset
    rintro (_ | ⟨a, l⟩) ⟨h, h'⟩
    · simp
    · refine Or.inr ⟨a, h' a List.mem_cons_self, l, ⟨by simpa using h, fun b hb => ?_⟩, rfl⟩
      exact h' b (List.mem_cons_of_mem _ hb)

def evl : List Gen → Amb
  | [] => pt .e
  | G :: l => ev G l

theorem TN_finite (n : ℕ) : Finite (TN n) := by
  apply Set.Finite.to_subtype
  apply (((finite_D n).image pt).union ((finite_lists (finite_gen n) 5).image evl)).subset
  rintro x (⟨d, hd, rfl⟩ | ⟨G, l, hl, rfl⟩)
  · exact Or.inl ⟨d, hd, rfl⟩
  · obtain ⟨G', l', h1, h2, h3⟩ := short n G l hl
    exact Or.inr ⟨G' :: l', ⟨h2.trans (Finset.card_le_univ _), h1⟩, h3.symm⟩

theorem T_countable : Countable T := by
  have : (T : Set Amb) ⊆ ⋃ n, (TN n : Set Amb) := fun x hx => by
    obtain ⟨n, hn⟩ := mem_TN hx
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  apply Set.Countable.to_subtype
  refine (Set.countable_iUnion fun n => ?_).mono this
  have := TN_finite n
  exact (Set.toFinite (TN n : Set Amb)).countable

end BAND67
