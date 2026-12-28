import MSM.Fl

/-! Inversion of `FlSum` on short sums, and `IsSolve` written out for `3 × 3`. -/

namespace MSM

open Matrix

variable {p : ℕ} {s t : Multiset ℝ} {a b c r : ℝ}

theorem FlSum.card_pos (h : FlSum p s r) : 1 ≤ Multiset.card s := by
  induction h with
  | single a => simp
  | add _ _ h1 h2 => rw [Multiset.card_add]; omega

theorem FlSum.one (h : FlSum p s r) (hs : s = {a}) : r = a := by
  cases h with
  | single b => simpa using hs
  | add h1 h2 =>
    have := congrArg Multiset.card hs
    have := h1.card_pos; have := h2.card_pos
    simp at *; omega

theorem cons_split {x : ℝ} (h : x ::ₘ t = a ::ₘ s) :
    (x = a ∧ t = s) ∨ ∃ u, s = x ::ₘ u ∧ t = a ::ₘ u := by
  rcases Multiset.cons_eq_cons.1 h with h | ⟨_, u, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨u, h2, h1⟩

theorem FlSum.two (h : FlSum p s r) (hs : s = {a, b}) : r = fl p (a + b) := by
  cases h with
  | single c => have := congrArg Multiset.card hs; simp at this
  | @add s1 t1 a1 b1 h1 h2 =>
    have hc := congrArg Multiset.card hs
    have c1 := h1.card_pos
    have c2 := h2.card_pos
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at hc
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 (show Multiset.card s1 = 1 by omega)
    obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 (show Multiset.card t1 = 1 by omega)
    rw [h1.one rfl, h2.one rfl]
    rw [Multiset.singleton_add, Multiset.insert_eq_cons] at hs
    rcases cons_split hs with ⟨rfl, h⟩ | ⟨u, h, h'⟩
    · rw [Multiset.singleton_inj.1 h]
    · have hu : u = 0 := by have := congrArg Multiset.card h; simpa using this.symm
      subst hu
      rw [Multiset.singleton_inj.1 (show ({b} : Multiset ℝ) = {x} from h),
        Multiset.singleton_inj.1 (show ({y} : Multiset ℝ) = {a} from h'), add_comm]

theorem flSum_aux {x : ℝ} {t1 : Multiset ℝ} {b1 : ℝ} (h2 : FlSum p t1 b1) (hs : x ::ₘ t1 = {a, b, c}) :
    fl p (x + b1) = fl p (fl p (b + c) + a) ∨ fl p (x + b1) = fl p (fl p (a + c) + b) ∨
      fl p (x + b1) = fl p (fl p (a + b) + c) := by
  rcases cons_split (hs : x ::ₘ t1 = a ::ₘ {b, c}) with ⟨rfl, h⟩ | ⟨u, h, h'⟩
  · left; rw [h2.two h, add_comm]
  rcases cons_split (h.symm : x ::ₘ u = b ::ₘ {c}) with ⟨rfl, h3⟩ | ⟨w, h, h''⟩
  · right; left; rw [h2.two (h'.trans (by rw [h3]; rfl) : t1 = {a, c}), add_comm]
  · right; right
    have hw : w = 0 := by have := congrArg Multiset.card h; simpa using this.symm
    subst hw
    rw [Multiset.singleton_inj.1 (show ({c} : Multiset ℝ) = {x} from h),
      h2.two (h'.trans (by rw [h'']; rfl)), add_comm]

theorem FlSum.three (h : FlSum p s r) (hs : s = {a, b, c}) :
    r = fl p (fl p (b + c) + a) ∨ r = fl p (fl p (a + c) + b) ∨ r = fl p (fl p (a + b) + c) := by
  cases h with
  | single c => have := congrArg Multiset.card hs; simp at this
  | @add s1 t1 a1 b1 h1 h2 =>
    have hc := congrArg Multiset.card hs
    have c1 := h1.card_pos
    have c2 := h2.card_pos
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at hc
    rcases (show Multiset.card s1 = 1 ∨ Multiset.card t1 = 1 by omega) with h | h
    · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 h
      rw [h1.one rfl]; rw [Multiset.singleton_add] at hs
      exact flSum_aux h2 hs
    · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 h
      rw [h2.one rfl]; rw [add_comm, Multiset.singleton_add] at hs
      rw [add_comm a1]
      exact flSum_aux h1 hs

/-- If every partial sum is a float, the computed sum is exact, in every order. -/
theorem FlSum.three_exact (h : FlSum p {a, b, c} r) (h1 : IsFloat p (b + c)) (h2 : IsFloat p (a + c))
    (h3 : IsFloat p (a + b)) (h4 : IsFloat p (a + b + c)) : r = a + b + c := by
  rcases h.three rfl with h | h | h
  · rw [h, fl_float h1, show b + c + a = a + b + c by ring, fl_float h4]
  · rw [h, fl_float h2, show a + c + b = a + b + c by ring, fl_float h4]
  · rw [h, fl_float h3, fl_float h4]

theorem FlSum.isFloat (hp : 1 ≤ p) (h : FlSum p s r) (hs : ∀ a ∈ s, IsFloat p a) : IsFloat p r := by
  cases h with
  | single a => exact hs _ (by simp)
  | add _ _ => exact isFloat_fl hp _

/-- A zero term can be dropped, wherever it sits in the bracketing. -/
theorem FlSum.drop (hp : 1 ≤ p) (h : FlSum p s r) : ∀ s', s = 0 ::ₘ s' → s' ≠ 0 → (∀ a ∈ s', IsFloat p a) →
    FlSum p s' r := by
  induction h with
  | single a =>
    intro s' e h0
    have := congrArg Multiset.card e
    simp at this; exact absurd this h0
  | @add s1 t1 a1 b1 h1 h2 ih1 ih2 =>
    intro s' e h0 hf
    have hm : (0 : ℝ) ∈ s1 + t1 := by rw [e]; simp
    rcases Multiset.mem_add.1 hm with hm | hm
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hm
      rw [Multiset.cons_add, Multiset.cons_inj_right] at e
      subst e
      by_cases hu : u = 0
      · subst hu
        rw [h1.one rfl, zero_add, zero_add, fl_float (h2.isFloat hp fun a ha => hf a (by simp [ha]))]
        exact h2
      · exact .add (ih1 u rfl hu fun a ha => hf a (by simp [ha])) h2
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hm
      rw [Multiset.add_cons, Multiset.cons_inj_right] at e
      subst e
      by_cases hu : u = 0
      · subst hu
        rw [h2.one rfl, add_zero, add_zero, fl_float (h1.isFloat hp fun a ha => hf a (by simp [ha]))]
        exact h1
      · exact .add h1 (ih2 u rfl hu fun a ha => hf a (by simp [ha]))

theorem FlSum.exists (p : ℕ) (s : Multiset ℝ) : s ≠ 0 → ∃ r, FlSum p s r := by
  induction s using Multiset.induction_on with
  | empty => intro h; exact absurd rfl h
  | cons a s ih =>
    intro _
    by_cases hs : s = 0
    · subst hs; exact ⟨a, .single a⟩
    · obtain ⟨r, hr⟩ := ih hs
      exact ⟨_, by rw [← Multiset.singleton_add]; exact .add (.single a) hr⟩

/-- Sums `{a, 0}`, `{a, 0, 0}`, `{a, b, 0}`, `{a, b, 0, 0}`. -/
theorem FlSum.z1 (hp : 1 ≤ p) (h : FlSum p {a, 0} r) (ha : IsFloat p a) : r = a :=
  (h.drop hp {a} (Multiset.cons_swap a 0 0) (by simp) (by simpa using ha)).one rfl
theorem FlSum.z2 (hp : 1 ≤ p) (h : FlSum p {a, 0, 0} r) (ha : IsFloat p a) : r = a :=
  (h.drop hp {a, 0} (Multiset.cons_swap a 0 {0}) (by simp) (by simpa using ⟨ha, isFloat_zero⟩)).z1 hp ha
theorem FlSum.z3 (hp : 1 ≤ p) (h : FlSum p {a, b, 0, 0} r) (ha : IsFloat p a) (hb : IsFloat p b) :
    r = fl p (a + b) := by
  have h1 := h.drop hp {a, b, 0} (by
    simp only [Multiset.insert_eq_cons]
    rw [Multiset.cons_swap b 0, Multiset.cons_swap a 0]) (by simp)
    (by simpa using ⟨ha, hb, isFloat_zero⟩)
  exact (h1.drop hp {a, b} (by
    simp only [Multiset.insert_eq_cons]
    rw [show b ::ₘ ({0} : Multiset ℝ) = 0 ::ₘ {b} from Multiset.cons_swap b 0 0, Multiset.cons_swap a 0]) (by simp)
    (by simpa using ⟨ha, hb⟩)).two rfl

theorem prods3 (v y : Fin 3 → ℝ) : prods p v y = {fl p (v 0 * y 0), fl p (v 1 * y 1), fl p (v 2 * y 2)} := by
  simp [prods, show (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} from rfl]

/-- `IsSolve` for `3 × 3`, written out. -/
theorem isSolve3 (σ : Equiv.Perm (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℝ) (c x : Fin 3 → ℝ) :
    IsSolve p σ M c x ↔ ∃ t0 t1 t2 s0 s1 s2 : ℝ,
      FlSum p {c (σ 0)} t0 ∧ FlSum p {c (σ 1), -fl p (M 1 0 * t0)} t1 ∧
      FlSum p {c (σ 2), -fl p (M 2 0 * t0), -fl p (M 2 1 * t1)} t2 ∧
      FlSum p {t2} s2 ∧ x 2 = fl p (s2 / M 2 2) ∧
      FlSum p {t1, -fl p (M 1 2 * x 2)} s1 ∧ x 1 = fl p (s1 / M 1 1) ∧
      FlSum p {t0, -fl p (M 0 1 * x 1), -fl p (M 0 2 * x 2)} s0 ∧ x 0 = fl p (s0 / M 0 0) := by
  have f0 : (Finset.univ.filter (· < (0 : Fin 3))).val = 0 := by decide
  have f1 : (Finset.univ.filter (· < (1 : Fin 3))).val = {0} := by decide
  have f2 : (Finset.univ.filter (· < (2 : Fin 3))).val = {0, 1} := by decide
  have g0 : (Finset.univ.filter ((0 : Fin 3) < ·)).val = {1, 2} := by decide
  have g1 : (Finset.univ.filter ((1 : Fin 3) < ·)).val = {2} := by decide
  have g2 : (Finset.univ.filter ((2 : Fin 3) < ·)).val = 0 := by decide
  constructor
  · rintro ⟨t, h1, h2⟩
    have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
    obtain ⟨s0, b0, e0⟩ := h2 0
    obtain ⟨s1, b1, e1⟩ := h2 1
    obtain ⟨s2, b2, e2⟩ := h2 2
    rw [f0] at a0; rw [f1] at a1; rw [f2] at a2; rw [g0] at b0; rw [g1] at b1; rw [g2] at b2
    exact ⟨t 0, t 1, t 2, s0, s1, s2, a0, a1, a2, b2, e2, b1, e1, b0, e0⟩
  · rintro ⟨t0, t1, t2, s0, s1, s2, a0, a1, a2, b2, e2, b1, e1, b0, e0⟩
    refine ⟨![t0, t1, t2], ?_, ?_⟩
    · intro i; fin_cases i
      · show FlSum p (c (σ 0) ::ₘ (Finset.univ.filter (· < (0 : Fin 3))).val.map _) t0
        rw [f0]; exact a0
      · show FlSum p (c (σ 1) ::ₘ (Finset.univ.filter (· < (1 : Fin 3))).val.map _) t1
        rw [f1]; exact a1
      · show FlSum p (c (σ 2) ::ₘ (Finset.univ.filter (· < (2 : Fin 3))).val.map _) t2
        rw [f2]; exact a2
    · intro i; fin_cases i
      · refine ⟨s0, ?_, e0⟩
        show FlSum p (t0 ::ₘ (Finset.univ.filter ((0 : Fin 3) < ·)).val.map _) s0
        rw [g0]; exact b0
      · refine ⟨s1, ?_, e1⟩
        show FlSum p (t1 ::ₘ (Finset.univ.filter ((1 : Fin 3) < ·)).val.map _) s1
        rw [g1]; exact b1
      · refine ⟨s2, ?_, e2⟩
        show FlSum p (t2 ::ₘ (Finset.univ.filter ((2 : Fin 3) < ·)).val.map _) s2
        rw [g2]; exact b2

/-- Substitution always has a result. -/
theorem isSolve_exists (σ : Equiv.Perm (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) :
    ∃ x, IsSolve p σ M c x := by
  obtain ⟨t0, a0⟩ := FlSum.exists p {c (σ 0)} (by simp)
  obtain ⟨t1, a1⟩ := FlSum.exists p {c (σ 1), -fl p (M 1 0 * t0)} (by simp)
  obtain ⟨t2, a2⟩ := FlSum.exists p {c (σ 2), -fl p (M 2 0 * t0), -fl p (M 2 1 * t1)} (by simp)
  obtain ⟨s2, b2⟩ := FlSum.exists p {t2} (by simp)
  obtain ⟨s1, b1⟩ := FlSum.exists p {t1, -fl p (M 1 2 * fl p (s2 / M 2 2))} (by simp)
  obtain ⟨s0, b0⟩ := FlSum.exists p {t0, -fl p (M 0 1 * fl p (s1 / M 1 1)), -fl p (M 0 2 * fl p (s2 / M 2 2))} (by simp)
  exact ⟨![fl p (s0 / M 0 0), fl p (s1 / M 1 1), fl p (s2 / M 2 2)],
    (isSolve3 σ M c _).2 ⟨t0, t1, t2, s0, s1, s2, a0, a1, a2, b2, rfl, b1, rfl, b0, rfl⟩⟩

/-- On a nonsingular upper triangular matrix of floats, GEPP does nothing, and it has no choice. -/
theorem gepp_upper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hU : ∀ i j, j < i → A i j = 0)
    (hF : ∀ i j, IsFloat p (A i j)) {m : ℕ} {σ : Equiv.Perm (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ}
    (H : GEPPUpTo p A m σ M) : σ = 1 ∧ M = A := by
  induction H with
  | zero => exact ⟨rfl, rfl⟩
  | @succ k σ σ' M M' _ hs ih =>
    obtain ⟨rfl, rfl⟩ := ih
    obtain ⟨r, hr, -, h0, rfl, hM⟩ := hs
    have : r = k := by
      by_contra hne; exact h0 (hU r k (lt_of_le_of_ne hr (Ne.symm hne)))
    subst this
    refine ⟨by ext; simp, ?_⟩
    ext i j
    rw [hM]
    simp only [Equiv.swap_self, Equiv.refl_apply]
    split_ifs with h1 h2
    · rfl
    · push Not at h1; subst h2; rw [hU i j h1.1]; simp [fl_zero]
    · push Not at h1; rw [hU i r h1.1]; simp [fl_zero, fl_float (hF i j)]

theorem gepp_upper_exists {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hU : ∀ i j, j < i → A i j = 0)
    (hD : ∀ i, A i i ≠ 0) (hF : ∀ i j, IsFloat p (A i j)) : ∀ m ≤ n, GEPPUpTo p A m 1 A := by
  intro m
  induction m with
  | zero => intro _; exact .zero
  | succ m ih =>
    intro hm
    refine .succ (k := ⟨m, hm⟩) (ih (by omega)) ⟨⟨m, hm⟩, le_rfl, ?_, hD _, by ext; simp, ?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · exact le_rfl
      · rw [hU _ _ hi, abs_zero]; exact abs_nonneg _
    · intro i j
      simp only [Equiv.swap_self, Equiv.refl_apply]
      split_ifs with h1 h2
      · rfl
      · push Not at h1; subst h2; rw [hU _ _ h1.1]; simp [fl_zero]
      · push Not at h1; rw [hU i _ h1.1]; simp [fl_zero, fl_float (hF i j)]

end MSM
