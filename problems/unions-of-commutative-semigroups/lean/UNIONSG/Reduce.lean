import UNIONSG.Dickson

/-! # Step 2: reduction to a subdirectly irreducible quotient -/

namespace UNIONSG
universe u

theorem Covered.quot {W : Type u} [Monoid W] (h : Covered W) (c : Con W) : Covered c.Quotient := by
  obtain ⟨n, A, hfg, hcomm, hcov⟩ := h
  refine ⟨n, fun i => (A i).map c.mk', fun i => (hfg i).map _, ?_, ?_⟩
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hcomm i x hx y hy]
  · intro x
    obtain ⟨x, rfl⟩ := Con.mk'_surjective x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, x, hi, rfl⟩

theorem Covered.fg {W : Type u} [Monoid W] (h : Covered W) :
    ∃ X : Finset W, Submonoid.closure (X : Set W) = ⊤ := by
  classical
  obtain ⟨n, A, hfg, -, hcov⟩ := h
  choose F hF using hfg
  refine ⟨Finset.univ.biUnion F, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, hi⟩ := hcov x
  rw [← hF i] at hi
  exact Submonoid.closure_mono (fun y hy => Finset.mem_coe.2
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩)) hi

/-- A congruence maximal among those not relating `x` and `y`. -/
theorem exists_max_con {W : Type u} [Monoid W] {x y : W} (hxy : x ≠ y) :
    ∃ c : Con W, ¬ c x y ∧ ∀ d : Con W, c ≤ d → ¬ d ≤ c → d x y := by
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ {c : Con W | ¬ c x y} (by
    intro C hC hchain c0 hc0
    have two : ∀ c ∈ C, ∀ d ∈ C, ∃ e ∈ C, c ≤ e ∧ d ≤ e := by
      intro c hc d hd
      rcases hchain.total hc hd with h | h
      · exact ⟨d, hd, h, le_rfl⟩
      · exact ⟨c, hc, le_rfl, h⟩
    refine ⟨{ r := fun a b => ∃ c ∈ C, c a b
              iseqv := ⟨fun a => ⟨c0, hc0, c0.refl a⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, c.symm h⟩, ?_⟩
              mul' := ?_ }, ?_, ?_⟩
    · rintro a b d ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      obtain ⟨e, he, h1, h2⟩ := two c hc c' hc'
      exact ⟨e, he, e.trans (h1 h) (h2 h')⟩
    · rintro a b a' b' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
      obtain ⟨e, he, h1, h2⟩ := two c hc c' hc'
      exact ⟨e, he, e.mul (h1 h) (h2 h')⟩
    · rintro ⟨c, hc, h⟩
      exact hC hc h
    · intro c hc a b h
      exact ⟨c, hc, h⟩) ⊥ (show ¬ (⊥ : Con W) x y from fun h => hxy h)
  refine ⟨m, hm.prop, fun d hd hnd => ?_⟩
  by_contra h
  exact hnd (hm.le_of_ge h hd)

/-- It is enough to separate `x`, `y` when every nontrivial congruence relates them. -/
theorem reduce {P : ∀ (W : Type u) [Monoid W], W → W → Prop}
    (hP : ∀ (W : Type u) [Monoid W] (c : Con W) (x y : W), P c.Quotient (c.mk' x) (c.mk' y) → P W x y)
    (h : ∀ (W : Type u) [Monoid W], Covered W → ∀ x y : W, x ≠ y →
      (∀ c : Con W, (∃ a b, a ≠ b ∧ c a b) → c x y) → P W x y)
    (W : Type u) [Monoid W] (hW : Covered W) (x y : W) (hxy : x ≠ y) : P W x y := by
  obtain ⟨c, hc, hmax⟩ := exists_max_con hxy
  refine hP W c x y (h _ (hW.quot c) _ _ (fun he => hc ((Con.eq c).1 he)) ?_)
  rintro d ⟨a, b, hab, hd⟩
  obtain ⟨a, rfl⟩ := Con.mk'_surjective a
  obtain ⟨b, rfl⟩ := Con.mk'_surjective b
  let e : Con W := Con.comap c.mk' (map_mul _) d
  have he : ∀ u v, e u v ↔ d (c.mk' u) (c.mk' v) := fun u v => Iff.rfl
  refine (he x y).1 (hmax e ?_ ?_)
  · intro u v huv
    rw [he, show c.mk' u = c.mk' v from (Con.eq c).2 huv]
    exact d.refl _
  · intro hle
    exact hab ((Con.eq c).2 (hle ((he a b).2 hd)))

end UNIONSG
