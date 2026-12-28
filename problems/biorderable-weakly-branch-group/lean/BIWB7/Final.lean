import BIWB7.Bridge
import BIWB7.Interfaces

namespace BIWB7

variable {d : ℕ → ℕ}

theorem parent_iter (x : X d) (m j : ℕ) : Vertex.parent^[j] (vert x (m + j)) = vert x m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ← Nat.add_assoc, parent_vert, ih]

/-- An automorphism supported below (`v`, `n`) fixes every vertex outside that subtree. -/
theorem β_supp (hd : ∀ n, 2 ≤ d n) {a : A d} {n : ℕ} {v : X d} (ha : Supp a n v)
    (w : Vertex d) (hw : ¬ (vert v n).InSubtree w) : (β hd a : Equiv.Perm (Vertex d)) w = w := by
  rw [← vert_ext0 hd w] at hw ⊢
  generalize ext0 hd w.2 = x at hw ⊢
  generalize w.1 = k at hw ⊢
  rw [β_vert, vert_eq_iff]
  by_cases hx : Pref n v x
  swap
  · rw [ha x hx]; exact Pref.refl _ _
  by_cases hk : n ≤ k
  · refine absurd ?_ hw
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨j, ?_⟩
    rw [parent_iter]
    exact vert_eq_iff.2 hx.symm
  have hkn : k ≤ n := by omega
  have hav : Pref n v (a v) := by
    by_contra h
    have h1 : a (a v) = a v := ha _ h
    rw [app_inj] at h1
    exact h (by rw [h1]; exact Pref.refl _ _)
  have h1 : Pref k (a x) (a v) := (app_pref a).2 (hx.symm.mono hkn)
  exact h1.trans ((hav.symm.mono hkn).trans (hx.mono hkn))

/-- The order of a positive cone. -/
theorem biorderable_of_cone {G : Type*} [Group G] (U : Subgroup G) (C : Set G) (h : IsCone U C) :
    Biorderable U := by
  classical
  let P : U → Prop := fun a => (a : G) ∈ C
  have mul : ∀ a b : U, P a → P b → P (a * b) := fun a b ha hb => h.mul _ ha _ hb
  have one : ¬ P 1 := h.one
  have tri : ∀ a : U, P a ∨ a = 1 ∨ P a⁻¹ := fun a => by
    rcases h.tri a a.2 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Subtype.ext h1))
    · exact Or.inr (Or.inr h1)
  have conj : ∀ c a : U, P a → P (c * a * c⁻¹) := fun c a ha => h.conj _ c.2 _ ha
  have asymm : ∀ a b : U, P (a⁻¹ * b) → P (b⁻¹ * a) → False := fun a b h1 h2 => by
    have := mul _ _ h1 h2
    rw [show a⁻¹ * b * (b⁻¹ * a) = 1 by group] at this
    exact one this
  have irr : ∀ a : U, ¬ P (a⁻¹ * a) := fun a => by rw [inv_mul_cancel]; exact one
  have tr : ∀ a b c : U, P (a⁻¹ * b) → P (b⁻¹ * c) → P (a⁻¹ * c) := fun a b c h1 h2 => by
    have := mul _ _ h1 h2
    rwa [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at this
  let L : LinearOrder U :=
    { le := fun a b => a = b ∨ P (a⁻¹ * b)
      lt := fun a b => P (a⁻¹ * b)
      le_refl := fun a => Or.inl rfl
      le_trans := by
        rintro a b c (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (tr _ _ _ h1 h2)
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h1
          refine ⟨Or.inr h1, ?_⟩
          rintro (rfl | h2)
          · exact irr _ h1
          · exact asymm _ _ h1 h2
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd (Or.inl rfl) h2
          · exact h1
      le_antisymm := by
        rintro a b (rfl | h1) h2
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · exact (asymm _ _ h1 h2).elim
      le_total := fun a b => by
        rcases tri (a⁻¹ * b) with h1 | h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl (inv_mul_eq_one.1 h1))
        · rw [mul_inv_rev, inv_inv] at h1
          exact Or.inr (Or.inr h1)
      toDecidableLE := Classical.decRel _ }
  refine ⟨L, fun a b c hab => ?_⟩
  change P (a⁻¹ * b) at hab
  change P ((c * a)⁻¹ * (c * b)) ∧ P ((a * c)⁻¹ * (b * c))
  constructor
  · rwa [show (c * a)⁻¹ * (c * b) = a⁻¹ * b by group]
  · have := conj c⁻¹ _ hab
    rwa [show c⁻¹ * (a⁻¹ * b) * c⁻¹⁻¹ = (a * c)⁻¹ * (b * c) by group] at this

theorem biorderable_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : Biorderable G) :
    Biorderable H := by
  obtain ⟨L, hL⟩ := h
  let L' : LinearOrder H := LinearOrder.lift' e.symm e.symm.injective
  refine ⟨L', fun a b c hab => ?_⟩
  have := hL (e.symm a) (e.symm b) (e.symm c) hab
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
  exact this

/-- A stage of the induction, bundled. -/
structure St (v : X d) (n : ℕ) where
  U : Subgroup (A d)
  C : Set (A d)
  Q : Set (A d)
  h : Stage v n U C Q

theorem stage_zero (v : X d) : Stage v 0 ⊥ ∅ ∅ := by
  have hb : ∀ u ∈ (⊥ : Subgroup (A d)), u = 1 := fun u hu => Subgroup.mem_bot.1 hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · exact fun x y => ⟨1, Subgroup.one_mem _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · intro u hu _ _ _ _ _ _ x _
    rw [hb u hu]; rfl
  · exact ⟨Set.empty_subset _, fun _ h => h.elim, fun _ _ _ h => h.elim, id,
      fun u hu => Or.inr (Or.inl (hb u hu))⟩
  · refine ⟨Set.empty_subset _, fun _ h => h.elim, fun _ _ _ h => h.elim,
      fun _ _ _ h => h.elim, fun _ h => h.elim, fun u hu => Or.inr (Or.inl ?_)⟩
    rw [hb u hu]; exact Subgroup.one_mem _

theorem main_of_step : StepStatement → MainStatement := by
  intro step d hd
  let v : X d := fun i => ⟨0, lt_of_lt_of_le two_pos (hd i)⟩
  have nxt : ∀ n (s : St v n), ∃ t : St v (n + 1), s.U ≤ t.U ∧ (∀ u ∈ s.U, u ∈ t.C ↔ u ∈ s.C) ∧
      ∃ a ∈ t.U, a ≠ 1 ∧ Supp a n v := by
    intro n s
    obtain ⟨U', C', Q', h, h1, h2, h3⟩ := step d hd v n s.U s.C s.Q s.h
    exact ⟨⟨U', C', Q', h⟩, h1, h2, h3⟩
  choose f hU hC ha using nxt
  let s : ∀ n, St v n := fun n => Nat.rec ⟨⊥, ∅, ∅, stage_zero v⟩ f n
  have hs : ∀ n, s (n + 1) = f n (s n) := fun _ => rfl
  have monoU : Monotone fun n => (s n).U :=
    monotone_nat_of_le_succ fun n => by simp only [hs]; exact hU n (s n)
  have monoC : Monotone fun n => (s n).C :=
    monotone_nat_of_le_succ fun n x hx => by
      rw [hs]; exact (hC n (s n) x ((s n).h.cone.sub hx)).2 hx
  let G' : Subgroup (A d) := ⨆ n, (s n).U
  let C : Set (A d) := ⋃ n, (s n).C
  have memG : ∀ x, x ∈ G' ↔ ∃ n, x ∈ (s n).U := fun x =>
    Subgroup.mem_iSup_of_directed monoU.directed_le
  have leG : ∀ n, (s n).U ≤ G' := fun n => le_iSup (fun n => (s n).U) n
  have cone : IsCone G' C := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      exact leG n ((s n).h.cone.sub hn)
    · intro x hx y hy
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨max m n, (s _).h.cone.mul _ (monoC (le_max_left m n) hm) _
        (monoC (le_max_right m n) hn)⟩
    · intro u hu x hx
      obtain ⟨m, hm⟩ := (memG u).1 hu
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨max m n, (s _).h.cone.conj _ (monoU (le_max_left m n) hm) _
        (monoC (le_max_right m n) hn)⟩
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      exact (s n).h.cone.one hn
    · intro u hu
      obtain ⟨n, hn⟩ := (memG u).1 hu
      rcases (s n).h.cone.tri u hn with h | h | h
      · exact Or.inl (Set.mem_iUnion.2 ⟨n, h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨n, h⟩))
  have cnt : (G' : Set (A d)).Countable := by
    have : (G' : Set (A d)) = ⋃ n, ((s n).U : Set (A d)) := by
      ext x; simp [memG]
    rw [this]
    exact Set.countable_iUnion fun n => Set.countable_coe_iff.1 (s n).h.countable
  refine ⟨G'.map (β hd), ?_, ?_, ?_, ?_⟩
  · have : ((G'.map (β hd) : Subgroup (AutT d)) : Set (AutT d)).Countable := by
      rw [Subgroup.coe_map]; exact cnt.image _
    exact this.to_subtype
  · exact biorderable_of_equiv (G'.equivMapOfInjective (β hd) (β_injective hd))
      (biorderable_of_cone G' C cone)
  · intro p q hpq
    obtain ⟨n, u⟩ := p
    obtain ⟨m, u'⟩ := q
    change n = m at hpq
    subst hpq
    obtain ⟨g, hg, h⟩ := (s n).h.trans (ext0 hd u) (ext0 hd u')
    refine ⟨β hd g, Subgroup.mem_map_of_mem _ (leG n hg), ?_⟩
    rw [← vert_ext0 hd ⟨n, u⟩, ← vert_ext0 hd ⟨n, u'⟩, β_vert]
    exact vert_eq_iff.2 h.symm
  · intro n hbot
    obtain ⟨a, haU, ha1, hsupp⟩ := ha n (s n)
    have h1 : β hd a ∈ rist (G'.map (β hd)) (vert v n) :=
      ⟨Subgroup.mem_map_of_mem _ (leG (n + 1) haU), β_supp hd hsupp⟩
    have h2 : β hd a ∈ ristLevel (G'.map (β hd)) n :=
      le_iSup (fun w : {w : Vertex d // w.level = n} => rist (G'.map (β hd)) w.1)
        ⟨vert v n, rfl⟩ h1
    rw [hbot, Subgroup.mem_bot] at h2
    exact ha1 (β_injective hd (h2.trans (map_one _).symm))

end BIWB7

#print axioms BIWB7.main_of_step
