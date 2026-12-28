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

/-- The union of a strictly increasing chain of subgroups is not finitely generated. -/
theorem not_fg_of_chain {G : Type*} [Group G] (M : ℕ → Subgroup G) (hm : Monotone M)
    (hs : ∀ n, ∃ x ∈ M (n + 1), x ∉ M n) : ¬ (⨆ n, M n).FG := by
  rintro ⟨S, hS⟩
  have h : ∀ x ∈ S, ∃ n, x ∈ M n := fun x hx =>
    (Subgroup.mem_iSup_of_directed hm.directed_le).1 (hS ▸ Subgroup.subset_closure hx)
  choose! f hf using h
  obtain ⟨x, hx, hx'⟩ := hs (S.sup f)
  apply hx'
  have hle : (⨆ n, M n) ≤ M (S.sup f) := by
    rw [← hS, Subgroup.closure_le]
    exact fun y hy => hm (Finset.le_sup hy) (hf y hy)
  exact hle (le_iSup M _ hx)

/-- A non-trivial subgroup with a positive cone lies in no finite set. -/
theorem infinite_of_cone {G : Type*} [Group G] {U : Subgroup G} {C : Set G} (h : IsCone U C)
    {a : G} (ha : a ∈ U) (h1 : a ≠ 1) {F : Set G} (hF : F.Finite) (hU : (U : Set G) ⊆ F) :
    False := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ C := by
    rcases h.tri a ha with h | h | h
    · exact ⟨_, h⟩
    · exact absurd h h1
    · exact ⟨_, h⟩
  have hp : ∀ k : ℕ, x ^ (k + 1) ∈ C := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ]; exact h.mul _ ih _ hx
  have hinj : Function.Injective fun k : ℕ => x ^ k := by
    have key : ∀ i j : ℕ, i < j → x ^ i ≠ x ^ j := by
      intro i j hij e
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
      rw [add_assoc, pow_add] at e
      exact h.one ((left_eq_mul.1 e) ▸ hp k)
    intro i j e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd e (key i j hij)
    · exact hij
    · exact absurd e.symm (key j i hij)
  exact Set.infinite_of_injective_forall_mem hinj
    (fun k => hU (U.pow_mem (h.sub hx) k)) hF

theorem parent_iter' (x : X d) (k j : ℕ) : Vertex.parent^[j] (vert x k) = vert x (k - j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.sub_sub]
    cases k - j <;> rfl

/-- An element that is trivial outside the subtree of a vertex `w` of level 1 fixes the subtree of
any other vertex of level 1. -/
theorem fixes_of_rist (hd : ∀ n, 2 ≤ d n) {g : A d} {w : Vertex d} (hw : w.level = 1)
    (hg : ∀ u, ¬ w.InSubtree u → (β hd g : Equiv.Perm (Vertex d)) u = u) {y : X d}
    (hy : vert y 1 ≠ w) : Fixes g 1 y := by
  intro x hx
  refine Pref.eq fun k => ?_
  have : ¬ w.InSubtree (vert x k) := by
    rintro ⟨j, hj⟩
    rw [parent_iter'] at hj
    have h1 : k - j = 1 := by rw [← hj] at hw; exact hw
    rw [h1] at hj
    exact hy ((vert_eq_iff.2 hx).trans hj)
  have h := hg _ this
  rw [β_vert] at h
  exact vert_eq_iff.1 h

theorem exists_other (hd : ∀ n, 2 ≤ d n) (w : Vertex d) : ∃ y : X d, vert y 1 ≠ w := by
  by_contra h
  push Not at h
  have h1 := vert_eq_iff.1 ((h fun i => ⟨0, by have := hd i; omega⟩).trans
    (h fun i => ⟨1, by have := hd i; omega⟩).symm) 0 one_pos
  simp at h1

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

theorem full_of_step : StepStatement → FullStatement := by
  intro step d hd
  let v : X d := fun i => ⟨0, lt_of_lt_of_le two_pos (hd i)⟩
  have nxt : ∀ n (s : St v n), ∃ t : St v (n + 1), s.U ≤ t.U ∧ (∀ u ∈ s.U, u ∈ t.C ↔ u ∈ s.C) ∧
      (∃ a ∈ t.U, a ≠ 1 ∧ Supp a n v ∧ a ∉ s.U) ∧
      (∀ g ∈ t.U, Fixes g (n + 1) v → Fixes g n v) ∧ ∃ p, IsRetr s.U t.U n v p := by
    intro n s
    obtain ⟨U', C', Q', h, h1, h2, h3⟩ := step d hd v n s.U s.C s.Q s.h
    exact ⟨⟨U', C', Q', h⟩, h1, h2, h3⟩
  choose f hU hC ha hdown p hp using nxt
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
  -- `T k` is the composed retraction of `U_{k+1}` onto `U_1`.
  let T : ℕ → A d → A d := fun k => Nat.rec (fun g => g) (fun k t g => t (p (k + 1) (s (k + 1)) g)) k
  have hT : ∀ k g, T (k + 1) g = T k (p (k + 1) (s (k + 1)) g) := fun _ _ => rfl
  have hR : ∀ k, IsRetr (s k).U (s (k + 1)).U k v (p k (s k)) := fun k => hp k (s k)
  have Tmul : ∀ k, ∀ g ∈ (s (k + 1)).U, ∀ h ∈ (s (k + 1)).U, T k (g * h) = T k g * T k h := by
    intro k
    induction k with
    | zero => intro g _ h _; rfl
    | succ k ih =>
      intro g hg h hh
      rw [hT, hT, hT, (hR (k + 1)).mul g hg h hh]
      exact ih _ ((hR (k + 1)).mem g hg) _ ((hR (k + 1)).mem h hh)
  have Tid : ∀ k, ∀ u ∈ (s 1).U, T k u = u := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      rw [hT, (hR (k + 1)).id u (monoU (Nat.le_add_left 1 k) hu)]
      exact ih u hu
  have Tcomp : ∀ k m, k ≤ m → ∀ g ∈ (s (k + 1)).U, T m g = T k g := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => intro g _; rfl
    | succ m hkm ih =>
      intro g hg
      rw [hT, (hR (m + 1)).id g (monoU (Nat.succ_le_succ hkm) hg)]
      exact ih g hg
  have Tfix : ∀ k, ∀ g ∈ (s (k + 1)).U, Fixes g (k + 1) v → T k g = 1 := by
    intro k
    induction k with
    | zero =>
      intro g hg h
      have h0 : Fixes g 0 v := hdown 0 (s 0) g hg h
      exact A.ext fun x => h0 x fun i hi => absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      intro g hg h
      rw [hT]
      exact ih _ ((hR (k + 1)).mem g hg) ((hR (k + 1)).fix g hg h)
  have memG1 : ∀ x : G', ∃ k, (x : A d) ∈ (s (k + 1)).U := fun x =>
    let ⟨n, hn⟩ := (memG x).1 x.2
    ⟨n, monoU n.le_succ hn⟩
  choose κ hκ using memG1
  have τeq : ∀ (x : G') k, (x : A d) ∈ (s (k + 1)).U → T (κ x) x = T k x := by
    intro x k hk
    rw [← Tcomp _ _ (le_max_left (κ x) k) _ (hκ x), Tcomp _ _ (le_max_right (κ x) k) _ hk]
  -- The retraction of `G` onto `U_1`.
  let τ : G' →* A d := MonoidHom.mk' (fun x => T (κ x) x) (by
    intro x y
    have hx := monoU (Nat.succ_le_succ (le_max_left (κ x) (κ y))) (hκ x)
    have hy := monoU (Nat.succ_le_succ (le_max_right (κ x) (κ y))) (hκ y)
    rw [τeq _ _ hx, τeq _ _ hy, τeq _ _ (Subgroup.mul_mem _ hx hy)]
    exact Tmul _ _ hx _ hy)
  have τfix : ∀ g : G', Fixes (g : A d) 1 v → τ g = 1 := fun g hg =>
    Tfix _ _ (hκ g) fun x hx => hg x (hx.mono (Nat.le_add_left 1 _))
  have τrist : ∀ (g : G') (y : X d), Fixes (g : A d) 1 y → τ g = 1 := by
    intro g y hg
    obtain ⟨h, hh, hy⟩ := (s 1).h.trans v y
    let h' : G' := ⟨h, leG 1 hh⟩
    have h1 : τ (h'⁻¹ * g * h') = 1 := by
      apply τfix
      intro x hx
      change h⁻¹ ((g : A d) (h x)) = x
      rw [hg (h x) (hy.trans ((app_pref h).2 hx)), inv_app_self]
    rw [map_mul, map_mul, map_inv] at h1
    have h2 := congrArg (fun z => τ h' * z * (τ h')⁻¹) h1
    simpa [mul_assoc] using h2
  let G : Subgroup (AutT d) := G'.map (β hd)
  let e : G' ≃* G := G'.equivMapOfInjective (β hd) (β_injective hd)
  let φ : G →* A d := τ.comp e.symm.toMonoidHom
  have hφ : ∀ w : Vertex d, w.level = 1 → rist G w ≤ φ.ker.map G.subtype := by
    intro w hw x hx
    obtain ⟨g, hg, rfl⟩ := hx.1
    refine ⟨e ⟨g, hg⟩, ?_, rfl⟩
    obtain ⟨y, hy⟩ := exists_other hd w
    change τ (e.symm (e ⟨g, hg⟩)) = 1
    rw [MulEquiv.symm_apply_apply]
    exact τrist _ y (fixes_of_rist hd hw hx.2 hy)
  have notBranch : ¬ Branch G := by
    intro hB
    have h1 := hB.2 1
    have hle : (ristLevel G 1).subgroupOf G ≤ φ.ker := by
      intro x hx
      have h2 : ristLevel G 1 ≤ φ.ker.map G.subtype := iSup_le fun w => hφ w.1 w.2
      obtain ⟨y, hy, hxy⟩ := h2 (Subgroup.mem_subgroupOf.1 hx)
      rwa [← Subtype.ext hxy]
    have h3 : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
    have h4 : Finite (G ⧸ φ.ker) := inferInstance
    have h5 : Finite φ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).toEquiv
    obtain ⟨a, haU, ha1, -⟩ := ha 0 (s 0)
    refine infinite_of_cone (s 1).h.cone haU ha1 (Set.toFinite (φ.range : Set (A d))) ?_
    intro u hu
    refine ⟨e ⟨u, leG 1 hu⟩, ?_⟩
    change τ (e.symm (e ⟨u, leG 1 hu⟩)) = u
    rw [MulEquiv.symm_apply_apply]
    exact Tid _ u hu
  have notFG : ¬ G.FG := by
    have h1 : G = ⨆ n, (s n).U.map (β hd) := Subgroup.map_iSup _ _
    rw [h1]
    refine not_fg_of_chain _ (fun i j hij => Subgroup.map_mono (monoU hij)) fun n => ?_
    obtain ⟨a, haU, -, -, hn⟩ := ha n (s n)
    refine ⟨β hd a, Subgroup.mem_map_of_mem _ haU, ?_⟩
    rintro ⟨b, hb, hab⟩
    exact hn (β_injective hd hab ▸ hb)
  refine ⟨G, ?_, ?_, ⟨?_, ?_⟩, notFG, notBranch⟩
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
    obtain ⟨a, haU, ha1, hsupp, -⟩ := ha n (s n)
    have h1 : β hd a ∈ rist (G'.map (β hd)) (vert v n) :=
      ⟨Subgroup.mem_map_of_mem _ (leG (n + 1) haU), β_supp hd hsupp⟩
    have h2 : β hd a ∈ ristLevel (G'.map (β hd)) n :=
      le_iSup (fun w : {w : Vertex d // w.level = n} => rist (G'.map (β hd)) w.1)
        ⟨vert v n, rfl⟩ h1
    rw [hbot, Subgroup.mem_bot] at h2
    exact ha1 (β_injective hd (h2.trans (map_one _).symm))

end BIWB7

#print axioms BIWB7.full_of_step
