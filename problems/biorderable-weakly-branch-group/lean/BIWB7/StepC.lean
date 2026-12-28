import BIWB7.StepB

/-! # Induction step, part C: the new group, its cone and its relative cone -/
namespace BIWB7
open Classical

variable {d : ℕ → ℕ} {U : Subgroup (A d)} {n : ℕ} {v : X d}

/-- Families of words, the `w`-component using only letters of colour `w`. -/
abbrev CC (U : Subgroup (A d)) (n : ℕ) (v : X d) : Subgroup (Lv d n → FreeGroup (Om U n v)) :=
  Col (col (U := U) (n := n) (v := v))

theorem ev_inv_conj (a : A d) (ha : a ∈ H n v) (u : U) (f : Lv d n → FreeGroup (Om U n v)) :
    (u : A d) * EE a ha f = EE a ha (tw u f) * u := by rw [EE_tw]; group

theorem EE_mul_mul (a : A d) (ha : a ∈ H n v) (f g : Lv d n → FreeGroup (Om U n v)) (u k : U) :
    (EE a ha f * (u : A d)) * (EE a ha g * (k : A d)) = EE a ha (f * tw u g) * ((u * k : U) : A d) := by
  calc _ = EE a ha f * ((u : A d) * EE a ha g) * k := by group
    _ = _ := by rw [ev_inv_conj, map_mul]; push_cast; group

theorem EE_inv (a : A d) (ha : a ∈ H n v) (f : Lv d n → FreeGroup (Om U n v)) (u : U) :
    (EE a ha f * (u : A d))⁻¹ = EE a ha (tw u⁻¹ f⁻¹) * ((u⁻¹ : U) : A d) := by
  rw [EE_tw, map_inv]; push_cast; group

/-- `U_n = N_n U_{n-1}`. -/
def UU (U : Subgroup (A d)) (n : ℕ) (v : X d) (a : A d) (ha : a ∈ H n v) : Subgroup (A d) where
  carrier := {g | ∃ f ∈ CC U n v, ∃ u : U, g = EE a ha f * (u : A d)}
  one_mem' := ⟨1, Subgroup.one_mem _, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, u, rfl⟩ ⟨g, hg, k, rfl⟩
    exact ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k⟩
  inv_mem' := by
    rintro _ ⟨f, hf, u, rfl⟩
    exact ⟨_, tw_mem _ (Subgroup.inv_mem _ hf), _, EE_inv a ha f u⟩

theorem mem_UU {a : A d} {ha : a ∈ H n v} {g : A d} :
    g ∈ UU U n v a ha ↔ ∃ f ∈ CC U n v, ∃ u : U, g = EE a ha f * u := Iff.rfl

theorem U_le_UU (a : A d) (ha : a ∈ H n v) : U ≤ UU U n v a ha :=
  fun u hu => ⟨1, Subgroup.one_mem _, ⟨u, hu⟩, by simp⟩

theorem a_eq (a : A d) (ha : a ∈ H n v) :
    ∃ f ∈ CC U n v, a = EE a ha f * ((1 : U) : A d) := by
  refine ⟨Pi.mulSingle (res n v) (FreeGroup.of (QuotientGroup.mk (1 : U))), ?_, ?_⟩
  · intro w
    by_cases h : w = res n v
    · subst h
      rw [Pi.mulSingle_eq_same]
      exact Subgroup.subset_closure ⟨_, by simp [col_mk], rfl⟩
    · rw [Pi.mulSingle_eq_of_ne h]; exact Subgroup.one_mem _
  · ext1 x
    rw [Subgroup.coe_one, mul_one, EE_app]
    by_cases h : res n x = res n v
    · rw [h, Pi.mulSingle_eq_same, ev, FreeGroup.lift_apply_of, bb_mk]; simp
    · rw [Pi.mulSingle_eq_of_ne h, map_one, ha x (fun hx => h (res_eq.2 hx.symm))]; rfl

theorem a_mem_UU (a : A d) (ha : a ∈ H n v) : a ∈ UU U n v a ha :=
  let ⟨f, hf, h⟩ := a_eq (U := U) a ha
  ⟨f, hf, 1, h⟩

theorem UU_countable (hU : Countable U) (a : A d) (ha : a ∈ H n v) : Countable (UU U n v a ha) := by
  have : Countable (Om U n v) := Quotient.countable
  let F : (Lv d n → FreeGroup (Om U n v)) × U → A d := fun p => EE a ha p.1 * p.2
  have : (UU U n v a ha : Set (A d)) ⊆ Set.range F := by
    rintro _ ⟨f, _, u, rfl⟩; exact ⟨(f, u), rfl⟩
  exact ((Set.countable_range F).mono this).to_subtype

theorem stab_EE {a : A d} {ha : a ∈ H n v} {f : Lv d n → FreeGroup (Om U n v)} {u : A d} :
    Stab (EE a ha f * (u : A d)) n v ↔ Stab u n v :=
  ⟨fun h => h.trans (EE_res a ha f _), fun h => h.trans (EE_res a ha f _).symm⟩

theorem keyK' {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) {u : U}
    (hs : Stab (EE a ha f * (u : A d)) n v) {m : ℕ} {z : X d} (hm : n ≤ m) (hz : Pref n v z)
    (hx : Fixes (EE a ha f * (u : A d)) m z) : f (res n v) = 1 ∧ (u : A d) ∈ fixer U n v := by
  have hu := stab_EE.1 hs
  refine hK _ (hf _) u hu m z hm hz fun x h => ?_
  have h1 := hx x h
  rw [mul_app, EE_app, ← res_eq.2 (stab_pref hu (hz.trans (h.mono hm)))] at h1
  exact h1

theorem tw_at (u : U) (f : Lv d n → FreeGroup (Om U n v)) (hu : Stab (u : A d) n v) :
    tw u f (res n v) = FreeGroup.map (sl u) (f (res n v)) := by
  have : (tl v n (u : A d)).symm (res n v) = res n v := by
    rw [Equiv.symm_apply_eq, tl_res]; exact res_eq.2 hu
  rw [tw, this]

theorem EE_unique {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) {u : U}
    (h : EE a ha f * (u : A d) = 1) : f = 1 ∧ u = 1 := by
  have key : ∀ x : X d, f (res n x) = 1 ∧ (u : A d) x = x := by
    intro x
    obtain ⟨g, hg, hgx⟩ := ht v x
    let g' : U := ⟨g, hg⟩
    have h1 : EE a ha (tw g'⁻¹ f) * ((g'⁻¹ * u * g' : U) : A d) = 1 := by
      rw [EE_tw]; push_cast
      calc _ = (g : A d)⁻¹ * (EE a ha f * (u : A d)) * g := by simp only [g']; group
        _ = 1 := by rw [h]; group
    have h2 := keyK' hK (tw_mem g'⁻¹ hf) (u := g'⁻¹ * u * g') (m := n) (z := v)
      (by rw [h1]; exact Pref.refl _ _) le_rfl (Pref.refl _ _) (by rw [h1]; exact fun _ _ => rfl)
    constructor
    · have h3 := h2.1
      have h4 : (tl v n ((g'⁻¹ : U) : A d)).symm (res n v) = res n x := by
        rw [tl_symm_res]; simp only [g', Subgroup.coe_inv, inv_inv]
        exact (res_eq.2 hgx).symm
      rw [tw, h4] at h3
      exact FreeGroup.map_injective (sl g'⁻¹).injective (h3.trans (map_one _).symm)
    · have h3 : g⁻¹ ((u : A d) (g (g⁻¹ x))) = g⁻¹ x := h2.2.2 (g⁻¹ x) (by
        have := (app_pref g⁻¹).2 hgx
        rw [inv_app_self] at this; exact this.symm)
      rw [app_inv_self] at h3
      exact (app_inj g⁻¹).1 h3
  constructor
  · funext w
    have := (key (ext v w)).1
    rwa [res_ext] at this
  · exact Subtype.ext (A.ext fun x => (key x).2)

theorem EE_inj {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {f g : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) (hg : g ∈ CC U n v) {u k : U}
    (h : EE a ha f * (u : A d) = EE a ha g * (k : A d)) : f = g ∧ u = k := by
  have h1 : EE a ha (g⁻¹ * f) * ((u * k⁻¹ : U) : A d) = 1 := by
    rw [map_mul, map_inv]; push_cast
    calc _ = (EE a ha g)⁻¹ * (EE a ha f * (u : A d)) * (k : A d)⁻¹ := by group
      _ = 1 := by rw [h]; group
  obtain ⟨h2, h3⟩ := EE_unique hK ht (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hf) h1
  exact ⟨(inv_mul_eq_one.1 h2).symm, mul_inv_eq_one.1 h3⟩

/-! ## The cone of the new group -/

/-- `C(U_n)`: positive image in `U_{n-1}`, or in `N_n` and positive there. -/
def C2 (C : Set (A d)) (a : A d) (ha : a ∈ H n v) (D : Set (Lv d n → FreeGroup (Om U n v))) :
    Set (A d) :=
  {g | ∃ f ∈ CC U n v, ∃ u : U, g = EE a ha f * (u : A d) ∧ ((u : A d) ∈ C ∨ u = 1 ∧ f ∈ D)}

theorem tw_one (f : Lv d n → FreeGroup (Om U n v)) : tw (1 : U) f = f := by
  funext w
  have h1 : (sl (1 : U) : Equiv.Perm (Om U n v)) = 1 := by ext ω; simp [sl]
  have h2 : (tl v n ((1 : U) : A d)).symm w = w := by
    rw [Equiv.symm_apply_eq]; simp [tl]
  rw [tw, h2, h1]; exact FreeGroup.map.id _

theorem C2_cone {C : Set (A d)} (hC : IsCone U C) {a : A d} {ha : a ∈ H n v}
    (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {D : Set (Lv d n → FreeGroup (Om U n v))} (hD : IsCone (CC U n v) D)
    (hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D) : IsCone (UU U n v a ha) (C2 C a ha D) where
  sub := by rintro _ ⟨f, hf, u, rfl, _⟩; exact ⟨f, hf, u, rfl⟩
  mul := by
    rintro _ ⟨f, hf, u, rfl, h⟩ _ ⟨g, hg, k, rfl, h'⟩
    refine ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k, ?_⟩
    rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
    · exact Or.inl (by push_cast; exact hC.mul _ h _ h')
    · exact Or.inl (by simpa using h)
    · exact Or.inl (by simpa using h')
    · exact Or.inr ⟨by simp, hD.mul _ h _ (hDt _ _ h')⟩
  conj := by
    rintro _ ⟨g, hg, k, rfl⟩ _ ⟨f, hf, u, rfl, h⟩
    have e : EE a ha g * (k : A d) * (EE a ha f * (u : A d)) * (EE a ha g * (k : A d))⁻¹ =
        EE a ha (g * tw k f * tw (k * u * k⁻¹) g⁻¹) * ((k * u * k⁻¹ : U) : A d) := by
      rw [map_mul, map_mul, EE_tw, EE_tw, map_inv]; push_cast; group
    refine ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (tw_mem k hf))
      (tw_mem _ (Subgroup.inv_mem _ hg)), _, e, ?_⟩
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl (by push_cast; exact hC.conj _ k.2 _ h)
    · refine Or.inr ⟨by simp, ?_⟩
      have : k * 1 * k⁻¹ = (1 : U) := by simp
      rw [this, tw_one]
      exact hD.conj _ hg _ (hDt _ _ h)
  one := by
    rintro ⟨f, hf, u, h, h'⟩
    obtain ⟨rfl, rfl⟩ := EE_unique hK ht hf h.symm
    rcases h' with h' | ⟨_, h'⟩
    · exact hC.one (by simpa using h')
    · exact hD.one h'
  tri := by
    rintro _ ⟨f, hf, u, rfl⟩
    rcases hC.tri _ u.2 with h | h | h
    · exact Or.inl ⟨f, hf, u, rfl, Or.inl h⟩
    · have hu : u = 1 := Subtype.ext h
      subst hu
      rcases hD.tri f hf with h | h | h
      · exact Or.inl ⟨f, hf, 1, rfl, Or.inr ⟨rfl, h⟩⟩
      · subst h; exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr ⟨f⁻¹, Subgroup.inv_mem _ hf, 1, by simp, Or.inr ⟨rfl, h⟩⟩)
    · exact Or.inr (Or.inr ⟨_, tw_mem _ (Subgroup.inv_mem _ hf), _, EE_inv a ha f u,
        Or.inl (by simpa using h)⟩)

theorem C2_inter {C : Set (A d)} {a : A d} {ha : a ∈ H n v}
    (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {D : Set (Lv d n → FreeGroup (Om U n v))} (hD : IsCone (CC U n v) D) :
    ∀ u ∈ U, u ∈ C2 C a ha D ↔ u ∈ C := by
  intro u hu
  constructor
  · rintro ⟨f, hf, k, h, h'⟩
    have : EE a ha (1 : Lv d n → FreeGroup (Om U n v)) * ((⟨u, hu⟩ : U) : A d) = EE a ha f * k := by
      rw [map_one, one_mul]; exact h
    obtain ⟨rfl, rfl⟩ := EE_inj hK ht (Subgroup.one_mem _) hf this
    rcases h' with h' | ⟨_, h'⟩
    · exact h'
    · exact absurd h' hD.one
  · exact fun h => ⟨1, Subgroup.one_mem _, ⟨u, hu⟩, by simp, Or.inl h⟩

/-! ## The relative cone of the new group -/

/-- Positive elements of the `v`-component. -/
def D0 (D : Set (Lv d n → FreeGroup (Om U n v))) : Set (FreeGroup (Om U n v)) :=
  {w | Pi.mulSingle (res n v) w ∈ D}

def Q2 (Q : Set (A d)) (a : A d) (ha : a ∈ H n v) (D : Set (Lv d n → FreeGroup (Om U n v))) :
    Set (A d) :=
  {g | ∃ f ∈ CC U n v, ∃ u : U, g = EE a ha f * (u : A d) ∧
    ((u : A d) ∈ Q ∨ (u : A d) ∈ fixer U n v ∧ f (res n v) ∈ D0 D)}

theorem mulSingle_mem {w : FreeGroup (Om U n v)} (hw : w ∈ Subgroup.closure
    (FreeGroup.of '' ((col : Om U n v → Lv d n) ⁻¹' {res n v}))) :
    (Pi.mulSingle (res n v) w : Lv d n → FreeGroup (Om U n v)) ∈ CC U n v := by
  intro x
  by_cases h : x = res n v
  · subst h; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h]; exact Subgroup.one_mem _

theorem D0_map {D : Set (Lv d n → FreeGroup (Om U n v))} (hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D)
    {u : U} (hu : Stab (u : A d) n v) {w : FreeGroup (Om U n v)} (hw : w ∈ D0 D) :
    FreeGroup.map (sl u) w ∈ D0 D := by
  have := hDt u _ hw
  refine (fun (e : (Pi.mulSingle (res n v) (FreeGroup.map (sl u) w) : Lv d n → FreeGroup (Om U n v)) =
      tw u (Pi.mulSingle (res n v) w)) => show Pi.mulSingle (res n v) _ ∈ D from e ▸ this) ?_
  funext x
  by_cases h : x = res n v
  · subst h; rw [tw_at u _ hu, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have : (tl v n (u : A d)).symm x ≠ res n v := by
      rw [Ne, Equiv.symm_apply_eq, tl_res, ← res_eq.2 hu]; exact h
    rw [Pi.mulSingle_eq_of_ne h, tw, Pi.mulSingle_eq_of_ne this, map_one]

theorem fixer_stab {m : ℕ} (_hm : n ≤ m) {U : Subgroup (A d)} {g : A d} (h : g ∈ fixer U m v) :
    Stab g n v := by
  have := h.2 v (Pref.refl _ _)
  rw [Stab, this]; exact Pref.refl _ _

theorem mem_fixer2 {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) {u : U} :
    EE a ha f * (u : A d) ∈ fixer (UU U n v a ha) (n + 1) v ↔
      f (res n v) = 1 ∧ (u : A d) ∈ fixer U n v := by
  constructor
  · intro h
    exact keyK' hK hf (fixer_stab n.le_succ h) n.le_succ (Pref.refl _ _) h.2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨f, hf, u, rfl⟩, fun x hx => ?_⟩
    have hx := hx.mono n.le_succ
    rw [mul_app, h2.2 x hx, EE_app, ← res_eq.2 hx, h1, map_one]; rfl

theorem Q2_rel {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) {a : A d} {ha : a ∈ H n v}
    (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {D : Set (Lv d n → FreeGroup (Om U n v))} (hD : IsCone (CC U n v) D)
    (hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D) :
    IsRelCone (UU U n v a ha) (fixer (UU U n v a ha) (n + 1) v) (Q2 Q a ha D) := by
  have hst : ∀ {u : A d}, u ∈ fixer U n v → Stab u n v := fun h => fixer_stab le_rfl h
  have hmul : ∀ x ∈ D0 D, ∀ y ∈ D0 D, x * y ∈ D0 D := by
    intro x hx y hy
    have := hD.mul _ hx _ hy
    rwa [← Pi.mulSingle_mul] at this
  constructor
  · rintro _ ⟨f, hf, u, rfl, _⟩; exact ⟨f, hf, u, rfl⟩
  · rintro _ ⟨f, hf, u, rfl, h⟩ _ ⟨g, hg, k, rfl, h'⟩
    refine ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k, ?_⟩
    rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
    · exact Or.inl (hQ.mul _ h _ h')
    · exact Or.inl (hQ.right _ h' _ h)
    · exact Or.inl (hQ.left _ h _ h')
    · refine Or.inr ⟨(fixer U n v).mul_mem h h', ?_⟩
      rw [Pi.mul_apply, tw_at u _ (hst h)]
      exact hmul _ h2 _ (D0_map hDt (hst h) h2')
  · rintro j hj _ ⟨g, hg, k, rfl, h'⟩
    obtain ⟨f, hf, u, rfl⟩ := hj.1
    obtain ⟨h2, h⟩ := (mem_fixer2 hK hf).1 hj
    refine ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k, ?_⟩
    rcases h' with h' | ⟨h', h2'⟩
    · exact Or.inl (hQ.left _ h _ h')
    · refine Or.inr ⟨(fixer U n v).mul_mem h h', ?_⟩
      rw [Pi.mul_apply, tw_at u _ (hst h), h2, one_mul]
      exact D0_map hDt (hst h) h2'
  · rintro j hj _ ⟨f, hf, u, rfl, h⟩
    obtain ⟨g, hg, k, rfl⟩ := hj.1
    obtain ⟨h2', h'⟩ := (mem_fixer2 hK hg).1 hj
    refine ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k, ?_⟩
    rcases h with h | ⟨h, h2⟩
    · exact Or.inl (hQ.right _ h' _ h)
    · refine Or.inr ⟨(fixer U n v).mul_mem h h', ?_⟩
      rw [Pi.mul_apply, tw_at u _ (hst h), h2', map_one, mul_one]
      exact h2
  · rintro _ ⟨f, hf, u, rfl, h⟩ hj
    obtain ⟨h2', h'⟩ := (mem_fixer2 hK hf).1 hj
    rcases h with h | ⟨h, h2⟩
    · exact hQ.disj _ h h'
    · rw [h2'] at h2
      apply hD.one
      have h3 : Pi.mulSingle (res n v) (1 : FreeGroup (Om U n v)) ∈ D := h2
      rwa [Pi.mulSingle_one] at h3
  · rintro _ ⟨f, hf, u, rfl⟩
    rcases hQ.tri _ u.2 with h | h | h
    · exact Or.inl ⟨f, hf, u, rfl, Or.inl h⟩
    · rcases hD.tri _ (mulSingle_mem (hf (res n v))) with h1 | h1 | h1
      · exact Or.inl ⟨f, hf, u, rfl, Or.inr ⟨h, h1⟩⟩
      · refine Or.inr (Or.inl ((mem_fixer2 hK hf).2 ⟨?_, h⟩))
        have := congrFun h1 (res n v)
        rwa [Pi.mulSingle_eq_same] at this
      · refine Or.inr (Or.inr ⟨_, tw_mem _ (Subgroup.inv_mem _ hf), _, EE_inv a ha f u, Or.inr ?_⟩)
        have h3 := (fixer U n v).inv_mem h
        refine ⟨h3, ?_⟩
        rw [tw_at u⁻¹ _ (hst h3)]
        refine D0_map hDt (hst h3) ?_
        rwa [← Pi.mulSingle_inv] at h1
    · exact Or.inr (Or.inr ⟨_, tw_mem _ (Subgroup.inv_mem _ hf), _, EE_inv a ha f u, Or.inl h⟩)

/-! ## The retraction `U_n → U_{n-1}` -/

/-- The `U_{n-1}`-part of an element of `U_n = N_n ⋊ U_{n-1}`. -/
noncomputable def retr (a : A d) (ha : a ∈ H n v) (g : A d) : A d :=
  if h : g ∈ UU U n v a ha then ((mem_UU.1 h).choose_spec.2.choose : U) else 1

theorem retr_eq {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) (u : U) :
    retr (U := U) a ha (EE a ha f * (u : A d)) = u := by
  have h : EE a ha f * (u : A d) ∈ UU U n v a ha := ⟨f, hf, u, rfl⟩
  rw [retr, dif_pos h]
  have h1 := (mem_UU.1 h).choose_spec
  exact congrArg _ (EE_inj hK ht hf h1.1 h1.2.choose_spec).2.symm

theorem retr_isRetr {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x)) :
    IsRetr U (UU U n v a ha) n v (retr (U := U) a ha) where
  mem := by
    rintro _ ⟨f, hf, u, rfl⟩
    rw [retr_eq hK ht hf]; exact u.2
  mul := by
    rintro _ ⟨f, hf, u, rfl⟩ _ ⟨g, hg, k, rfl⟩
    rw [EE_mul_mul, retr_eq hK ht (Subgroup.mul_mem _ hf (tw_mem u hg)), retr_eq hK ht hf,
      retr_eq hK ht hg]
    rfl
  id := by
    intro u hu
    have := retr_eq hK ht (Subgroup.one_mem (CC U n v)) ⟨u, hu⟩
    rwa [map_one, one_mul] at this
  fix := by
    rintro _ ⟨f, hf, u, rfl⟩ h
    rw [retr_eq hK ht hf]
    exact ((mem_fixer2 hK hf).1 ⟨⟨f, hf, u, rfl⟩, h⟩).2.2

theorem fixes_down {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha) :
    ∀ g ∈ UU U n v a ha, Fixes g (n + 1) v → Fixes g n v := by
  rintro _ ⟨f, hf, u, rfl⟩ h x hx
  obtain ⟨h1, h2⟩ := (mem_fixer2 hK hf).1 ⟨⟨f, hf, u, rfl⟩, h⟩
  rw [mul_app, h2.2 x hx, EE_app, ← res_eq.2 hx, h1, map_one]; rfl

/-! ## Assembly -/

theorem step_of (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) : StepStatement := by
  intro d hd v n U C Q S
  obtain ⟨a, ha, hcyc, hw⟩ := h1 d hd n v (PP U n v) (PP_countable S.countable) PP_le (PP_TF S)
  have hK : KProp (U := U) a ha := keyK hF a ha hw
  let _ : LinearOrder (Om U n v) := omOrder S.rel
  obtain ⟨D, hD, hDe⟩ := h4 (Om U n v) (Lv d n) col
  have hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D := by
    intro u f hf
    let s : Om U n v ≃o Om U n v := StrictMono.orderIsoOfSurjective (sl u)
      (fun x y h => (sl_lt S.rel u x y).2 h) (sl u).surjective
    exact hDe s (tl v n (u : A d)) (fun ω => col_sl u ω) f hf
  have hne : a ≠ 1 := by
    rintro h
    refine hw (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) ?_ n v le_rfl (Pref.refl _ _) ?_
    · intro h
      have := congrArg (Monoid.Coprod.snd) h
      simp at this
    · intro x _
      simp [evalAt, h]
  have hnU : a ∉ U := by
    intro h
    obtain ⟨f, hf, h1⟩ := a_eq (U := U) a ha
    have h2 := retr_eq hK S.trans hf 1
    rw [← h1, (retr_isRetr hK S.trans).id a h] at h2
    exact hne h2
  refine ⟨UU U n v a ha, C2 C a ha D, Q2 Q a ha D,
    ⟨UU_countable S.countable a ha, ?_, ?_, C2_cone S.cone hK S.trans hD hDt,
      Q2_rel S.rel hK S.trans hD hDt⟩, U_le_UU a ha, C2_inter hK S.trans hD,
    ⟨a, a_mem_UU a ha, hne, ha, hnU⟩, fixes_down hK, _, retr_isRetr hK S.trans⟩
  · intro x y
    obtain ⟨g, hg, hgx⟩ := S.trans x v
    obtain ⟨k, hk, hky⟩ := S.trans y v
    have hpow : ∀ (j : ℕ) (z : X d), Pref n v z →
        Pref n v ((a ^ j) z) ∧ (((a ^ j) z) n).val = ((z n).val + j) % d n := by
      intro j
      induction j with
      | zero => intro z hz; exact ⟨hz, by simp [Nat.mod_eq_of_lt (z n).2]⟩
      | succ j ih =>
        intro z hz
        obtain ⟨i1, i2⟩ := ih z hz
        rw [pow_succ', mul_app]
        refine ⟨i1.trans (H_pref ha _).symm, ?_⟩
        rw [hcyc _ i1, i2, Nat.mod_add_mod, add_assoc]
    let j := ((k y) n).val + (d n - ((g x) n).val)
    obtain ⟨p1, p2⟩ := hpow j (g x) hgx
    refine ⟨k⁻¹ * a ^ j * g, Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (U_le_UU a ha hk)) (Subgroup.pow_mem _ (a_mem_UU a ha) _))
      (U_le_UU a ha hg), ?_⟩
    have : Pref (n + 1) (k y) ((a ^ j) (g x)) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact (hky.symm.trans p1) i h
      · apply Fin.ext
        rw [p2]
        have h1 := ((g x) i).2
        have h2 := ((k y) i).2
        have : ((g x) i).val + j = ((k y) i).val + d i := by simp only [j]; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have h := (app_pref k⁻¹).2 this
    rwa [inv_app_self] at h
  · rintro _ ⟨f, hf, u, rfl⟩ hs m z hm hz hx
    have hs : Stab (EE a ha f * (u : A d)) n v := Pref.mono n.le_succ hs
    have := keyK' hK hf hs (n.le_succ.trans hm) (hz.mono n.le_succ) hx
    exact ((mem_fixer2 hK hf).2 this).2

end BIWB7
