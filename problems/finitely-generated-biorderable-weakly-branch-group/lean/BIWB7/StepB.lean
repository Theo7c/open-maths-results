import BIWB7.StepA

/-! # Induction step, part B: joint freeness on the subtree (Lemma 2 (b), (d), (e), key fact) -/
namespace BIWB7
open Classical

variable {d : ℕ → ℕ}

theorem stab_pref {g : A d} {n : ℕ} {v x : X d} (hg : Stab g n v) (hx : Pref n v x) :
    Pref n v (g x) := hg.trans ((app_pref g).2 hx)

/-- The automorphisms fixing the vertex (`v`, `n`). -/
def Stb (n : ℕ) (v : X d) : Subgroup (A d) where
  carrier := {g | Stab g n v}
  one_mem' := Pref.refl _ _
  mul_mem' := fun {f g} hf hg => (stab_pref (show Stab f n v from hf) hg : Pref n v (f (g v)))
  inv_mem' := fun {f} hf => by
    have h := (app_pref f⁻¹).2 hf
    rw [inv_app_self] at h; exact h.symm

theorem rho_aux {n : ℕ} {v : X d} {g : A d} (hg : Stab g n v) (k : ℕ) (x y : X d) :
    Pref k (if Pref n v x then g x else x) (if Pref n v y then g y else y) ↔ Pref k x y := by
  have mixed : ∀ x y : X d, Pref n v x → ¬ Pref n v y → (Pref k (g x) y ↔ Pref k x y) := by
    intro x y hx hy
    rcases le_total k n with hk | hk
    · have : Pref k (g x) x := ((stab_pref hg hx).symm.trans hx).mono hk
      exact ⟨fun h => this.symm.trans h, fun h => this.trans h⟩
    · exact ⟨fun h => absurd ((stab_pref hg hx).trans (h.mono hk)) hy,
        fun h => absurd (hx.trans (h.mono hk)) hy⟩
  split_ifs with hx hy hy
  · exact app_pref g
  · exact mixed x y hx hy
  · constructor
    · exact fun h => ((mixed y x hy hx).1 h.symm).symm
    · exact fun h => ((mixed y x hy hx).2 h.symm).symm
  · exact Iff.rfl

/-- Restriction to the subtree, extended by the identity. -/
noncomputable def rho (n : ℕ) (v : X d) : Stb n v →* A d where
  toFun g := ⟨⟨fun x => if Pref n v x then (g : A d) x else x,
      fun x => if Pref n v x then (g : A d)⁻¹ x else x,
      fun x => by
        by_cases hx : Pref n v x
        · simp [hx, stab_pref g.2 hx]
        · simp [hx],
      fun x => by
        by_cases hx : Pref n v x
        · have := stab_pref ((Stb n v).inv_mem g.2) hx
          change (if Pref n v (if Pref n v x then (g : A d)⁻¹ x else x) then
            (g : A d) (if Pref n v x then (g : A d)⁻¹ x else x) else
            (if Pref n v x then (g : A d)⁻¹ x else x)) = x
          rw [if_pos hx, if_pos this, app_inv_self]
        · simp [hx]⟩, rho_aux g.2⟩
  map_one' := by ext1 x; change (if _ then _ else _) = _; simp
  map_mul' f g := by
    ext1 x
    change (if _ then _ else _) = (if Pref n v (if _ then _ else _) then _ else _)
    by_cases hx : Pref n v x
    · simp [hx, stab_pref g.2 hx]
    · simp [hx]

theorem rho_in {n : ℕ} {v : X d} (g : Stb n v) {x : X d} (hx : Pref n v x) :
    rho n v g x = (g : A d) x := by
  change (if _ then _ else _) = _; rw [if_pos hx]

theorem rho_H {n : ℕ} {v : X d} (g : Stb n v) : rho n v g ∈ H n v := fun x hx => by
  change (if _ then _ else _) = _; rw [if_neg hx]

/-- `P_n`: the action of the stabiliser of the vertex in `U` on the subtree. -/
noncomputable def PP (U : Subgroup (A d)) (n : ℕ) (v : X d) : Subgroup (A d) :=
  (U.subgroupOf (Stb n v)).map (rho n v)

theorem rho_PP {U : Subgroup (A d)} {n : ℕ} {v : X d} {g : A d} (hU : g ∈ U) (h : Stab g n v) :
    rho n v ⟨g, h⟩ ∈ PP U n v := ⟨⟨g, h⟩, by simpa [Subgroup.mem_subgroupOf] using hU, rfl⟩

theorem PP_le {U : Subgroup (A d)} {n : ℕ} {v : X d} : PP U n v ≤ H n v := by
  rintro _ ⟨g, _, rfl⟩; exact rho_H g

theorem PP_countable {U : Subgroup (A d)} {n : ℕ} {v : X d} (h : Countable U) :
    Countable (PP U n v) := by
  let f : {u : U // Stab (u : A d) n v} → PP U n v := fun u => ⟨_, rho_PP u.1.2 u.2⟩
  refine Function.Surjective.countable (f := f) ?_
  rintro ⟨_, ⟨g, hg⟩, hU, rfl⟩
  exact ⟨⟨⟨g, by simpa [Subgroup.mem_subgroupOf] using hU⟩, hg⟩, rfl⟩

theorem PP_TF {v : X d} {n : ℕ} {U : Subgroup (A d)} {C Q : Set (A d)} (S : Stage v n U C Q) :
    TF (PP U n v) n v := by
  rintro _ ⟨⟨g, hg⟩, hU, rfl⟩ m z hm hz hf
  have hU : g ∈ U := by simpa [Subgroup.mem_subgroupOf] using hU
  have : Fixes g m z := fun x hx => by
    have h := hf x hx
    rwa [rho_in _ (hz.trans (hx.mono hm))] at h
  have h2 := S.tf g hU hg m z hm hz this
  ext1 x
  by_cases hx : Pref n v x
  · rw [rho_in _ hx]; exact h2 x hx
  · exact rho_H _ x hx

theorem map_inj_closure {α β : Type} {S : Set α} {θ : α → β} (h : Set.InjOn θ S) {w : FreeGroup α}
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' S)) (h1 : FreeGroup.map θ w = 1) : w = 1 := by
  have : S = Set.range (Subtype.val : S → α) := by simp
  rw [this, ← FreeGroup.range_map] at hw
  obtain ⟨w', rfl⟩ := hw
  rw [FreeGroup.map.comp] at h1
  have hi : Function.Injective (θ ∘ (Subtype.val : S → α)) := h.injective
  rw [FreeGroup.map_injective hi (h1.trans (map_one _).symm), map_one]

/-- The property of `a` used from now on. -/
def KProp {U : Subgroup (A d)} {n : ℕ} {v : X d} (a : A d) (ha : a ∈ H n v) : Prop :=
  ∀ w ∈ Subgroup.closure (FreeGroup.of '' ((col : Om U n v → Lv d n) ⁻¹' {res n v})), ∀ u : U,
    Stab (u : A d) n v → ∀ m z, n ≤ m → Pref n v z → Fixes (ev a ha w * (u : A d)) m z →
      w = 1 ∧ (u : A d) ∈ fixer U n v

theorem keyK (hF : FreeConj) {U : Subgroup (A d)} {n : ℕ} {v : X d} (a : A d) (ha : a ∈ H n v)
    (hw : ∀ w : Monoid.Coprod (PP U n v) (Multiplicative ℤ), w ≠ 1 →
      ∀ m z, n ≤ m → Pref n v z → ¬ Fixes (evalAt (PP U n v) a w) m z) :
    KProp (U := U) a ha := by
  let P := PP U n v
  let cj : P → Monoid.Coprod P (Multiplicative ℤ) := fun q =>
    Monoid.Coprod.inl q * Monoid.Coprod.inr (Multiplicative.ofAdd 1) * (Monoid.Coprod.inl q)⁻¹
  have hcj : ∀ q : P, evalAt P a (cj q) = q * a * (q : A d)⁻¹ := by
    intro q; simp [cj, evalAt, zpowersHom_apply]
  let θ : Om U n v → P := fun ω =>
    if h : Stab (ω.out : A d) n v then ⟨rho n v ⟨_, h⟩, rho_PP ω.out.2 h⟩ else 1
  have hout : ∀ ω : Om U n v, (QuotientGroup.mk ω.out : Om U n v) = ω := fun ω => Quotient.out_eq' ω
  have hst : ∀ ω : Om U n v, col ω = res n v → Stab (ω.out : A d) n v := by
    intro ω h
    rw [← hout ω, col_mk] at h
    exact (res_eq.1 h).symm
  have hθ : ∀ ω (h : col ω = res n v), ((θ ω : P) : A d) = rho n v ⟨_, hst ω h⟩ := by
    intro ω h; simp only [θ]; rw [dif_pos (hst ω h)]
  have hb : ∀ ω, col ω = res n v → bb a ha ω = evalAt P a (cj (θ ω)) := by
    intro ω h
    rw [hcj, hθ ω h]
    conv_lhs => rw [← hout ω, bb_mk]
    set g : A d := (ω.out : A d) with hg
    set r : A d := rho n v ⟨g, hst ω h⟩ with hr
    have hfix : Fixes (r⁻¹ * g) n v := by
      intro x hx
      rw [mul_app, inv_app_eq, hr, rho_in _ hx]
    have hc := fix_comm ha hfix
    calc g * a * g⁻¹ = r * ((r⁻¹ * g) * a) * g⁻¹ := by group
      _ = r * (a * (r⁻¹ * g)) * g⁻¹ := by rw [hc]
      _ = r * a * r⁻¹ := by group
  have hinj : Set.InjOn θ ((col : Om U n v → Lv d n) ⁻¹' {res n v}) := by
    intro ω h ω' h' e
    have e := congrArg (Subtype.val) e
    rw [hθ ω h, hθ ω' h'] at e
    rw [← hout ω, ← hout ω', om_eq]
    refine ⟨U.mul_mem (U.inv_mem ω.out.2) ω'.out.2, fun x hx => ?_⟩
    rw [mul_app, inv_app_eq]
    have := congrArg (fun g : A d => g x) e
    simp only [rho_in _ hx] at this
    exact this.symm
  have hev : ∀ w ∈ Subgroup.closure (FreeGroup.of '' ((col : Om U n v → Lv d n) ⁻¹' {res n v})),
      ev a ha w = evalAt P a (FreeGroup.lift cj (FreeGroup.map θ w)) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      rw [ev, FreeGroup.lift_apply_of, FreeGroup.map.of, FreeGroup.lift_apply_of]
      exact hb ω hω
    | one => simp
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
    | inv x _ hx => simp only [map_inv, hx]
  intro w hwm u hu m z hm hz hf
  let p : P := ⟨rho n v ⟨u, hu⟩, rho_PP u.2 hu⟩
  have h1 : FreeGroup.lift cj (FreeGroup.map θ w) * Monoid.Coprod.inl p = 1 := by
    by_contra hne
    refine hw _ hne m z hm hz fun x hx => ?_
    have hx' : Pref n v x := hz.trans (hx.mono hm)
    have hp : evalAt P a (Monoid.Coprod.inl p) = rho n v ⟨u, hu⟩ := by simp [evalAt, p]
    rw [map_mul, hp, ← hev w hwm, mul_app, rho_in _ hx']
    exact hf x hx
  obtain ⟨h2, h3⟩ := hF P _ _ h1
  refine ⟨map_inj_closure hinj hwm h2, u.2, fun x hx => ?_⟩
  have := congrArg (fun q : P => (q : A d) x) h3
  simpa [p, rho_in _ hx] using this

end BIWB7
