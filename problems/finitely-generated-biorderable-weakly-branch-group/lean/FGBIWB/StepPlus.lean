import BIWB7.StepC

/-! # The induction step of BIWB7, exporting more of what its proof gives -/
namespace FGBIWB
open BIWB7 Classical

variable {d : ℕ → ℕ}

/-- What a step from `U` to `U' = ⟨U, a⟩` provides. -/
structure Step (v : X d) (n : ℕ) (U : Subgroup (A d)) (C : Set (A d)) (U' : Subgroup (A d))
    (C' : Set (A d)) (a : A d) (ρ : U' →* A d) : Prop where
  le : U ≤ U'
  mem : a ∈ U'
  supp : a ∈ H n v
  ret : ∀ u (h : u ∈ U), ρ ⟨u, le h⟩ = u
  ret_a : ρ ⟨a, mem⟩ = 1
  pos : ∀ g : U', ρ g ∈ C → (g : A d) ∈ C'
  moves : ∀ m z, n ≤ m → Pref n v z → ¬ Fixes a m z
  comm : ∀ u ∈ U, Stab u n v → u * a = a * u → Fixes u n v

theorem comm_of_K {U : Subgroup (A d)} {n : ℕ} {v : X d} {a : A d} {ha : a ∈ H n v}
    (hK : KProp (U := U) a ha) (u : A d) (hu : u ∈ U) (hs : Stab u n v) (hc : u * a = a * u) :
    Fixes u n v := by
  let u' : U := ⟨u, hu⟩
  let w : FreeGroup (Om U n v) :=
    FreeGroup.of (QuotientGroup.mk 1) * (FreeGroup.of (QuotientGroup.mk u'))⁻¹
  have hw : w ∈ Subgroup.closure (FreeGroup.of '' ((col : Om U n v → Lv d n) ⁻¹' {res n v})) := by
    refine Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, ?_, rfl⟩)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, ?_, rfl⟩))
    · rfl
    · exact (res_eq.2 hs).symm
  have he : ev a ha w = 1 := by
    simp only [w, map_mul, map_inv, ev, FreeGroup.lift_apply_of, bb_mk]
    simp only [u', hc]
    simp
  have h1 := (hK w hw 1 (Pref.refl _ _) n v le_rfl (Pref.refl _ _)
    (by rw [he]; exact fun _ _ => rfl)).1
  have h2 : (QuotientGroup.mk 1 : Om U n v) = QuotientGroup.mk u' :=
    FreeGroup.of_injective (mul_inv_eq_one.1 h1)
  have h3 := (om_eq.1 h2).2
  simpa [u'] using h3

section ret
variable {U : Subgroup (A d)} {n : ℕ} {v : X d} {a : A d} {ha : a ∈ H n v}

/-- The `U`-part of an element of the new group. -/
noncomputable def rt (g : UU U n v a ha) : U := (mem_UU.1 g.2).choose_spec.2.choose

theorem rt_spec (g : UU U n v a ha) : ∃ f ∈ CC U n v, (g : A d) = EE a ha f * (rt g : A d) :=
  ⟨_, (mem_UU.1 g.2).choose_spec.1, (mem_UU.1 g.2).choose_spec.2.choose_spec⟩

theorem rt_eq (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    (g : UU U n v a ha) {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) {u : U}
    (h : (g : A d) = EE a ha f * (u : A d)) : rt g = u := by
  obtain ⟨f', hf', h'⟩ := rt_spec g
  exact (EE_inj hK ht hf' hf (h'.symm.trans h)).2

/-- The retraction onto `U`. -/
noncomputable def rtHom (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x)) :
    UU U n v a ha →* A d where
  toFun g := rt g
  map_one' := by
    rw [rt_eq hK ht 1 (Subgroup.one_mem _) (u := 1) (by simp)]; rfl
  map_mul' g k := by
    obtain ⟨f, hf, h⟩ := rt_spec g
    obtain ⟨f', hf', h'⟩ := rt_spec k
    rw [rt_eq hK ht (g * k) (Subgroup.mul_mem _ hf (tw_mem (rt g) hf')) (u := rt g * rt k) (by
      rw [Subgroup.coe_mul, h, h']; exact EE_mul_mul a ha f f' _ _)]
    rfl
end ret

theorem step_plus (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) (hd : ∀ n, 2 ≤ d n) {v : X d} {n : ℕ}
    {U : Subgroup (A d)} {C Q : Set (A d)} (S : Stage v n U C Q)
    (hT : ∀ x y : X d, ∃ g ∈ U, Pref (n + 1) y (g x)) :
    ∃ (U' : Subgroup (A d)) (C' Q' : Set (A d)) (a : A d) (ρ : U' →* A d), Stage v (n + 1) U' C' Q' ∧ Step v n U C U' C' a ρ := by
  obtain ⟨a, ha, _, hw⟩ := h1 d hd n v (PP U n v) (PP_countable S.countable) PP_le (PP_TF S)
  have hK : KProp (U := U) a ha := keyK hF a ha hw
  let _ : LinearOrder (Om U n v) := omOrder S.rel
  obtain ⟨D, hD, hDe⟩ := h4 (Om U n v) (Lv d n) col
  have hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D := by
    intro u f hf
    let s : Om U n v ≃o Om U n v := StrictMono.orderIsoOfSurjective (sl u)
      (fun x y h => (sl_lt S.rel u x y).2 h) (sl u).surjective
    exact hDe s (tl v n (u : A d)) (fun ω => col_sl u ω) f hf
  refine ⟨UU U n v a ha, C2 C a ha D, Q2 Q a ha D, a, rtHom hK S.trans,
    ⟨UU_countable S.countable a ha, ?_, ?_, C2_cone S.cone hK S.trans hD hDt,
      Q2_rel S.rel hK S.trans hD hDt⟩,
    ⟨U_le_UU a ha, a_mem_UU a ha, ha, ?_, ?_, ?_, ?_, comm_of_K hK⟩⟩
  · intro x y
    obtain ⟨g, hg, h⟩ := hT x y
    exact ⟨g, U_le_UU a ha hg, h⟩
  · rintro _ ⟨f, hf, u, rfl⟩ hs m z hm hz hx
    have hs : Stab (EE a ha f * (u : A d)) n v := Pref.mono n.le_succ hs
    have := keyK' hK hf hs (n.le_succ.trans hm) (hz.mono n.le_succ) hx
    exact ((mem_fixer2 hK hf).2 this).2
  · intro u hu
    exact congrArg Subtype.val (rt_eq hK S.trans ⟨u, U_le_UU a ha hu⟩ (Subgroup.one_mem _)
      (u := ⟨u, hu⟩) (by simp))
  · refine congrArg Subtype.val (rt_eq hK S.trans ⟨a, a_mem_UU a ha⟩
      (f := Pi.mulSingle (res n v) (FreeGroup.of (QuotientGroup.mk 1)))
      (mulSingle_mem (Subgroup.subset_closure ⟨_, rfl, rfl⟩)) (u := 1) ?_)
    ext1 x
    rw [Subgroup.coe_one, mul_one, EE_app]
    by_cases h : res n x = res n v
    · rw [h, Pi.mulSingle_eq_same, ev, FreeGroup.lift_apply_of, bb_mk]; simp
    · rw [Pi.mulSingle_eq_of_ne h, map_one, ha x (fun hx => h (res_eq.2 hx.symm))]; rfl
  · intro g hg
    obtain ⟨f, hf, h⟩ := rt_spec g
    exact ⟨f, hf, rt g, h, Or.inl hg⟩
  · intro m z hm hz h
    refine hw (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) ?_ m z hm hz ?_
    · intro h
      have := congrArg (Monoid.Coprod.snd) h
      simp at this
    · simpa [evalAt] using h

end FGBIWB
