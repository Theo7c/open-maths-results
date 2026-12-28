import BIWB7.Interfaces

/-! # Induction step, part A: the coset space, its order, and the evaluation map `E` -/
namespace BIWB7
open Classical

variable {d : ℕ → ℕ}

/-- Vertices of level `n`. -/
abbrev Lv (d : ℕ → ℕ) (n : ℕ) : Type := (i : Fin n) → Fin (d i)

/-- The vertex of level `n` on the ray `x`. -/
def res (n : ℕ) (x : X d) : Lv d n := fun i => x i

/-- Some ray through a vertex. -/
noncomputable def ext (v : X d) {n : ℕ} (w : Lv d n) : X d :=
  fun i => if h : i < n then w ⟨i, h⟩ else v i

theorem res_eq {n : ℕ} {x y : X d} : res n x = res n y ↔ Pref n x y :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.2⟩

@[simp] theorem res_ext (v : X d) {n : ℕ} (w : Lv d n) : res n (ext v w) = w := by
  funext i; simp [res, ext]

/-- Action of an automorphism on level `n`. -/
noncomputable def tl (v : X d) (n : ℕ) (g : A d) : Equiv.Perm (Lv d n) where
  toFun w := res n (g (ext v w))
  invFun w := res n (g⁻¹ (ext v w))
  left_inv w := by
    have h : Pref n (ext v (res n (g (ext v w)))) (g (ext v w)) := res_eq.1 (res_ext _ _)
    have h2 := (app_pref g⁻¹).2 h
    rw [inv_app_self] at h2
    exact (res_eq.2 h2).trans (res_ext _ _)
  right_inv w := by
    have h : Pref n (ext v (res n (g⁻¹ (ext v w)))) (g⁻¹ (ext v w)) := res_eq.1 (res_ext _ _)
    have h2 := (app_pref g).2 h
    rw [app_inv_self] at h2
    exact (res_eq.2 h2).trans (res_ext _ _)

theorem tl_res (v : X d) (n : ℕ) (g : A d) (x : X d) : tl v n g (res n x) = res n (g x) :=
  res_eq.2 ((app_pref g).2 (res_eq.1 (res_ext _ _)))

theorem tl_symm_res (v : X d) (n : ℕ) (g : A d) (x : X d) :
    (tl v n g).symm (res n x) = res n (g⁻¹ x) := by
  rw [Equiv.symm_apply_eq, tl_res, app_inv_self]

theorem fix_comm {n : ℕ} {v : X d} {a g : A d} (ha : a ∈ H n v) (hg : Fixes g n v) :
    g * a = a * g := by
  ext1 z
  rw [mul_app, mul_app]
  by_cases hz : Pref n v z
  · rw [hg z hz]
    apply hg
    by_contra hc
    have h1 := ha _ hc
    rw [app_inj] at h1
    rw [h1] at hc; exact hc hz
  · have : ¬ Pref n v (g z) := by
      intro h2
      have h3 := hg _ h2
      rw [app_inj] at h3
      rw [h3] at h2; exact hz h2
    rw [ha z hz, ha _ this]

/-- The coset space `U / J`. -/
abbrev Om (U : Subgroup (A d)) (n : ℕ) (v : X d) : Type := ↥U ⧸ (fixer U n v).subgroupOf U

section order
variable {U : Subgroup (A d)} {n : ℕ} {v : X d}

theorem om_eq {x y : U} : (QuotientGroup.mk x : Om U n v) = QuotientGroup.mk y ↔
    ((x : A d)⁻¹ * y) ∈ fixer U n v := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]; rfl

def omLt (Q : Set (A d)) (a b : Om U n v) : Prop :=
  ∃ x y : U, QuotientGroup.mk x = a ∧ QuotientGroup.mk y = b ∧ ((x : A d)⁻¹ * y) ∈ Q

theorem omLt_mk {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) {x y : U} :
    omLt Q (QuotientGroup.mk x : Om U n v) (QuotientGroup.mk y) ↔ ((x : A d)⁻¹ * y) ∈ Q := by
  constructor
  · rintro ⟨x', y', hx, hy, h⟩
    have hx := om_eq.1 hx.symm
    have hy := om_eq.1 hy
    have := hQ.right _ hy _ (hQ.left _ hx _ h)
    convert this using 1; group
  · exact fun h => ⟨x, y, rfl, rfl, h⟩

theorem omLt_sto {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) :
    IsStrictTotalOrder (Om U n v) (omLt Q) where
  trichotomous a b := by
    induction a using QuotientGroup.induction_on with | _ x
    induction b using QuotientGroup.induction_on with | _ y
    rw [omLt_mk hQ, omLt_mk hQ, om_eq]
    intro h1 h2
    rcases hQ.tri _ (U.mul_mem (U.inv_mem x.2) y.2) with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd (by simpa using h) h2
  irrefl a := by
    induction a using QuotientGroup.induction_on with | _ x
    rw [omLt_mk hQ]; intro h
    exact hQ.disj _ h (by simp)
  trans a b c := by
    induction a using QuotientGroup.induction_on with | _ x
    induction b using QuotientGroup.induction_on with | _ y
    induction c using QuotientGroup.induction_on with | _ z
    rw [omLt_mk hQ, omLt_mk hQ, omLt_mk hQ]; intro h1 h2
    have := hQ.mul _ h1 _ h2
    convert this using 1; group

/-- The order on `U / J` given by the relative cone. -/
noncomputable abbrev omOrder {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) :
    LinearOrder (Om U n v) :=
  haveI := omLt_sto hQ
  linearOrderOfSTO (omLt Q)

/-- Left translation on `U / J`. -/
def sl (u : U) : Equiv.Perm (Om U n v) := MulAction.toPerm u

theorem sl_mk (u x : U) : sl u (QuotientGroup.mk x : Om U n v) = QuotientGroup.mk (u * x) := rfl

theorem sl_lt {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) (u : U) (a b : Om U n v) :
    omLt Q (sl u a) (sl u b) ↔ omLt Q a b := by
  induction a using QuotientGroup.induction_on with | _ x
  induction b using QuotientGroup.induction_on with | _ y
  rw [sl_mk, sl_mk, omLt_mk hQ, omLt_mk hQ]
  have : ((u * x : U) : A d)⁻¹ * ((u * y : U) : A d) = (x : A d)⁻¹ * y := by
    push_cast; group
  rw [this]

/-- The vertex `u v` of level `n` belonging to the coset `u J`. -/
def col : Om U n v → Lv d n := Quotient.lift (fun u : U => res n ((u : A d) v)) (by
  intro x y h
  have h : (QuotientGroup.mk x : Om U n v) = QuotientGroup.mk y := Quotient.sound h
  have h := (om_eq.1 h).2 v (Pref.refl _ _)
  rw [mul_app, inv_app_eq] at h
  exact congrArg _ h.symm)

theorem col_mk (u : U) : col (QuotientGroup.mk u : Om U n v) = res n ((u : A d) v) := rfl

theorem col_sl (u : U) (a : Om U n v) : col (sl u a) = tl v n (u : A d) (col a) := by
  induction a using QuotientGroup.induction_on with | _ x
  rw [sl_mk, col_mk, col_mk, tl_res]; rfl

/-- The conjugates `b_ω = u a u⁻¹`, `ω = u J`. -/
def bb (a : A d) (ha : a ∈ H n v) : Om U n v → A d :=
  Quotient.lift (fun u : U => (u : A d) * a * (u : A d)⁻¹) (by
    intro x y h
    have h : (QuotientGroup.mk x : Om U n v) = QuotientGroup.mk y := Quotient.sound h
    have h := (om_eq.1 h).2
    have hc : ((x : A d)⁻¹ * y) * a = a * ((x : A d)⁻¹ * y) := by
      exact fix_comm ha h
    calc (x : A d) * a * (x : A d)⁻¹
        = x * (a * ((x : A d)⁻¹ * y)) * (y : A d)⁻¹ := by group
      _ = x * (((x : A d)⁻¹ * y) * a) * (y : A d)⁻¹ := by rw [hc]
      _ = y * a * (y : A d)⁻¹ := by group)

theorem bb_mk (a : A d) (ha : a ∈ H n v) (u : U) :
    bb a ha (QuotientGroup.mk u : Om U n v) = (u : A d) * a * (u : A d)⁻¹ := rfl

/-- Evaluation of words in the `b_ω`. -/
def ev (a : A d) (ha : a ∈ H n v) : FreeGroup (Om U n v) →* A d := FreeGroup.lift (bb a ha)

theorem ev_sl (a : A d) (ha : a ∈ H n v) (u : U) (w : FreeGroup (Om U n v)) :
    ev a ha (FreeGroup.map (sl u) w) = u * ev a ha w * (u : A d)⁻¹ := by
  have : (ev a ha).comp (FreeGroup.map (sl u)) =
      ((MulAut.conj (u : A d)).toMonoidHom).comp (ev (U := U) a ha) := by
    ext1 ω
    induction ω using QuotientGroup.induction_on with | _ x
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, ev, FreeGroup.lift_apply_of, sl_mk, bb_mk,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    push_cast; group
  exact DFunLike.congr_fun this w

theorem H_pref {a : A d} (ha : a ∈ H n v) (x : X d) : Pref n (a x) x := by
  by_cases hx : Pref n v x
  · by_cases h : Pref n v (a x)
    · exact h.symm.trans hx
    · have := ha _ h
      rw [app_inj] at this
      rw [this]; exact Pref.refl _ _
  · rw [ha x hx]; exact Pref.refl _ _

theorem ev_pref (a : A d) (ha : a ∈ H n v) (w : FreeGroup (Om U n v)) (x : X d) :
    Pref n (ev a ha w x) x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => rw [map_one]; exact Pref.refl _ _
  | of ω =>
    induction ω using QuotientGroup.induction_on with | _ u
    rw [ev, FreeGroup.lift_apply_of, bb_mk, mul_app, mul_app]
    have := (app_pref (u : A d)).2 (H_pref ha ((u : A d)⁻¹ x))
    rwa [app_inv_self] at this
  | inv_of ω h =>
    rw [map_inv]
    have := h ((ev a ha (FreeGroup.of ω))⁻¹ x)
    rw [app_inv_self] at this
    exact this.symm
  | mul w w' h h' =>
    rw [map_mul, mul_app]; exact (h _).trans (h' _)

theorem ev_res (a : A d) (ha : a ∈ H n v) (w : FreeGroup (Om U n v)) (x : X d) :
    res n (ev a ha w x) = res n x := res_eq.2 (ev_pref a ha w x)

/-- The word `f w` acts on the subtree of the vertex `w`, simultaneously for all `w` of level `n`. -/
def EE (a : A d) (ha : a ∈ H n v) : (Lv d n → FreeGroup (Om U n v)) →* A d where
  toFun f := ⟨⟨fun x => ev a ha (f (res n x)) x, fun x => ev a ha (f (res n x))⁻¹ x,
      fun x => by simp only [ev_res]; rw [← mul_app, ← map_mul]; simp,
      fun x => by simp only [ev_res]; rw [← mul_app, ← map_mul]; simp⟩, by
    intro k x y
    change Pref k (ev a ha (f (res n x)) x) (ev a ha (f (res n y)) y) ↔ Pref k x y
    rcases le_total k n with hk | hk
    · have h1 := (ev_pref a ha (f (res n x)) x).mono hk
      have h2 := (ev_pref a ha (f (res n y)) y).mono hk
      exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩
    · constructor
      · intro h
        have h1 := ev_pref a ha (f (res n x)) x
        have h2 := ev_pref a ha (f (res n y)) y
        have h3 : res n x = res n y := res_eq.2 (h1.symm.trans ((h.mono hk).trans h2))
        rw [h3] at h
        exact (app_pref _).1 h
      · intro h
        rw [res_eq.2 (h.mono hk)]
        exact (app_pref _).2 h⟩
  map_one' := by ext1 x; change ev (U := U) a ha 1 x = x; rw [map_one]; rfl
  map_mul' f g := by
    ext1 x
    change ev a ha (f (res n x) * g (res n x)) x =
      ev a ha (f (res n (ev a ha (g (res n x)) x))) (ev a ha (g (res n x)) x)
    rw [ev_res, map_mul]; rfl

theorem EE_app (a : A d) (ha : a ∈ H n v) (f : Lv d n → FreeGroup (Om U n v)) (x : X d) :
    EE a ha f x = ev a ha (f (res n x)) x := rfl

theorem EE_res (a : A d) (ha : a ∈ H n v) (f : Lv d n → FreeGroup (Om U n v)) (x : X d) :
    Pref n (EE a ha f x) x := ev_pref _ _ _ _

/-- Conjugation by `u ∈ U` on families of words. -/
noncomputable def tw (u : U) (f : Lv d n → FreeGroup (Om U n v)) : Lv d n → FreeGroup (Om U n v) :=
  fun w => FreeGroup.map (sl u) (f ((tl v n (u : A d)).symm w))

theorem EE_tw (a : A d) (ha : a ∈ H n v) (u : U) (f : Lv d n → FreeGroup (Om U n v)) :
    EE a ha (tw u f) = u * EE a ha f * (u : A d)⁻¹ := by
  ext1 x
  rw [EE_app, tw, ev_sl, tl_symm_res]; rfl

theorem tw_mul (u : U) (f g : Lv d n → FreeGroup (Om U n v)) : tw u (f * g) = tw u f * tw u g := by
  funext w; simp [tw]

theorem tw_mem (u : U) {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ Col (col (U := U) (n := n) (v := v))) :
    tw u f ∈ Col (col (U := U) (n := n) (v := v)) := by
  intro w
  have h := hf ((tl v n (u : A d)).symm w)
  have h2 := Subgroup.mem_map_of_mem (FreeGroup.map (sl u)) h
  rw [MonoidHom.map_closure] at h2
  refine Subgroup.closure_mono ?_ h2
  rintro _ ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
  refine ⟨sl u ω, ?_, by simp⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
  rw [col_sl, hω, Equiv.apply_symm_apply]

end order
end BIWB7
