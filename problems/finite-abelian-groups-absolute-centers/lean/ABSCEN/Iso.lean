import ABSCEN.Core

/-! The absolute center of each concrete group, and the embeddings between them. -/

namespace ABSCEN

open SemidirectProduct

/-- An isomorphism carries absolute center to absolute center. -/
theorem map_absoluteCenter {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (absoluteCenter G).map e.toMonoidHom = absoluteCenter H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ α
    have h := hy ((e.trans α).trans e.symm)
    exact (MulEquiv.symm_apply_eq e).mp h
  · intro hx
    refine ⟨e.symm x, fun α => ?_, e.apply_symm_apply x⟩
    have h := hx ((e.symm.trans α).trans e)
    exact (MulEquiv.eq_symm_apply e).mpr h

theorem absoluteCenter_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nonempty (absoluteCenter G ≃* absoluteCenter H) :=
  ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr (map_absoluteCenter e))⟩

namespace Dat

variable {D : Dat} {c : D.I → ℕ}

instance nq (c : D.I → ℕ) (i : D.I) : NeZero (D.q i ^ c i) := ⟨pow_ne_zero _ (D.hq i).ne_zero⟩

/-- The model of the absolute center. -/
noncomputable def model (hc : ∀ i, c i ≤ D.a i) :
    Multiplicative (∀ i, ZMod (D.q i ^ c i)) →* HG (χc hc) :=
  (inr : D.A c →* HG (χc hc)).comp (MonoidHom.mk' (fun v => Multiplicative.ofAdd
    ((fun i => sc (D.q i ^ c i) (D.M c i) (D.q i ^ hh D.q D.a c i) (M_eq c i).dvd (v.toAdd i)),
      0)) (by
    intro v w
    apply Multiplicative.toAdd.injective
    exact Prod.ext (funext fun i => map_add _ _ _) (add_zero _).symm))

theorem model_injective (hc : ∀ i, c i ≤ D.a i) : Function.Injective (model hc) := by
  refine (injective_iff_map_eq_one _).mpr fun v hv => ?_
  apply Multiplicative.toAdd.injective
  funext i
  have h1 : sc (D.q i ^ c i) (D.M c i) (D.q i ^ hh D.q D.a c i) (M_eq c i).dvd (v.toAdd i) = 0 :=
    congrFun (congrArg (fun z : HG (χc hc) => z.right.toAdd.1) hv) i
  rw [sc_eq_zero, M_eq] at h1
  exact eq_zero_of_dvd_val (Nat.dvd_of_mul_dvd_mul_left (pow_pos (D.hq i).pos _) h1)

theorem model_range (hc : ∀ i, c i ≤ D.a i) :
    (model hc).range = absoluteCenter (HG (χc hc)) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine lower hc _ rfl fun i => ?_
    change D.q i ^ c i • sc (D.q i ^ c i) (D.M c i) (D.q i ^ hh D.q D.a c i) (M_eq c i).dvd
      (v.toAdd i) = 0
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  · intro hx
    obtain ⟨h1, h2, h3⟩ := upper hc x hx
    choose m hm using fun i => div_of_killed i _ (h3 i)
    refine ⟨Multiplicative.ofAdd fun i => (m i : ZMod (D.q i ^ c i)), ?_⟩
    rw [h1]
    refine congrArg (inr : D.A c →* HG (χc hc)) ?_
    apply Multiplicative.toAdd.injective
    refine Prod.ext (funext fun i => ?_) h2.symm
    change sc (D.q i ^ c i) (D.M c i) (D.q i ^ hh D.q D.a c i) (M_eq c i).dvd
      (m i : ZMod (D.q i ^ c i)) = x.right.toAdd.1 i
    rw [sc_natCast, ← hm, ZMod.natCast_zmod_val]

theorem center_iso (hc : ∀ i, c i ≤ D.a i) :
    Nonempty (Multiplicative (∀ i, ZMod (D.q i ^ c i)) ≃* absoluteCenter (HG (χc hc))) :=
  ⟨(MonoidHom.ofInjective (model_injective hc)).trans (MulEquiv.subgroupCongr (model_range hc))⟩

/-- The group of the full type. -/
abbrev Big (D : Dat) : Type := HG (χc (D := D) (c := D.a) fun _ => le_rfl)

theorem χc_j (hc : ∀ i, c i ≤ D.a i) (i : D.I) (x : D.A c) :
    χc (D := D) (c := D.a) (fun _ => le_rfl) i (j hc x) = χc hc i x := by
  rw [χc_self]; rfl

/-- Each `H_c` embeds in the big group. -/
theorem embed (hc : ∀ i, c i ≤ D.a i) :
    ∃ f : HG (χc hc) →* D.Big, Function.Injective f := by
  refine ⟨SemidirectProduct.map (MonoidHom.id _) (j hc) fun x => ?_, ?_⟩
  · apply MonoidHom.ext; intro v
    apply Multiplicative.toAdd.injective; funext i
    change (χc hc i x : D.E i) * v.toAdd i
      = (χc (D := D) (c := D.a) (fun _ => le_rfl) i (j hc x) : D.E i) * v.toAdd i
    rw [χc_j]
  · intro x y h
    have h1 := congrArg SemidirectProduct.left h
    have h2 := congrArg SemidirectProduct.right h
    exact SemidirectProduct.ext h1 (j_injective hc h2)

instance : Finite D.Big := Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- The elements acting trivially embed in the absolute center of the big group. -/
theorem ZA_embed : ∃ f : ZA (χc (D := D) (c := D.a) fun _ => le_rfl) →* absoluteCenter D.Big,
    Function.Injective f := by
  refine ⟨((inr : D.A D.a →* D.Big).comp (Subgroup.subtype _)).codRestrict _ fun x => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_ZA_iff _ _).mp x.2
    exact lower _ _ h1 h2
  · intro x y h
    exact Subtype.ext (inr_injective (congrArg Subtype.val h))

end Dat

end ABSCEN
