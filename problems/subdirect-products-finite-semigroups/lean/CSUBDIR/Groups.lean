import CSUBDIR.Basic

/-! Left and right groups. -/
namespace CSUBDIR
universe v
variable {S : Type v} [Semigroup S]

theorem isLeftGroup_of_idem (e : S) (he : e * e = e) (h1 : ∀ s : S, s * e = s)
    (h2 : ∀ f : S, f * f = f → ∀ s, s * f = s) (h3 : ∀ s, ∃ w, e * s * w = e) :
    IsLeftGroup S := by
  let L := {f : S // f * f = f}
  let H := {h : S // e * h = h}
  let iL : Semigroup L := { mul := fun f _ => f, mul_assoc := fun _ _ _ => rfl }
  let mH : Mul H := ⟨fun a b => ⟨a.1 * b.1, by rw [← mul_assoc, a.2]⟩⟩
  have hmul : ∀ a b : H, (a * b).1 = a.1 * b.1 := fun _ _ => rfl
  have hinv : ∀ a : H, ∃ b : H, (a.1 * b.1) = e := by
    intro a
    obtain ⟨w, hw⟩ := h3 a.1
    refine ⟨⟨e * w, by rw [← mul_assoc, he]⟩, ?_⟩
    change a.1 * (e * w) = e
    rw [← mul_assoc, h1]
    rwa [a.2] at hw
  let oH : One H := ⟨⟨e, he⟩⟩
  choose inv hinv using hinv
  let vH : Inv H := ⟨inv⟩
  let gH : Group H := Group.ofRightAxioms
    (fun a b c => Subtype.ext (mul_assoc _ _ _)) (fun a => Subtype.ext (h1 _))
    (fun a => Subtype.ext (hinv a))
  have hcancel : ∀ a : H, (a.1 * (a⁻¹).1) = e := fun a => congrArg Subtype.val (mul_inv_cancel a)
  have hcancel' : ∀ a : H, ((a⁻¹).1 * a.1) = e := fun a => congrArg Subtype.val (inv_mul_cancel a)
  let F : L × H →ₙ* S :=
    { toFun := fun p => p.1.1 * p.2.1
      map_mul' := by
        rintro ⟨f, h⟩ ⟨g, k⟩
        change f.1 * (h.1 * k.1) = f.1 * h.1 * (g.1 * k.1)
        rw [← mul_assoc (f.1 * h.1), h2 g.1 g.2, mul_assoc] }
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨f, h⟩ ⟨g, k⟩ hh
      replace hh : f.1 * h.1 = g.1 * k.1 := hh
      have hk : h = k := by
        have := congrArg (e * ·) hh
        simp only [← mul_assoc, h2 _ f.2, h2 _ g.2] at this
        exact Subtype.ext (by rwa [h.2, k.2] at this)
      subst hk
      have := congrArg (· * (h⁻¹).1) hh
      simp only [mul_assoc, hcancel, h1] at this
      exact Prod.ext (Subtype.ext this) rfl
    · intro s
      let h : H := ⟨e * s, by rw [← mul_assoc, he]⟩
      have hes : (h⁻¹).1 * s = e := by
        calc (h⁻¹).1 * s = (h⁻¹).1 * e * s := by rw [h1]
          _ = (h⁻¹).1 * h.1 := by rw [mul_assoc]
          _ = e := hcancel' h
      refine ⟨(⟨s * (h⁻¹).1, ?_⟩, h), ?_⟩
      · calc s * (h⁻¹).1 * (s * (h⁻¹).1) = s * ((h⁻¹).1 * s) * (h⁻¹).1 := by
              simp only [mul_assoc]
          _ = s * (h⁻¹).1 := by rw [hes, h1]
      · change s * (h⁻¹).1 * h.1 = s
        rw [mul_assoc, hcancel', h1]
  exact ⟨L, H, iL, gH, fun _ _ => rfl, ⟨(MulEquiv.ofBijective F hF).symm⟩⟩

/-- A finite simple semigroup with one column is a left group. -/
theorem isLeftGroup_of_simple [Finite S] (hS : Simple S) (e : S) (he : e * e = e)
    (h : ∀ s : S, ∃ w, s = w * e) : IsLeftGroup S := by
  have h1 : ∀ s : S, s * e = s := by
    intro s; obtain ⟨w, hw⟩ := h s; rw [hw, mul_assoc, he]
  refine isLeftGroup_of_idem e he h1 ?_ (fun s => hS.right e s)
  intro f hf s
  obtain ⟨w, hw⟩ := hS.left e f
  have : e = w * f := by rw [← hw, mul_assoc, h1]
  calc s * f = s * e * f := by rw [h1]
    _ = s * (w * f * f) := by rw [this, mul_assoc]
    _ = s * e := by rw [mul_assoc, hf, ← this]
    _ = s := h1 s

theorem isRightGroup_of_op (h : IsLeftGroup Sᵐᵒᵖ) : IsRightGroup S := by
  obtain ⟨L, H, _, _, hL, ⟨f⟩⟩ := h
  refine ⟨Lᵐᵒᵖ, Hᵐᵒᵖ, inferInstance, inferInstance, fun a b => ?_, ⟨?_⟩⟩
  · exact MulOpposite.unop_injective (hL _ _)
  · exact
      { toFun := fun s => (MulOpposite.op (f (MulOpposite.op s)).1,
          MulOpposite.op (f (MulOpposite.op s)).2)
        invFun := fun p => (f.symm (p.1.unop, p.2.unop)).unop
        left_inv := fun s => by simp
        right_inv := fun p => by simp
        map_mul' := fun a b => by simp }

theorem isRightGroup_of_simple [Finite S] (hS : Simple S) (e : S) (he : e * e = e)
    (h : ∀ s : S, ∃ w, s = e * w) : IsRightGroup S := by
  have : Finite Sᵐᵒᵖ := Finite.of_equiv S MulOpposite.opEquiv
  refine isRightGroup_of_op (isLeftGroup_of_simple hS.op (MulOpposite.op e) ?_ ?_)
  · rw [← MulOpposite.op_mul, he]
  · intro s
    obtain ⟨w, hw⟩ := h s.unop
    exact ⟨MulOpposite.op w, MulOpposite.unop_injective (by simpa using hw)⟩

theorem IsLeftGroup.mul_idem (h : IsLeftGroup S) (g : S) (hg : g * g = g) (s : S) :
    s * g = s := by
  obtain ⟨L, H, _, _, hL, ⟨f⟩⟩ := h
  apply f.injective
  have h1 : (f g).2 = 1 := by
    have : f g * f g = f g := by rw [← map_mul, hg]
    simpa using congrArg Prod.snd this
  rw [map_mul]; exact Prod.ext (hL _ _) (by simp [h1])

theorem IsRightGroup.idem_mul (h : IsRightGroup S) (g : S) (hg : g * g = g) (s : S) :
    g * s = s := by
  obtain ⟨L, H, _, _, hL, ⟨f⟩⟩ := h
  apply f.injective
  have h1 : (f g).2 = 1 := by
    have : f g * f g = f g := by rw [← map_mul, hg]
    simpa using congrArg Prod.snd this
  rw [map_mul]; exact Prod.ext (hL _ _) (by simp [h1])

end CSUBDIR
