import ABSCEN.Iso
import ABSCEN.Flex
import ABSCEN.Types

/-! The final theorem. -/

namespace ABSCEN

open Dat

/-- Every subgroup of the big group has its absolute center inside that of the big group. -/
theorem center_sub (D : Dat) (T : Subgroup D.Big) :
    ∃ f : absoluteCenter T →* absoluteCenter D.Big, Function.Injective f := by
  have hself : χc (D := D) (c := D.a) (fun _ => le_rfl) = D.χ := funext χc_self
  obtain ⟨f, hf⟩ := bound (χ := χc (D := D) (c := D.a) fun _ => le_rfl) D.P.p D.P.hpinj D.P.hp2
    (hA fun _ => le_rfl) (by rw [hself]; exact flexD) T
  obtain ⟨g, hg⟩ := ZA_embed (D := D)
  exact ⟨g.comp f, hg.comp hf⟩

theorem completely_realisable : Statement := by
  intro G _ _
  obtain ⟨n, q, a, hq, ⟨e⟩⟩ := group_type (Additive G)
  obtain ⟨D, rfl, rfl, rfl⟩ := exists_dat n q a hq
  obtain ⟨i1⟩ := center_iso (D := D) (c := D.a) fun _ => le_rfl
  let e' : G ≃* absoluteCenter D.Big := (AddEquiv.toMultiplicativeRight e).trans i1
  refine ⟨D.Big, inferInstance, inferInstance, ⟨e'⟩, fun G₁ => ?_, fun H₁ => ?_⟩
  · let f : Additive G₁ →+ ∀ i, ZMod (D.q i ^ D.a i) :=
      e.toAddMonoidHom.comp (MonoidHom.toAdditive G₁.subtype)
    have hf : Function.Injective f := e.injective.comp Subtype.val_injective
    obtain ⟨c, hc, ⟨e₁⟩⟩ := subgroup_type D.q D.a D.hq (Additive G₁) f hf
    obtain ⟨i2⟩ := center_iso hc
    obtain ⟨g, hg⟩ := embed hc
    obtain ⟨i3⟩ := absoluteCenter_congr (MonoidHom.ofInjective hg)
    exact ⟨g.range, ⟨((AddEquiv.toMultiplicativeRight e₁).trans i2).trans i3⟩⟩
  · obtain ⟨f, hf⟩ := center_sub D H₁
    let g : absoluteCenter H₁ →* G := e'.symm.toMonoidHom.comp f
    have hg : Function.Injective g := e'.symm.injective.comp hf
    exact ⟨g.range, ⟨MonoidHom.ofInjective hg⟩⟩

end ABSCEN

#print axioms ABSCEN.completely_realisable
