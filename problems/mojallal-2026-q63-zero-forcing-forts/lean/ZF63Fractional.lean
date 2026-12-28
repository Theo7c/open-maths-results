/- Z*(H) = Z(H) = 3. -/
import ZF63Graph

namespace ZF63

/-! ### Z*(H) = Z(H) = 3 -/

def packF : List (VSet 43 × Nat) := packing.map fun p => (fun v => p.1.testBit v.val, p.2)

def fortChk (m : Nat) : Bool :=
  (List.finRange 43).any (fun v => m.testBit v.val) &&
  (List.finRange 43).all fun v => m.testBit v.val ||
    (nb v).countP (fun u => m.testBit u.val) != 1

theorem fortChk_sound (m : Nat) (h : fortChk m = true) :
    IsFort H (fun v => m.testBit v.val) := by
  rw [fortChk, Bool.and_eq_true] at h
  constructor
  · obtain ⟨v, _, hv⟩ := List.any_eq_true.1 h.1
    exact ⟨v, hv⟩
  · intro v hv
    have := List.all_eq_true.1 h.2 v (List.mem_finRange v)
    have hv : m.testBit v.val = false := hv
    rw [hv, Bool.false_or, bne_iff_ne] at this
    rwa [card_nb]

theorem packing_forts : packing.all (fun p => fortChk p.1) = true := by decide +kernel
theorem packing_total : packTotal packF = 3 * 5048 := by decide +kernel
theorem packing_load : ∀ v, packLoad packF v ≤ 5048 := by decide +kernel

section
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K]

theorem three_le (w : Fin 43 → K) (hw : IsFracCover H w) : 3 ≤ vsum w := by
  have hP : ∀ p ∈ packF, IsFort H p.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact fortChk_sound _ (List.all_eq_true.1 packing_forts q hq)
  have := weak_duality H w hw packF hP 5048 packing_load
  rw [packing_total] at this
  grind

theorem zstar_H : IsZStar K H 3 := by
  refine ⟨⟨_, cover_of_zeroForcing H S3 S3_zeroForcing, ?_⟩, three_le⟩
  rw [vsum, lsum_indicator]
  have : (List.finRange 43).countP S3 = 3 := S3_card
  rw [this]; grind
end

theorem z_H : IsZ H 3 := by
  refine ⟨⟨S3, S3_zeroForcing, S3_card⟩, ?_⟩
  intro S hS
  have := three_le (K := Rat) _ (cover_of_zeroForcing H S hS)
  rw [vsum, lsum_indicator] at this
  exact Rat.natCast_le_natCast.1 this

end ZF63
