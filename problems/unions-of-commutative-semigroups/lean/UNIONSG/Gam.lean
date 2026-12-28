import UNIONSG.Stab
import UNIONSG.FreeFG
import UNIONSG.GroupRF

/-! # Step 4: the group acting on the right of an L-set -/

namespace UNIONSG
universe u

/-- What is used about a (nonempty) L-set `L`. -/
structure IsL {W : Type u} [Monoid W] (L : Set W) : Prop where
  ne : L.Nonempty
  left : ∀ z ∈ L, ∀ z' ∈ L, ∃ s, z' = s * z
  back : ∀ z ∈ L, ∀ t, z * t ∈ L → ∃ t', z * t * t' = z
  right : ∀ z ∈ L, ∀ z' ∈ L, ∀ t, z * t ∈ L → z' * t ∈ L

section
variable {W : Type u} [Monoid W] {L : Set W}

theorem IsL.back_all (hL : IsL L) {z t : W} (hz : z ∈ L) (h : z * t ∈ L) :
    ∃ t', ∀ z' ∈ L, z' * t * t' = z' := by
  obtain ⟨t', ht'⟩ := hL.back z hz t h
  refine ⟨t', fun z' hz' => ?_⟩
  obtain ⟨s, rfl⟩ := hL.left z hz z' hz'
  rw [mul_assoc, mul_assoc, ← mul_assoc z, ht']

/-- The group of permutations of `L` given by right multiplications. -/
def Gam (hL : IsL L) : Subgroup (Equiv.Perm L) where
  carrier := {g | ∃ t, ∀ z : L, (g z : W) = z * t}
  one_mem' := ⟨1, fun z => (mul_one _).symm⟩
  mul_mem' := by
    rintro g h ⟨t, ht⟩ ⟨t', ht'⟩
    refine ⟨t' * t, fun z => ?_⟩
    change (g (h z) : W) = _
    rw [ht, ht', mul_assoc]
  inv_mem' := by
    rintro g ⟨t, ht⟩
    obtain ⟨b, hb⟩ := hL.ne
    obtain ⟨t', ht'⟩ := hL.back_all hb (t := t) (ht ⟨b, hb⟩ ▸ (g ⟨b, hb⟩).2)
    refine ⟨t', fun z => ?_⟩
    have h1 := ht (g⁻¹ z)
    rw [show g (g⁻¹ z) = z from g.apply_symm_apply z] at h1
    rw [h1, ht' _ (g⁻¹ z).2]

theorem Gam.exists_of_mul (hL : IsL L) {z t : W} (hz : z ∈ L) (h : z * t ∈ L) :
    ∃ g : Gam hL, ∀ z : L, ((g • z : L) : W) = z * t := by
  obtain ⟨t', ht'⟩ := hL.back_all hz h
  have h1 : ∀ z' ∈ L, z' * t ∈ L := fun z' hz' => hL.right z hz z' hz' t h
  have h2 : ∀ z' ∈ L, z' * t' ∈ L := fun z' hz' =>
    hL.right _ h z' hz' t' (by rw [ht' z hz]; exact hz)
  obtain ⟨t'', ht''⟩ := hL.back_all hz (h2 z hz)
  have h3 : ∀ z' ∈ L, z' * t' * t = z' := by
    intro z' hz'
    have e1 := ht' (z' * t') (h2 z' hz')
    have e2 := ht'' (z' * t' * t) (h1 _ (h2 z' hz'))
    rw [e1, ht'' z' hz'] at e2
    exact e2.symm
  exact ⟨⟨{ toFun := fun z' => ⟨z' * t, h1 _ z'.2⟩
            invFun := fun z' => ⟨z' * t', h2 _ z'.2⟩
            left_inv := fun z' => Subtype.ext (ht' _ z'.2)
            right_inv := fun z' => Subtype.ext (h3 _ z'.2) }, t, fun z' => rfl⟩, fun z' => rfl⟩

theorem Gam.spec (hL : IsL L) (g : Gam hL) : ∃ t, ∀ z : L, ((g • z : L) : W) = z * t := g.2

theorem Gam.free (hL : IsL L) (g : Gam hL) (z : L) (h : g • z = z) : g = 1 := by
  obtain ⟨t, ht⟩ := Gam.spec hL g
  apply Subtype.ext
  ext z'
  change ((g • z' : L) : W) = z'
  obtain ⟨s, hs⟩ := hL.left z z.2 z' z'.2
  rw [ht, hs, mul_assoc, ← ht, h]

theorem Gam.comm (hL : IsL L) (g : Gam hL) (z : L) (s : W) (h : s * z ∈ L) :
    s * (g • z : L) = ((g • ⟨s * z, h⟩ : L) : W) := by
  obtain ⟨t, ht⟩ := Gam.spec hL g
  rw [ht, ht, mul_assoc]

/-- Finitely many orbits. -/
theorem Gam.finite_orbits (hL : IsL L) (hW : Covered W) :
    Finite (MulAction.orbitRel.Quotient (Gam hL) L) := by
  obtain ⟨r, -, hr, hd⟩ := hW.rel
  obtain ⟨F, hF, hF'⟩ := wqo_basis hr L
  refine Finite.of_surjective (fun e : F => Quotient.mk _ (⟨e, hF e e.2⟩ : L)) fun o => ?_
  induction o using Quotient.inductionOn with
  | _ z =>
  obtain ⟨e, he, hez⟩ := hF' z z.2
  obtain ⟨d, -, hd⟩ := hd _ _ hez
  obtain ⟨g, hg⟩ := Gam.exists_of_mul hL (hF e he) (t := d) (hd ▸ z.2)
  refine ⟨⟨e, he⟩, Quotient.sound ⟨g⁻¹, ?_⟩⟩
  change g⁻¹ • z = _
  rw [inv_smul_eq_iff]
  exact Subtype.ext (hd.trans (hg ⟨e, hF e he⟩).symm)

/-- `Gam` is finitely generated. -/
theorem Gam.fg (hL : IsL L) (hW : Covered W) (X : Finset W)
    (hX : Submonoid.closure (X : Set W) = ⊤)
    (hML : ∀ b ∈ L, ∀ s s', s * (s' * b) ∈ L → s' * b ∈ L) : Group.FG (Gam hL) := by
  classical
  obtain ⟨b, hb⟩ := hL.ne
  have := Gam.finite_orbits hL hW
  refine fg_of_free (Gam.free hL)
    (fun (x : X) (z : L) => if h : (x : W) * z ∈ L then some ⟨x * z, h⟩ else none) ?_ ⟨b, hb⟩ ?_
  · intro x g z w h
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    have h2 := Gam.comm hL g z x h1
    have h3 : (x : W) * (g • z : L) ∈ L := h2 ▸ Subtype.coe_prop _
    rw [dite_eq_left h3]
    exact congrArg some (Subtype.ext h2)
  · intro P hPb hP
    have key : ∀ s, ∀ h : s * b ∈ L, P ⟨s * b, h⟩ := by
      intro s
      have hs : s ∈ Submonoid.closure (X : Set W) := hX ▸ Submonoid.mem_top s
      induction hs using Submonoid.closure_induction_left with
      | one =>
        intro h
        have : (⟨1 * b, h⟩ : L) = ⟨b, hb⟩ := Subtype.ext (one_mul b)
        rw [this]; exact hPb
      | mul_left x hx y _ ih =>
        intro h
        have h1 : x * (y * b) ∈ L := by rwa [← mul_assoc]
        have h2 := hML b hb _ _ h1
        refine hP ⟨x, hx⟩ ⟨y * b, h2⟩ _ (ih h2) ?_
        rw [dite_eq_left (show ((⟨x, hx⟩ : X) : W) * ((⟨y * b, h2⟩ : L) : W) ∈ L from h1)]
        exact congrArg some (Subtype.ext (mul_assoc _ _ _).symm)
    intro z
    obtain ⟨s, hs⟩ := hL.left b hb z z.2
    have := key s (hs ▸ z.2)
    have e : (⟨s * b, hs ▸ z.2⟩ : L) = z := Subtype.ext hs.symm
    rwa [e] at this

/-- A finite-index subgroup of `Gam` that does not move `x` to `y`. -/
theorem Gam.sep (hL : IsL L) (hW : Covered W) (hfg : Group.FG (Gam hL)) (x y : L) (hxy : x ≠ y) :
    ∃ K : Subgroup (Gam hL), K.FiniteIndex ∧ ∀ k ∈ K, k • x ≠ y := by
  by_cases h : ∃ g : Gam hL, g • x = y
  · obtain ⟨g, rfl⟩ := h
    have hg : g ≠ 1 := by
      rintro rfl; exact hxy (one_smul _ _).symm
    obtain ⟨n, A, -, hcomm, hcov⟩ := hW
    obtain ⟨K, hK, hgK⟩ := group_rf
      (P := fun i : Fin n => {g : Gam hL | ∃ t ∈ A i, ∀ z : L, ((g • z : L) : W) = z * t}) (by
        rintro i a ⟨t, ht, hat⟩ b ⟨t', ht', hbt⟩
        apply Subtype.ext
        ext z
        change ((a • b • z : L) : W) = ((b • a • z : L) : W)
        rw [hat, hbt, hbt, hat, mul_assoc, mul_assoc, hcomm i t ht t' ht'])
      (by
        intro a
        obtain ⟨t, ht⟩ := Gam.spec hL a
        obtain ⟨i, hi⟩ := hcov t
        exact ⟨i, t, hi, ht⟩) g hg
    refine ⟨K, hK, fun k hk he => hgK ?_⟩
    have h1 := Gam.free hL (g⁻¹ * k) x (by rw [mul_smul, he, inv_smul_smul])
    rwa [inv_mul_eq_one.1 h1]
  · exact ⟨⊤, inferInstance, fun k _ hk => h ⟨k, hk⟩⟩

end
end UNIONSG
