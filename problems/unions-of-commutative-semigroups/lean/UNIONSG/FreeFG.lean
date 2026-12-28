import UNIONSG.Defs

/-! # Step 4(4): a group acting freely with finitely many orbits on a "finitely generated" set
is finitely generated -/

namespace UNIONSG
universe u v

theorem fg_of_free {G : Type u} [Group G] {L : Type v} [MulAction G L]
    (free : ∀ (g : G) (z : L), g • z = z → g = 1) [Finite (MulAction.orbitRel.Quotient G L)]
    {ι : Type*} [Finite ι] (step : ι → L → Option L)
    (hstep : ∀ i (g : G) z w, step i z = some w → step i (g • z) = some (g • w)) (b : L)
    (hreach : ∀ P : L → Prop, P b → (∀ i z w, P z → step i z = some w → P w) → ∀ z, P z) :
    Group.FG G := by
  classical
  let O := MulAction.orbitRel.Quotient G L
  let cls : L → O := fun z => Quotient.mk _ z
  let out : O → L := Quotient.out
  have hcls : ∀ (g : G) z, cls (g • z) = cls z := fun g z => Quotient.sound ⟨g, rfl⟩
  have hout : ∀ z, ∃ g : G, g • out (cls z) = z := by
    intro z
    have h : (MulAction.orbitRel G L) z (out (cls z)) :=
      Quotient.exact (Quotient.out_eq (cls z)).symm
    exact h
  choose γ hγ using hout
  have cancel : ∀ (g h : G) (z : L), g • z = h • z → g = h := by
    intro g h z hz
    have := free (h⁻¹ * g) z (by rw [mul_smul, hz, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  let gen : ι × O → G := fun p => match step p.1 (out p.2) with
    | some w => γ w
    | none => 1
  let S : Set G := insert (γ b) (Set.range gen)
  refine Group.fg_iff.2 ⟨S, ?_, (Set.finite_range gen).insert _⟩
  have hall := hreach (fun z => ∃ h ∈ Subgroup.closure S, h • out (cls z) = z)
    ⟨γ b, Subgroup.subset_closure (Set.mem_insert _ _), hγ b⟩ (by
      rintro i z w ⟨h, hh, hz⟩ hs
      have h1 := hstep i h⁻¹ z w hs
      have h2 : h⁻¹ • z = out (cls z) := by rw [inv_smul_eq_iff, hz]
      rw [h2] at h1
      have h3 : γ (h⁻¹ • w) ∈ Subgroup.closure S := by
        refine Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨(i, cls z), ?_⟩)
        simp only [gen, h1]
      refine ⟨h * γ (h⁻¹ • w), mul_mem hh h3, ?_⟩
      have h4 := hγ (h⁻¹ • w)
      rw [hcls] at h4
      rw [mul_smul, h4, smul_inv_smul])
  rw [eq_top_iff]
  intro g _
  obtain ⟨h, hh, hz⟩ := hall (g • b)
  rw [hcls] at hz
  have h1 : h = g * γ b := cancel _ _ (out (cls b)) (by rw [hz, mul_smul, hγ])
  have h2 : g = h * (γ b)⁻¹ := by rw [h1]; group
  rw [h2]
  exact mul_mem hh (inv_mem (Subgroup.subset_closure (Set.mem_insert _ _)))

/-- A subgroup of finite index still has finitely many orbits. -/
theorem finite_orbits_sub {G : Type u} [Group G] {L : Type v} [MulAction G L]
    [Finite (MulAction.orbitRel.Quotient G L)] (K : Subgroup G) [K.FiniteIndex] :
    Finite (MulAction.orbitRel.Quotient K L) := by
  let f : (G ⧸ K) × MulAction.orbitRel.Quotient G L → MulAction.orbitRel.Quotient K L :=
    fun p => Quotient.mk _ ((Quotient.out p.1)⁻¹ • Quotient.out p.2)
  refine Finite.of_surjective f fun o => ?_
  induction o using Quotient.inductionOn with
  | _ z =>
  have h : (MulAction.orbitRel G L) z (Quotient.out (Quotient.mk (MulAction.orbitRel G L) z)) :=
    Quotient.exact (Quotient.out_eq _).symm
  obtain ⟨g, hg⟩ := h
  refine ⟨(((g⁻¹ : G) : G ⧸ K), Quotient.mk _ z), ?_⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g⁻¹
  refine Quotient.sound ⟨k⁻¹, ?_⟩
  change ((k⁻¹ : K) : G) • z = (Quotient.out ((g⁻¹ : G) : G ⧸ K))⁻¹ •
    Quotient.out (Quotient.mk (MulAction.orbitRel G L) z)
  rw [hk]
  have hg' : g • Quotient.out (Quotient.mk (MulAction.orbitRel G L) z) = z := hg
  rw [mul_inv_rev, inv_inv, mul_smul, hg']
  rfl

end UNIONSG
