import UNIONSG.ThmOne

/-! # Theorem 1, assembled -/

namespace UNIONSG
universe u

theorem fp_of_isEmpty (S : Type u) [Semigroup S] [IsEmpty S] : IsFinitelyPresented S := by
  refine ⟨0, ∅, ⟨?_⟩⟩
  have : IsEmpty (conGen fun a b : FreeSemigroup (Fin 0) => (a, b) ∈ (∅ : Finset _)).Quotient :=
    ⟨fun x => Quotient.inductionOn x fun w => w.1.elim0⟩
  exact { Equiv.equivOfIsEmpty _ _ with map_mul' := fun a => isEmptyElim a }

theorem fp_of_union (S : Type u) [Semigroup S] [Nonempty S] (h : IsFiniteUnion S) :
    IsFinitelyPresented S := by
  classical
  obtain ⟨n, A, hfg, hcomm, hcov⟩ := h
  choose F hF using hfg
  let X : Finset S := Finset.univ.biUnion F
  obtain ⟨m, x, hx⟩ : ∃ (m : ℕ) (x : Fin m → S), ∀ i, ∀ s ∈ F i, ∃ j, x j = s :=
    ⟨X.card, fun j => X.equivFin.symm j, fun i s hs =>
      ⟨X.equivFin ⟨s, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hs⟩⟩, by simp⟩⟩
  let φ : FreeSemigroup (Fin m) →ₙ* S := FreeSemigroup.lift x
  have hφx : ∀ j, φ (FreeSemigroup.of j) = x j := fun j => FreeSemigroup.lift_of x j
  have hφ : Function.Surjective φ := by
    intro s
    obtain ⟨i, hi⟩ := hcov s
    rw [← hF i] at hi
    induction hi using Subsemigroup.closure_induction with
    | mem s hs =>
      obtain ⟨j, rfl⟩ := hx i s hs
      exact ⟨_, hφx j⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ⟨u * v, map_mul φ _ _⟩
  refine fp_of_ker φ hφ (conFG_of_withOne φ ?_)
  let l : Fin m → WithOne (FreeSemigroup (Fin m)) := fun j => (FreeSemigroup.of j : FreeSemigroup _)
  have hl : ∀ j, WithOne.mapMulHom φ (l j) = (x j : WithOne S) := fun j =>
    congrArg (fun s : S => (s : WithOne S)) (hφx j)
  let Y : Fin n → Finset (Fin m) := fun i => Finset.univ.filter fun j => x j ∈ F i
  let r : Finset (WithOne (FreeSemigroup (Fin m)) × WithOne (FreeSemigroup (Fin m))) :=
    Finset.univ.biUnion fun i => (Y i ×ˢ Y i).image fun p => (l p.1 * l p.2, l p.2 * l p.1)
  let c := conGen fun a b => (a, b) ∈ r
  have hFA : ∀ i, ∀ s ∈ F i, s ∈ A i := fun i s hs => hF i ▸ Subsemigroup.subset_closure hs
  have hc : c ≤ Con.ker (WithOne.mapMulHom φ) := by
    refine Con.conGen_le.2 fun a b hab => ?_
    obtain ⟨i, -, hab⟩ := Finset.mem_biUnion.1 hab
    obtain ⟨⟨j, k⟩, hjk, he⟩ := Finset.mem_image.1 hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hj, hk⟩ := Finset.mem_product.1 hjk
    have h1 := hcomm i _ (hFA i _ (Finset.mem_filter.1 hj).2) _ (hFA i _ (Finset.mem_filter.1 hk).2)
    change WithOne.mapMulHom φ (l j * l k) = WithOne.mapMulHom φ (l k * l j)
    rw [map_mul, map_mul, hl, hl]
    exact congrArg (fun s : S => (s : WithOne S)) h1
  let π : c.Quotient →* WithOne S := c.lift (WithOne.mapMulHom φ) hc
  have hπ : ∀ w, π (c.mk' w) = WithOne.mapMulHom φ w := fun w => Con.lift_mk' hc w
  have hcomp : π.comp c.mk' = WithOne.mapMulHom φ := MonoidHom.ext hπ
  let B : Fin n → Submonoid c.Quotient := fun i =>
    Submonoid.closure (((Y i).image fun j => c.mk' (l j) : Finset _) : Set c.Quotient)
  have hB : ∀ i, ∀ a ∈ B i, ∀ b ∈ B i, a * b = b * a := by
    intro i
    refine closure_comm ?_
    intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    rw [← map_mul, ← map_mul]
    exact (Con.eq c).2 (ConGen.Rel.of _ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_image.2 ⟨(j, k), Finset.mem_product.2 ⟨hj, hk⟩, rfl⟩⟩))
  have hker : ConFG (Con.ker π) := by
    let _ : ∀ i, CommMonoid (B i) := fun i =>
      { (B i).toMonoid with mul_comm := fun a b => Subtype.ext (hB i a a.2 b b.2) }
    have : ∀ i, Monoid.FG (B i) := fun i => (Monoid.fg_iff_submonoid_fg (B i)).2 ⟨_, rfl⟩
    refine ker_fg π (fun i => B i) (fun i => (B i).subtype)
      (Finset.univ.image fun j => c.mk' (l j)) ?_ ?_
    · rw [eq_top_iff]
      intro w hw
      clear hw
      obtain ⟨w, rfl⟩ := Con.mk'_surjective w
      induction w with
      | one => rw [map_one]; exact one_mem _
      | coe w =>
        induction w using FreeSemigroup.recOnMul with
        | ih1 j => exact Submonoid.subset_closure (Finset.mem_coe.2
            (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
        | ih2 j w h1 h2 =>
          rw [WithOne.coe_mul, map_mul]; exact mul_mem h1 h2
    · intro w
      generalize π w = s
      induction s with
      | one =>
        obtain ⟨i, -⟩ := hcov (Classical.arbitrary S)
        exact ⟨i, 1, by rw [map_one, map_one]⟩
      | coe s =>
        obtain ⟨i, hi⟩ := hcov s
        refine ⟨i, ?_⟩
        rw [← hF i] at hi
        induction hi using Subsemigroup.closure_induction with
        | mem s hs =>
          obtain ⟨j, rfl⟩ := hx i s hs
          exact ⟨⟨c.mk' (l j), Submonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_image.2
            ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, rfl⟩))⟩, (hπ _).trans (hl j)⟩
        | mul a b _ _ ha hb =>
          obtain ⟨u, hu⟩ := ha
          obtain ⟨v, hv⟩ := hb
          exact ⟨u * v, by rw [map_mul, map_mul, hu, hv, WithOne.coe_mul]⟩
  have := conFG_comp c.mk' Con.mk'_surjective π
    ⟨r, by rw [Con.mk'_ker]⟩ hker
  rwa [hcomp] at this

/-- **Theorem 1.** -/
theorem theorem1 : Theorem1.{u} := by
  intro S _ h
  rcases isEmpty_or_nonempty S with hS | hS
  · exact fp_of_isEmpty S
  · exact fp_of_union S h

end UNIONSG
