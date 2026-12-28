import UNIONSG.KerFG

/-! # Theorem 1: finite unions of f.g. commutative semigroups are finitely presented -/

namespace UNIONSG
universe u v w

theorem closure_comm {M : Type u} [Monoid M] {s : Set M} (h : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) :
    ∀ x ∈ Submonoid.closure s, ∀ y ∈ Submonoid.closure s, x * y = y * x := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submonoid.closure s, x * y = y * x := by
    intro x hx y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact h x hx y hy
    | one => rw [mul_one, one_mul]
    | mul a b _ _ ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  intro x hx y hy
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact h1 x hx y hy
  | one => rw [mul_one, one_mul]
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem conFG_comp {F : Type u} {M : Type v} {W : Type w} [Monoid F] [Monoid M] [Monoid W]
    (q : F →* M) (hq : Function.Surjective q) (π : M →* W) (h1 : ConFG (Con.ker q))
    (h2 : ConFG (Con.ker π)) : ConFG (Con.ker (π.comp q)) := by
  classical
  obtain ⟨r1, h1⟩ := h1
  obtain ⟨r2, h2⟩ := h2
  let σ := Function.surjInv hq
  have hσ : ∀ x, q (σ x) = x := Function.surjInv_eq hq
  have h1' : ∀ p ∈ r1, q p.1 = q p.2 := fun p hp =>
    (show Con.ker q p.1 p.2 from h1 ▸ ConGen.Rel.of _ _ hp)
  have h2' : ∀ p ∈ r2, π p.1 = π p.2 := fun p hp =>
    (show Con.ker π p.1 p.2 from h2 ▸ ConGen.Rel.of _ _ hp)
  refine ⟨r1 ∪ r2.image fun p => (σ p.1, σ p.2), le_antisymm (Con.conGen_le.2 ?_) ?_⟩
  · intro a b hab
    change π (q a) = π (q b)
    rcases Finset.mem_union.1 hab with hab | hab
    · exact congrArg π (h1' _ hab)
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.1 hab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [hσ, hσ]; exact h2' p hp
  · have a1 : Con.ker q ≤ conGen fun a b => (a, b) ∈ r1 ∪ r2.image fun p => (σ p.1, σ p.2) := by
      rw [← h1]; exact Con.conGen_mono fun x y h => Finset.mem_union_left _ h
    have a2 : ∀ p ∈ r2, (conGen fun a b => (a, b) ∈ r1 ∪ r2.image fun p => (σ p.1, σ p.2))
        (σ p.1) (σ p.2) := fun p hp =>
      ConGen.Rel.of _ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
    generalize (conGen fun a b => (a, b) ∈ r1 ∪ r2.image fun p => (σ p.1, σ p.2)) = c at a1 a2
    have a3 : Con.ker π ≤ Con.mapOfSurjective q a1 hq := by
      rw [← h2]
      exact Con.conGen_le.2 fun a b hab => ⟨σ a, σ b, a2 _ hab, hσ a, hσ b⟩
    intro u v huv
    obtain ⟨a, b, hab, ha, hb⟩ := a3 (show Con.ker π (q u) (q v) from huv)
    exact c.trans (a1 (show q u = q a from ha.symm)) (c.trans hab (a1 (show q b = q v from hb)))

/-- Adjoin a one to a congruence on a semigroup. -/
def conOne {F : Type u} [Semigroup F] (c : Con F) : Con (WithOne F) where
  r x y := (x = 1 ∧ y = 1) ∨ ∃ a b : F, x = a ∧ y = b ∧ c a b
  iseqv := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · induction x with
      | one => exact Or.inl ⟨rfl, rfl⟩
      | coe a => exact Or.inr ⟨a, a, rfl, rfl, c.refl a⟩
    · rintro x y (⟨h1, h2⟩ | ⟨a, b, h1, h2, h⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨b, a, h2, h1, c.symm h⟩
    · rintro x y z (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩) (⟨h1, rfl⟩ | ⟨a', b', h1, rfl, h'⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd h1.symm WithOne.coe_ne_one
      · exact absurd h1 WithOne.coe_ne_one
      · obtain rfl := WithOne.coe_injective h1
        exact Or.inr ⟨a, b', rfl, rfl, c.trans h h'⟩
  mul' := by
    rintro x y z t (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩) (⟨rfl, rfl⟩ | ⟨a', b', rfl, rfl, h'⟩)
    · exact Or.inl ⟨one_mul _, one_mul _⟩
    · exact Or.inr ⟨a', b', one_mul _, one_mul _, h'⟩
    · exact Or.inr ⟨a, b, mul_one _, mul_one _, h⟩
    · exact Or.inr ⟨a * a', b * b', rfl, rfl, c.mul h h'⟩

theorem conFG_of_withOne {F : Type u} {S : Type v} [Semigroup F] [Semigroup S] (φ : F →ₙ* S)
    (h : ConFG (Con.ker (WithOne.mapMulHom φ))) : ConFG (Con.ker φ) := by
  classical
  obtain ⟨r, hr⟩ := h
  have hr' : ∀ p ∈ r, WithOne.mapMulHom φ p.1 = WithOne.mapMulHom φ p.2 := fun p hp =>
    (show Con.ker (WithOne.mapMulHom φ) p.1 p.2 from hr ▸ ConGen.Rel.of _ _ hp)
  have hinj : Function.Injective fun p : F × F => ((p.1 : WithOne F), (p.2 : WithOne F)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (WithOne.coe_injective h1) (WithOne.coe_injective h2)
  refine ⟨r.preimage _ hinj.injOn, le_antisymm (Con.conGen_le.2 ?_) ?_⟩
  · intro a b hab
    exact WithOne.coe_injective (hr' _ (Finset.mem_preimage.1 hab))
  · intro a b hab
    have h1 : conGen (fun a b => (a, b) ∈ r) ≤
        conOne (conGen fun a b => (a, b) ∈ r.preimage _ hinj.injOn) := by
      refine Con.conGen_le.2 fun x y hxy => ?_
      have he := hr' _ hxy
      induction x with
      | one =>
        induction y with
        | one => exact Or.inl ⟨rfl, rfl⟩
        | coe b => exact absurd he.symm WithOne.coe_ne_one
      | coe a =>
        induction y with
        | one => exact absurd he WithOne.coe_ne_one
        | coe b => exact Or.inr ⟨a, b, rfl, rfl, ConGen.Rel.of _ _ (Finset.mem_preimage.2 hxy)⟩
    rw [hr] at h1
    have h2 : Con.ker (WithOne.mapMulHom φ) (a : WithOne F) (b : WithOne F) :=
      congrArg (fun s : S => (s : WithOne S)) (show φ a = φ b from hab)
    rcases h1 h2 with ⟨h3, -⟩ | ⟨a', b', h3, h4, h5⟩
    · exact absurd h3 WithOne.coe_ne_one
    · obtain rfl := WithOne.coe_injective h3
      obtain rfl := WithOne.coe_injective h4
      exact h5

theorem fp_of_ker {S : Type v} [Semigroup S] {m : ℕ} (φ : FreeSemigroup (Fin m) →ₙ* S)
    (hφ : Function.Surjective φ) (h : ConFG (Con.ker φ)) : IsFinitelyPresented S := by
  obtain ⟨r, hr⟩ := h
  refine ⟨m, r, ⟨?_⟩⟩
  have hc : ∀ a b, conGen (fun a b => (a, b) ∈ r) a b ↔ φ a = φ b := by
    intro a b; rw [hr]; rfl
  generalize conGen (fun a b => (a, b) ∈ r) = c at hc
  let f : c.Quotient → S := Quotient.lift φ fun a b h => (hc a b).1 h
  refine
    { Equiv.ofBijective f ⟨?_, ?_⟩ with
      map_mul' := ?_ }
  · intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact fun h => Quotient.sound ((hc _ _).2 h)
  · intro s
    obtain ⟨a, rfl⟩ := hφ s
    exact ⟨Quotient.mk _ a, rfl⟩
  · intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact map_mul φ _ _

end UNIONSG
