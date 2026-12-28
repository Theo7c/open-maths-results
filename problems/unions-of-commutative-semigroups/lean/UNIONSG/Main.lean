import UNIONSG.FinPres
import UNIONSG.Reduce
import UNIONSG.Colour

/-! # Theorem 5 and Question 5.1 -/

namespace UNIONSG
universe u

/-- `x`, `y` are separated by a homomorphism to a finite monoid. -/
def Sep (W : Type u) [Monoid W] (x y : W) : Prop :=
  ∃ (T : Type) (_ : Monoid T) (_ : Finite T) (f : W →* T), f x ≠ f y

theorem Sep.symm {W : Type u} [Monoid W] {x y : W} (h : Sep W x y) : Sep W y x :=
  let ⟨T, i, j, f, hf⟩ := h; ⟨T, i, j, f, hf.symm⟩

/-- `z` is a zero. -/
def IsZ {W : Type u} [Monoid W] (z : W) : Prop := ∀ w, w * z = z ∧ z * w = z

theorem sep_nonzero {W : Type u} [Monoid W] (hW : Covered W) (x y : W) (hxy : x ≠ y)
    (hirr : ∀ c : Con W, (∃ a b, a ≠ b ∧ c a b) → c x y) (hx0 : ¬ IsZ x) : Sep W x y := by
  classical
  let Id : Set W → Prop := fun I => (∀ m ∈ I, ∀ p q, p * m * q ∈ I) ∧ ∃ a ∈ I, ∃ b ∈ I, a ≠ b
  let M : Set W := {m | ∀ I, Id I → m ∈ I}
  have hMid : ∀ m ∈ M, ∀ p q, p * m * q ∈ M := fun m hm p q I hI => hI.1 m (hm I hI) p q
  have hxM : x ∈ M := by
    rintro I ⟨hI, a, ha, b, hb, hab⟩
    have hl : ∀ m ∈ I, ∀ p, p * m ∈ I := fun m hm p => by simpa using hI m hm p 1
    have hr : ∀ m ∈ I, ∀ p, m * p ∈ I := fun m hm p => by simpa using hI m hm 1 p
    let c : Con W :=
      { r := fun u v => u = v ∨ (u ∈ I ∧ v ∈ I)
        iseqv := ⟨fun _ => Or.inl rfl, by
          rintro u v (rfl | ⟨h1, h2⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, h1⟩, by
          rintro u v w (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨h3, h4⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h4⟩⟩
        mul' := by
          rintro u v u' v' (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hl _ h3 _, hl _ h4 _⟩
          · exact Or.inr ⟨hr _ h1 _, hr _ h2 _⟩
          · exact Or.inr ⟨hr _ h1 _, hr _ h2 _⟩ }
    rcases hirr c ⟨a, b, hab, Or.inr ⟨ha, hb⟩⟩ with h | ⟨h, -⟩
    · exact absurd h hxy
    · exact h
  have hgen : ∀ m, ¬ IsZ m → ∀ m' ∈ M, ∃ p q, m' = p * m * q := by
    intro m hm m' hm'
    refine hm' {w | ∃ p q, w = p * m * q} ⟨?_, ?_⟩
    · rintro w ⟨p, q, rfl⟩ p' q'
      exact ⟨p' * p, q * q', by simp only [mul_assoc]⟩
    · by_contra hcon
      push Not at hcon
      have h1 : m ∈ {w | ∃ p q, w = p * m * q} := ⟨1, 1, by simp⟩
      exact hm fun w => ⟨hcon _ ⟨w, 1, by simp⟩ _ h1, hcon _ ⟨1, w, by simp⟩ _ h1⟩
  let L : Set W := {z | (∃ s, z = s * x) ∧ ∃ s, x = s * z}
  have hLM : L ⊆ M := by
    rintro z ⟨⟨s, rfl⟩, -⟩
    simpa using hMid x hxM s 1
  have hL0 : ∀ z ∈ L, ¬ IsZ z := by
    rintro z ⟨-, s, hs⟩ hz
    rw [(hz s).1] at hs
    exact hx0 (hs ▸ hz)
  have hxL : x ∈ L := ⟨⟨1, (one_mul x).symm⟩, 1, (one_mul x).symm⟩
  have hT := hW.tame
  have hleft : ∀ z ∈ L, ∀ z' ∈ L, ∃ s, z' = s * z := by
    rintro z ⟨-, s, hs⟩ z' ⟨⟨s', hs'⟩, -⟩
    exact ⟨s' * s, by rw [mul_assoc, ← hs, hs']⟩
  have hL : IsL L :=
    { ne := ⟨x, hxL⟩
      left := hleft
      back := by
        intro z hz t hzt
        obtain ⟨p, q, h⟩ := hgen _ (hL0 _ hzt) z (hLM hz)
        obtain ⟨q', hq'⟩ := stable_right hT (e := p) (m := z) (f := t * q)
          (h.trans (by simp only [mul_assoc]))
        exact ⟨q * q', (hq'.trans (by simp only [mul_assoc])).symm⟩
      right := by
        rintro z hz z' hz' t ⟨⟨a, ha⟩, b, hb⟩
        obtain ⟨s, hs⟩ := hleft z hz z' hz'
        obtain ⟨s', hs'⟩ := hleft z' hz' z hz
        refine ⟨⟨s * a, ?_⟩, b * s', ?_⟩
        · rw [mul_assoc, ← ha, ← mul_assoc, ← hs]
        · rw [mul_assoc, ← mul_assoc s', ← hs', ← hb] }
  have hback : ∀ m ∈ M, ∀ s, s * m ∈ L → m ∈ L := by
    intro m hm s hsm
    obtain ⟨p, q, h⟩ := hgen _ (hL0 _ hsm) m hm
    obtain ⟨p', hp'⟩ := stable_left hT (e := p * s) (m := m) (f := q)
      (h.trans (by simp only [mul_assoc]))
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hsm
    refine ⟨⟨p' * p * a, ?_⟩, b * s, by rw [mul_assoc, ← hb]⟩
    rw [mul_assoc, ← ha]
    exact hp'.trans (by simp only [mul_assoc])
  obtain ⟨X, hX⟩ := hW.fg
  exact colour hW X hX hL hLM hMid hback hxL hxy

theorem sep_of_covered (W : Type u) [Monoid W] (hW : Covered W) (x y : W) (hxy : x ≠ y) :
    Sep W x y := by
  refine reduce (P := fun W _ x y => Sep W x y) ?_ ?_ W hW x y hxy
  · rintro W _ c x y ⟨T, i, j, f, hf⟩
    exact ⟨T, i, j, f.comp c.mk', hf⟩
  · intro W _ hW x y hxy hirr
    by_cases hx : IsZ x
    · have hy : ¬ IsZ y := fun hy => hxy ((hx y).1.symm.trans (hy x).2)
      exact (sep_nonzero hW y x hxy.symm (fun c hc => c.symm (hirr c hc)) hy).symm
    · exact sep_nonzero hW x y hxy hirr hx

theorem covered_withOne {S : Type u} [Semigroup S] [Nonempty S] (h : IsFiniteUnion S) :
    Covered (WithOne S) := by
  classical
  obtain ⟨n, A, hfg, hcomm, hcov⟩ := h
  choose F hF using hfg
  refine ⟨n, fun i => Submonoid.closure
    (((F i).image (WithOne.coe : S → WithOne S) : Finset (WithOne S)) : Set (WithOne S)), fun i => ⟨_, rfl⟩, ?_, ?_⟩
  · intro i
    refine closure_comm ?_
    intro a ha b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact congrArg (fun s : S => (s : WithOne S)) (hcomm i s (hF i ▸ Subsemigroup.subset_closure hs)
      t (hF i ▸ Subsemigroup.subset_closure ht))
  · intro x
    induction x with
    | one =>
      obtain ⟨i, -⟩ := hcov (Classical.arbitrary S)
      exact ⟨i, one_mem _⟩
    | coe s =>
      obtain ⟨i, hi⟩ := hcov s
      refine ⟨i, ?_⟩
      rw [← hF i] at hi
      induction hi using Subsemigroup.closure_induction with
      | mem s hs =>
        exact Submonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, hs, rfl⟩))
      | mul a b _ _ ha hb => rw [WithOne.coe_mul]; exact mul_mem ha hb

/-- **Theorem 5.** -/
theorem theorem5 : Theorem5.{u} := by
  intro S _ h x y hxy
  have : Nonempty S := ⟨x⟩
  obtain ⟨T, i, j, f, hf⟩ := sep_of_covered (WithOne S) (covered_withOne h) x y
    fun h => hxy (WithOne.coe_injective h)
  exact ⟨T, inferInstance, j, f.toMulHom.comp WithOne.coeMulHom, hf⟩

/-- **Question 5.1, both parts: yes.** -/
theorem question51 : Question51.{u} := question51_of theorem1 theorem5

end UNIONSG

#print axioms UNIONSG.theorem1
#print axioms UNIONSG.theorem5
#print axioms UNIONSG.question51
