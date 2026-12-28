import UNIONSG.Defs

/-! # Dickson's lemma for monoids covered by finitely many f.g. commutative submonoids -/

namespace UNIONSG
universe u

/-- A monoid which is a finite union of finitely generated commutative submonoids. -/
def Covered (W : Type u) [Monoid W] : Prop :=
  ∃ (n : ℕ) (A : Fin n → Submonoid W), (∀ i, (A i).FG) ∧
    (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x * y = y * x) ∧ ∀ x, ∃ i, x ∈ A i

theorem dickson_comm {N : Type u} [CommMonoid N] [hN : Monoid.FG N] :
    WellQuasiOrdered (fun a b : N => a ∣ b) := by
  classical
  obtain ⟨s, hs⟩ := hN.fg_top
  let f : (s → ℕ) → N := fun v => ∏ i : s, (i : N) ^ v i
  have hf : Function.Surjective f := by
    intro x
    have hx : x ∈ Submonoid.closure (s : Set N) := by rw [hs]; trivial
    obtain ⟨g, -, hg⟩ := Submonoid.mem_closure_finset.1 hx
    refine ⟨fun i => g i, ?_⟩
    rw [← hg]
    exact Finset.prod_coe_sort s (fun a => a ^ g a)
  refine WellQuasiOrdered.of_surjective (r := fun a b : s → ℕ => a ≤ b) wellQuasiOrdered_le
    ⟨f, ?_⟩ hf
  intro a b hab
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (hab i)

/-- Every set has a finite basis for a well-quasi-order. -/
theorem wqo_basis {α : Type u} {r : α → α → Prop} (hr : WellQuasiOrdered r) (E : Set α) :
    ∃ F : Finset α, (∀ e ∈ F, e ∈ E) ∧ ∀ e ∈ E, ∃ f ∈ F, r f e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, -, hf⟩ := exists_seq_of_forall_finset_exists (· ∈ E) (fun x y => ¬ r x y) hcon
  obtain ⟨m, n, hmn, h⟩ := hr f
  exact hf m n hmn h

/-- A well-quasi-order on a covered monoid finer than two-sided divisibility. -/
theorem Covered.rel {W : Type u} [Monoid W] (h : Covered W) :
    ∃ r : W → W → Prop, IsPreorder W r ∧ WellQuasiOrdered r ∧
      ∀ a b, r a b → ∃ d, b = d * a ∧ b = a * d := by
  obtain ⟨n, A, hfg, hcomm, hcov⟩ := h
  choose col hcol using hcov
  refine ⟨fun a b => col a = col b ∧ ∃ d ∈ A (col a), b = a * d, ?_, ?_, ?_⟩
  · exact
    { refl := fun a => ⟨rfl, 1, one_mem _, (mul_one a).symm⟩
      trans := by
        rintro a b c ⟨h1, d, hd, rfl⟩ ⟨h2, e, he, rfl⟩
        exact ⟨h1.trans h2, d * e, mul_mem hd (h1 ▸ he), mul_assoc _ _ _⟩ }
  · intro f
    obtain ⟨g, hg⟩ := (Finite.wellQuasiOrdered (α := Fin n) (· = ·)).exists_monotone_subseq
      (col ∘ f)
    have hg0 : ∀ m, col (f (g m)) = col (f (g 0)) := fun m => (hg 0 m (Nat.zero_le _)).symm
    let i := col (f (g 0))
    let _ : CommMonoid (A i) :=
      { (A i).toMonoid with mul_comm := fun x y => Subtype.ext (hcomm i x x.2 y y.2) }
    have : Monoid.FG (A i) := (Monoid.fg_iff_submonoid_fg (A i)).2 (hfg i)
    obtain ⟨m, k, hmk, ⟨d, hd⟩⟩ := dickson_comm (N := A i)
      (fun m => ⟨f (g m), (congrArg (fun j => f (g m) ∈ A j) (hg0 m)).mp (hcol _)⟩)
    refine ⟨g m, g k, g.lt_iff_lt.2 hmk, (hg0 m).trans (hg0 k).symm, d, ?_, congrArg Subtype.val hd⟩
    rw [hg0 m]; exact d.2
  · rintro a b ⟨-, d, hd, rfl⟩
    exact ⟨d, hcomm _ _ (hcol a) _ hd, rfl⟩

end UNIONSG
