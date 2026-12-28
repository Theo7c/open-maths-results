import BIWB7.Basic
import BIWB7.Defs

/-! Lemma statements handed out to the workers (as `Prop`s, so nothing here is assumed). -/
namespace BIWB7

variable {d : ℕ → ℕ}

/-- Lemma 1 (genericity). -/
def Lemma1 : Prop := ∀ (d : ℕ → ℕ), (∀ n, 2 ≤ d n) → ∀ (n : ℕ) (v : X d) (P : Subgroup (A d)),
  Countable P → P ≤ H n v → TF P n v →
  ∃ a ∈ H n v, (∀ x, Pref n v x → ((a x) n).val = ((x n).val + 1) % d n) ∧
    ∀ w : Monoid.Coprod P (Multiplicative ℤ), w ≠ 1 →
      ∀ m z, n ≤ m → Pref n v z → ¬ Fixes (evalAt P a w) m z

/-- Density half of Lemma 1: `a` can be changed below level `M` so that `w(a)` moves a ray of `T_z`. -/
def Density : Prop := ∀ (d : ℕ → ℕ), (∀ n, 2 ≤ d n) → ∀ (n : ℕ) (v : X d) (P : Subgroup (A d)),
  Countable P → P ≤ H n v → TF P n v →
  ∀ w : Monoid.Coprod P (Multiplicative ℤ), w ≠ 1 → ∀ m z, n ≤ m → Pref n v z →
  ∀ a ∈ H n v, ∀ M, ∃ a' ∈ H n v, AgreeTo M a a' ∧ ¬ Fixes (evalAt P a' w) m z

/-- In `P * ⟨x⟩` the conjugates `p x p⁻¹` are a free basis of a complement of `P`. -/
def FreeConj : Prop := ∀ (P : Type) [Group P] (w : FreeGroup P) (p : P),
  FreeGroup.lift (fun q : P => (Monoid.Coprod.inl q * Monoid.Coprod.inr (Multiplicative.ofAdd 1) *
      (Monoid.Coprod.inl q)⁻¹ : Monoid.Coprod P (Multiplicative ℤ))) w * Monoid.Coprod.inl p = 1 →
    w = 1 ∧ p = 1

/-- Coloured product of free groups: the `v`-component only uses letters of colour `v`. -/
def Col {Ω V : Type} (c : Ω → V) : Subgroup (V → FreeGroup Ω) where
  carrier := {f | ∀ v, f v ∈ Subgroup.closure (FreeGroup.of '' (c ⁻¹' {v}))}
  one_mem' := fun _ => Subgroup.one_mem _
  mul_mem' := fun hf hg v => Subgroup.mul_mem _ (hf v) (hg v)
  inv_mem' := fun hf v => Subgroup.inv_mem _ (hf v)

/-- Lemma 4 (Magnus order), with invariance under all colour-compatible order automorphisms. -/
def Lemma4 : Prop := ∀ (Ω V : Type) [LinearOrder Ω] [Finite V] (c : Ω → V),
  ∃ C : Set (V → FreeGroup Ω), IsCone (Col c) C ∧
    ∀ (s : Ω ≃o Ω) (t : Equiv.Perm V), (∀ ω, c (s ω) = t (c ω)) →
      ∀ f ∈ C, (fun v => FreeGroup.map s (f (t.symm v))) ∈ C

/-- `p` restricts to a retraction of `U'` onto `U` that maps the fixer of (`v`, `n+1`) into the
fixer of (`v`, `n`) (Lemma 2 (c) and (e)). -/
structure IsRetr (U U' : Subgroup (A d)) (n : ℕ) (v : X d) (p : A d → A d) : Prop where
  mem : ∀ g ∈ U', p g ∈ U
  mul : ∀ g ∈ U', ∀ h ∈ U', p (g * h) = p g * p h
  id : ∀ u ∈ U, p u = u
  fix : ∀ g ∈ U', Fixes g (n + 1) v → Fixes (p g) n v

/-- The induction step (`U_{n-1}` to `U_n`). -/
def StepStatement : Prop := ∀ (d : ℕ → ℕ), (∀ n, 2 ≤ d n) → ∀ (v : X d) (n : ℕ)
  (U : Subgroup (A d)) (C Q : Set (A d)), Stage v n U C Q →
  ∃ (U' : Subgroup (A d)) (C' Q' : Set (A d)), Stage v (n + 1) U' C' Q' ∧ U ≤ U' ∧
    (∀ u ∈ U, u ∈ C' ↔ u ∈ C) ∧ (∃ a ∈ U', a ≠ 1 ∧ Supp a n v ∧ a ∉ U) ∧
    (∀ g ∈ U', Fixes g (n + 1) v → Fixes g n v) ∧ ∃ p, IsRetr U U' n v p

end BIWB7
