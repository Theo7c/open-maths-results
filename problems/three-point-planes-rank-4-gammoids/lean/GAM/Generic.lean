import Mathlib

/-! # Generic real weights on a relation: every matched square submatrix is nonsingular. -/

namespace GAM
open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The square matrix on `S` with rows `f s` and columns `g s`. -/
def subm {R : Type*} (x : V → V → R) (S : Finset V) (f g : V → V) : Matrix S S R :=
  fun i j => x (f i) (g j)

theorem exists_generic (adj : V → V → Prop) :
    ∃ x : V → V → ℝ, (∀ u z, ¬ adj u z → x u z = 0) ∧
      ∀ (S : Finset V) (f g : V → V), Set.InjOn f S → Set.InjOn g S → (∀ s ∈ S, adj (f s) (g s)) →
        (subm x S f g).det ≠ 0 := by
  classical
  let p : V → V → MvPolynomial (V × V) ℝ := fun u z => if adj u z then MvPolynomial.X (u, z) else 0
  let good : Finset V × (V → V) × (V → V) → Prop := fun t =>
    Set.InjOn t.2.1 t.1 ∧ Set.InjOn t.2.2 t.1 ∧ ∀ s ∈ t.1, adj (t.2.1 s) (t.2.2 s)
  have hne : ∀ t, good t → (subm p t.1 t.2.1 t.2.2).det ≠ 0 := by
    rintro ⟨S, f, g⟩ ⟨hf, hg, ha⟩ h0
    let y : V × V → ℝ := fun e => if ∃ s ∈ S, e = (f s, g s) then 1 else 0
    have h1 := congrArg (MvPolynomial.eval y) h0
    rw [RingHom.map_det, map_zero] at h1
    have h2 : (MvPolynomial.eval y).mapMatrix (subm p S f g) = 1 := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
      show MvPolynomial.eval y (if adj (f i) (g j) then MvPolynomial.X (f i, g j) else 0) = _
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left (ha i i.2), MvPolynomial.eval_X, ite_eq_left rfl]
        exact ite_eq_left ⟨i, i.2, rfl⟩
      · rw [ite_eq_right hij]
        split_ifs with h
        · rw [MvPolynomial.eval_X]
          refine ite_eq_right ?_
          rintro ⟨s, hs, he⟩
          have e1 := hf i.2 hs (congrArg Prod.fst he)
          have e2 := hg j.2 hs (congrArg Prod.snd he)
          exact hij (Subtype.ext (e1.trans e2.symm))
        · simp
    rw [h2, det_one] at h1
    exact one_ne_zero h1
  let P : MvPolynomial (V × V) ℝ := ∏ t ∈ Finset.univ.filter good, (subm p t.1 t.2.1 t.2.2).det
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun t ht => hne t (Finset.mem_filter.1 ht).2
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun y => by rw [h y, map_zero])
  refine ⟨fun u z => if adj u z then y (u, z) else 0, fun u z h => ite_eq_right h, fun S f g hf hg ha => ?_⟩
  rw [map_prod] at hy
  have := Finset.prod_ne_zero_iff.1 hy (S, f, g) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, hg, ha⟩)
  rw [RingHom.map_det] at this
  convert this using 2
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  show (if adj (f i) (g j) then y (f i, g j) else 0) =
    MvPolynomial.eval y (if adj (f i) (g j) then MvPolynomial.X (f i, g j) else 0)
  split_ifs <;> simp

omit [Fintype V] in
/-- Rows with a matching: only the zero combination vanishes on the matched columns. -/
theorem comb_zero {x : V → V → ℝ} {S : Finset V} {f g : V → V} (h : (subm x S f g).det ≠ 0)
    (c : V → ℝ) (hc : ∀ s ∈ S, ∑ u ∈ S, c u * x (f u) (g s) = 0) : ∀ s ∈ S, c s = 0 := by
  have : (fun i : S => c i) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero h ?_
    ext j
    have := hc j j.2
    rw [← Finset.sum_coe_sort] at this
    exact this
  exact fun s hs => congrFun this ⟨s, hs⟩

omit [Fintype V] in
/-- Rows with a matching: some combination is `1` at one matched column and `0` at the others. -/
theorem comb_unit {x : V → V → ℝ} {S : Finset V} {f g : V → V} (h : (subm x S f g).det ≠ 0)
    {t : V} (ht : t ∈ S) :
    ∃ c : V → ℝ, ∀ s ∈ S, ∑ u ∈ S, c u * x (f u) (g s) = if s = t then 1 else 0 := by
  have hu : IsUnit (subm x S f g).det := isUnit_iff_ne_zero.2 h
  let d : S → ℝ := Pi.single ⟨t, ht⟩ 1 ᵥ* (subm x S f g)⁻¹
  have hd : d ᵥ* subm x S f g = Pi.single ⟨t, ht⟩ 1 := by
    rw [vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  refine ⟨fun u => if hu : u ∈ S then d ⟨u, hu⟩ else 0, fun s hs => ?_⟩
  have := congrFun hd ⟨s, hs⟩
  rw [← Finset.sum_coe_sort]
  have e : ∀ i : S, (if hu : (i : V) ∈ S then d ⟨i, hu⟩ else 0) = d i := fun i => dite_eq_left i.2
  simp only [e]
  refine Eq.trans this ?_
  simp [Pi.single_apply]

end GAM
