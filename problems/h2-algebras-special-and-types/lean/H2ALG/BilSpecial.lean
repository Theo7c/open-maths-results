import H2ALG.Defs

/-! # Algebras of bilinear form are special (Clifford algebra), and an identity they satisfy -/

namespace H2ALG
universe u v w

section
variable {A : Type v} {V : Type w} [CommRing A] [AddCommGroup V] [Module A V]
  {f : LinearMap.BilinForm A V}

namespace BilAlg
theorem ext {x y : BilAlg f} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2
theorem mul_fst (x y : BilAlg f) : (x * y).1 = x.1 * y.1 + f x.2 y.2 := rfl
theorem mul_snd (x y : BilAlg f) : (x * y).2 = x.1 • y.2 + y.1 • x.2 := rfl
theorem add_fst (x y : BilAlg f) : (x + y).1 = x.1 + y.1 := rfl
theorem add_snd (x y : BilAlg f) : (x + y).2 = x.2 + y.2 := rfl
theorem sub_fst (x y : BilAlg f) : (x - y).1 = x.1 - y.1 := rfl
theorem sub_snd (x y : BilAlg f) : (x - y).2 = x.2 - y.2 := rfl
theorem zero_fst : (0 : BilAlg f).1 = 0 := rfl
theorem zero_snd : (0 : BilAlg f).2 = 0 := rfl
theorem one_fst : (1 : BilAlg f).1 = 1 := rfl
theorem one_snd : (1 : BilAlg f).2 = 0 := rfl

/-- Squares of associators associate with everything. -/
theorem assoc_sq (hf : ∀ x y, f x y = f y x) (a b c b' c' g : BilAlg f)
    (hg : g = (a * b) * c - a * (b * c)) :
    ((g * g) * b') * c' = (g * g) * (b' * c') := by
  have h1 : g.1 = 0 := by
    rw [hg]
    simp only [sub_fst, mul_fst, mul_snd, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hf b.2 c.2]; ring
  have h2 : (g * g).2 = 0 := by rw [mul_snd, h1]; simp
  apply ext
  · simp only [mul_fst, mul_snd, h2, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    ring
  · simp only [mul_fst, mul_snd, h2, smul_zero, add_zero, map_zero, LinearMap.zero_apply,
      smul_add, smul_smul]
    congr 2; ring
end BilAlg

open CliffordAlgebra in
/-- `A ⊕ V` embeds in the Clifford algebra. -/
theorem clifford_inj [Invertible (2 : A)] (Q : QuadraticForm A V) (a : A) (v : V)
    (h : algebraMap A (CliffordAlgebra Q) a + ι Q v = 0) : a = 0 ∧ v = 0 := by
  have h' := congrArg (equivExterior Q) h
  have e1 : equivExterior Q (algebraMap A _ a) = algebraMap A (ExteriorAlgebra A V) a :=
    changeForm_algebraMap changeForm.associated_neg_proof a
  have e2 : equivExterior Q (ι Q v) = ExteriorAlgebra.ι A v :=
    changeForm_ι changeForm.associated_neg_proof v
  rw [map_add, map_zero, e1, e2] at h'
  have h3 := congrArg ExteriorAlgebra.algebraMapInv h'
  have h4 : a = 0 := by
    simpa [ExteriorAlgebra.algebraMapInv] using h3
  subst h4
  rw [map_zero, zero_add] at h'
  exact ⟨rfl, (ExteriorAlgebra.ι_eq_zero_iff v).1 h'⟩
end

theorem special_of_bilinearFormType {F : Type u} [Field F] [NeZero (2 : F)] {J : Type v}
    [NonAssocCommRing J] [Module F J] (h : IsBilinearFormType.{u, v, w} F J) :
    IsSpecial.{u, v, w} F J := by
  obtain ⟨A, _, _, V, _, _, _, _, f, hf, φ, hφ⟩ := h
  let _ : Invertible (2 : A) :=
    ⟨algebraMap F A (2 : F)⁻¹, by
      rw [← map_ofNat (algebraMap F A) 2, ← map_mul, inv_mul_cancel₀ (NeZero.ne _), map_one], by
      rw [← map_ofNat (algebraMap F A) 2, ← map_mul, mul_inv_cancel₀ (NeZero.ne _), map_one]⟩
  let Q : QuadraticForm A V := f.toQuadraticMap
  let ψ : BilAlg f →ₗ[F] CliffordAlgebra Q :=
    { toFun := fun x => algebraMap A _ x.1 + CliffordAlgebra.ι Q x.2
      map_add' := fun x y => by
        rw [BilAlg.add_fst, BilAlg.add_snd, map_add, map_add]; abel
      map_smul' := fun c x => by
        change algebraMap A _ (c • x.1) + CliffordAlgebra.ι Q (c • x.2) = _
        have h1 : ∀ a : A, algebraMap A (CliffordAlgebra Q) (c • a) = c • algebraMap A _ a :=
          fun a => by
            rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F A,
              ← Algebra.smul_def]
        have h2 : ∀ v : V, CliffordAlgebra.ι Q (c • v) = c • CliffordAlgebra.ι Q v :=
          fun v => by rw [← algebraMap_smul A c v, map_smul, algebraMap_smul]
        rw [h1, h2, ← smul_add]; rfl }
  refine ⟨CliffordAlgebra Q, inferInstance, inferInstance, ψ ∘ₗ φ.toLinearMap, ?_, ?_⟩
  · have hi : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨h1, h2⟩ := clifford_inj Q x.1 x.2 hx
      exact BilAlg.ext h1 h2
    exact hi.comp φ.injective
  · intro x y
    change ψ (φ (x * y)) = (2 : F)⁻¹ • (ψ (φ x) * ψ (φ y) + ψ (φ y) * ψ (φ x))
    rw [hφ, eq_inv_smul_iff₀ (NeZero.ne (2 : F)), two_smul]
    generalize φ x = p
    generalize φ y = q
    change algebraMap A _ (p.1 * q.1 + f p.2 q.2) + CliffordAlgebra.ι Q (p.1 • q.2 + q.1 • p.2)
        + (algebraMap A _ (p.1 * q.1 + f p.2 q.2)
          + CliffordAlgebra.ι Q (p.1 • q.2 + q.1 • p.2))
      = (algebraMap A _ p.1 + CliffordAlgebra.ι Q p.2)
          * (algebraMap A _ q.1 + CliffordAlgebra.ι Q q.2)
        + (algebraMap A _ q.1 + CliffordAlgebra.ι Q q.2)
          * (algebraMap A _ p.1 + CliffordAlgebra.ι Q p.2)
    have hs := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) p.2 q.2
    have hp : QuadraticMap.polar Q p.2 q.2 = f p.2 q.2 + f p.2 q.2 := by
      simp only [QuadraticMap.polar, Q, LinearMap.BilinMap.toQuadraticMap_apply, map_add,
        LinearMap.add_apply]
      rw [hf q.2 p.2]; ring
    rw [hp, map_add] at hs
    simp only [map_add, map_mul, map_smul, Algebra.smul_def]
    have c1 := Algebra.commutes (R := A) p.1 (CliffordAlgebra.ι Q q.2)
    have c2 := Algebra.commutes (R := A) q.1 (CliffordAlgebra.ι Q p.2)
    have c3 := Algebra.commutes (R := A) p.1 (algebraMap A (CliffordAlgebra Q) q.1)
    linear_combination (norm := noncomm_ring) -hs + c1 + c2 + c3

theorem special_of_hermitianType {F : Type u} [Field F] [NeZero (2 : F)] {J : Type v}
    [NonAssocCommRing J] [Module F J] (h : IsHermitianType.{u, v, w} F J) :
    IsSpecial.{u, v, w} F J := by
  obtain ⟨A, _, _, σ, φ, hφ⟩ := h
  refine ⟨Matrix (Fin 2) (Fin 2) A, inferInstance, inferInstance, Herm.val ∘ₗ φ.toLinearMap,
    Herm.val_injective.comp φ.injective, fun x y => ?_⟩
  change (φ (x * y)).val = _
  rw [hφ, Herm.val_mul]; rfl

end H2ALG
