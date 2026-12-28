import H2ALG.HermId
import H2ALG.BilSpecial

/-! # The special prime example of Theorem B: definition and first properties -/

namespace H2ALG
universe u v w
open Herm MulOpposite

variable (F : Type u) [Field F]

/-- `F⟨x₁,x₂,x₃,x₄⟩`. -/
abbrev R := FreeAlgebra F (Fin 4)

/-- The anti-automorphism of `R` with `x_i ↦ -x_i`. -/
def starHom : R F →ₐ[F] (R F)ᵐᵒᵖ := FreeAlgebra.lift F fun i => op (-FreeAlgebra.ι F i)

/-- The involution of `R` with `x_i ↦ -x_i`. -/
def σR : Involution F (R F) where
  toFun := (opLinearEquiv F).symm.toLinearMap ∘ₗ (starHom F).toLinearMap
  map_mul a b := by simp
  invol a := by
    change unop (starHom F (unop (starHom F a))) = a
    induction a using FreeAlgebra.induction with
    | grade0 r => simp [MulOpposite.algebraMap_apply]
    | grade1 i => simp [starHom]
    | mul a b ha hb => simp only [map_mul, unop_mul, ha, hb]
    | add a b ha hb => simp only [map_add, unop_add, ha, hb]

theorem σR_ι (i : Fin 4) : (σR F).toFun (FreeAlgebra.ι F i) = -FreeAlgebra.ι F i := by
  change unop (starHom F (FreeAlgebra.ι F i)) = _
  simp [starHom]
theorem σR_algebraMap (c : F) : (σR F).toFun (algebraMap F (R F) c) = algebraMap F (R F) c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one' (σR F)]

/-- The standard dot product on `F^n`. -/
def dotForm (n : ℕ) : LinearMap.BilinForm F (Fin n → F) :=
  LinearMap.mk₂ F (fun x y => ∑ i, x i * y i)
    (fun x y z => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y z => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

theorem dotForm_apply (n : ℕ) (x y : Fin n → F) : dotForm F n x y = ∑ i, x i * y i := rfl
theorem dotForm_symm (n : ℕ) (x y : Fin n → F) : dotForm F n x y = dotForm F n y x := by
  simp only [dotForm_apply, mul_comm]
theorem dotForm_nondeg (n : ℕ) (x : Fin n → F) (h : ∀ y, dotForm F n x y = 0) : x = 0 := by
  funext i
  have := h (Pi.single i 1)
  simpa [dotForm_apply, Pi.single_apply] using this

/-- `v ↦ -(v₁² + ... + v₄²)`. -/
def Q4 : QuadraticForm F (Fin 4 → F) := (-dotForm F 4).toQuadraticMap
/-- The Clifford algebra with `v_i² = -1`, `v_i v_j = -v_j v_i`. -/
abbrev Cl := CliffordAlgebra (Q4 F)
/-- The generators `v_i`. -/
def vv (i : Fin 4) : Cl F := CliffordAlgebra.ι (Q4 F) (Pi.single i 1)
/-- `π : R → Cl`, `x_i ↦ v_i`. -/
def piR : R F →ₐ[F] Cl F := FreeAlgebra.lift F (vv F)

theorem piR_ι (i) : piR F (FreeAlgebra.ι F i) = vv F i := by simp [piR]

/-- The algebra `E = F1 + V` of the dot product on `V = F⁶`. -/
abbrev E := BilAlg (dotForm F 6)

variable {F}
/-- Last four coordinates. -/
def tl : (Fin 6 → F) →ₗ[F] (Fin 4 → F) := LinearMap.funLeft F F fun i => ⟨i.1 + 2, by omega⟩

variable (F) in
/-- `E ≅ D = H_2(F) + k ⊗ W ⊆ M_2(Cl)`. -/
def del : E F →ₗ[F] Matrix (Fin 2) (Fin 2) (Cl F) where
  toFun y := !![algebraMap F _ (y.1 - y.2 0), algebraMap F _ (y.2 1) + CliffordAlgebra.ι _ (tl y.2);
    algebraMap F _ (y.2 1) - CliffordAlgebra.ι _ (tl y.2), algebraMap F _ (y.1 + y.2 0)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [BilAlg.add_fst, BilAlg.add_snd, map_add, map_sub] <;> abel
  map_smul' c x := by
    have h1 : (c • x).1 = c * x.1 := rfl
    have h2 : (c • x).2 = c • x.2 := rfl
    have h3 : ∀ a, algebraMap F (Cl F) c * algebraMap F (Cl F) a = c • algebraMap F _ a :=
      fun a => (Algebra.smul_def _ _).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h1, h2, h3, map_smul, smul_add, smul_sub]

theorem del_apply (y : E F) : del F y =
  !![algebraMap F _ (y.1 - y.2 0), algebraMap F _ (y.2 1) + CliffordAlgebra.ι _ (tl y.2);
    algebraMap F _ (y.2 1) - CliffordAlgebra.ι _ (tl y.2), algebraMap F _ (y.1 + y.2 0)] := rfl

variable [NeZero (2 : F)]

theorem del_injective : Function.Injective (del F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  rw [injective_iff_map_eq_zero]
  intro y hy
  rw [del_apply] at hy
  have h0 := congrFun (congrFun hy 0) 0
  have h1 := congrFun (congrFun hy 0) 1
  have h3 := congrFun (congrFun hy 1) 1
  simp only [Matrix.of_apply, Matrix.cons_val, Matrix.zero_apply] at h0 h1 h3
  obtain ⟨a, b⟩ := clifford_inj (Q4 F) _ _ h1
  have h0' := (clifford_inj (Q4 F) _ 0 (by rw [h0, map_zero, add_zero])).1
  have h3' := (clifford_inj (Q4 F) _ 0 (by rw [h3, map_zero, add_zero])).1
  have t : (2 : F) ≠ 0 := NeZero.ne _
  have y1 : y.1 = 0 := by
    have : 2 * y.1 = 0 := by linear_combination h0' + h3'
    exact (mul_eq_zero.1 this).resolve_left t
  have y2 : y.2 0 = 0 := by linear_combination y1 - h0'
  refine BilAlg.ext y1 ?_
  funext i
  fin_cases i
  · exact y2
  · exact a
  · exact congrFun b 0
  · exact congrFun b 1
  · exact congrFun b 2
  · exact congrFun b 3

theorem del_one : del F 1 = 1 := by
  rw [del_apply, BilAlg.one_fst, BilAlg.one_snd]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem del_mul (x y : E F) :
    del F (x * y) = (2 : F)⁻¹ • (del F x * del F y + del F y * del F x) := by
  rw [eq_inv_smul_iff₀ (NeZero.ne (2 : F)), two_smul]
  have hs := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q4 F) (tl x.2) (tl y.2)
  have hp : QuadraticMap.polar (Q4 F) (tl x.2) (tl y.2)
      = -2 * (x.2 2 * y.2 2 + x.2 3 * y.2 3 + x.2 4 * y.2 4 + x.2 5 * y.2 5) := by
    have ht : ∀ (z : Fin 6 → F), tl z = ![z 2, z 3, z 4, z 5] := fun z => by
      funext i; fin_cases i <;> rfl
    simp only [QuadraticMap.polar, Q4, LinearMap.BilinMap.toQuadraticMap_apply,
      LinearMap.neg_apply, dotForm_apply, Fin.sum_univ_four, ht, Pi.add_apply, Matrix.cons_val]
    ring
  rw [hp] at hs
  have e1 : (x * y).1 = x.1 * y.1 + (x.2 0 * y.2 0 + x.2 1 * y.2 1 + x.2 2 * y.2 2
      + x.2 3 * y.2 3 + x.2 4 * y.2 4 + x.2 5 * y.2 5) := by
    rw [BilAlg.mul_fst, dotForm_apply, Fin.sum_univ_six]
  have e2 : ∀ i, (x * y).2 i = x.1 * y.2 i + y.1 * x.2 i := fun i => rfl
  have e3 : tl (x * y).2 = x.1 • tl y.2 + y.1 • tl x.2 := by
    rw [BilAlg.mul_snd, map_add, map_smul, map_smul]
  have cx := fun c : F => Algebra.commutes (R := F) c (CliffordAlgebra.ι (Q4 F) (tl x.2))
  have cy := fun c : F => Algebra.commutes (R := F) c (CliffordAlgebra.ι (Q4 F) (tl y.2))
  rw [del_apply, del_apply, del_apply, e1, e2, e2, e3]
  generalize tl x.2 = a at *
  generalize tl y.2 = b at *
  simp only [map_add, map_smul]
  generalize CliffordAlgebra.ι (Q4 F) a = α at *
  generalize CliffordAlgebra.ι (Q4 F) b = β at *
  have hs' : β * α = algebraMap F (Cl F)
      (-2 * (x.2 2 * y.2 2 + x.2 3 * y.2 3 + x.2 4 * y.2 4 + x.2 5 * y.2 5)) - α * β := by
    rw [← hs]; abel
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_add, add_mul, mul_sub,
      sub_mul, ← cx, ← cy, hs', ← map_mul, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
      smul_smul, map_add, map_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] <;> module

/-! ## The algebra -/

/-- Apply `π` to the entries. -/
def mapPi : Herm (σR F) →ₗ[F] Matrix (Fin 2) (Fin 2) (Cl F) :=
  (piR F).toLinearMap.mapMatrix ∘ₗ Herm.val

theorem mapPi_apply (X : Herm (σR F)) (i j) : mapPi X i j = piR F (X.val i j) := rfl

theorem mapPi_mul (X Y : Herm (σR F)) :
    mapPi (X * Y) = (2 : F)⁻¹ • (mapPi X * mapPi Y + mapPi Y * mapPi X) := by
  ext i j
  simp only [mapPi_apply, Herm.mul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_two, map_smul, map_add, map_mul]

variable (F) in
/-- The underlying subspace `{X ∈ H_2(R,*) : π(X) ∈ D}`. -/
def JPsub : Submodule F (Herm (σR F)) := (LinearMap.range (del F)).comap mapPi

variable (F) in
/-- The special prime example. -/
def JP : Type u := JPsub F

namespace JP
instance : AddCommGroup (JP F) := inferInstanceAs (AddCommGroup (JPsub F))
instance : Module F (JP F) := inferInstanceAs (Module F (JPsub F))

/-- Inclusion in `H_2(R,*)`. -/
def inc : JP F →ₗ[F] Herm (σR F) := (JPsub F).subtype
theorem inc_injective : Function.Injective (inc (F := F)) := Subtype.val_injective

instance : One (JP F) := ⟨⟨1, 1, by
  rw [del_one]; ext i j
  rw [mapPi_apply, Herm.val_one]
  fin_cases i <;> fin_cases j <;> simp⟩⟩
instance : Mul (JP F) := ⟨fun x y => ⟨inc x * inc y, by
  obtain ⟨a, ha⟩ := x.2
  obtain ⟨b, hb⟩ := y.2
  refine ⟨a * b, ?_⟩
  rw [del_mul, ha, hb]
  exact (mapPi_mul _ _).symm⟩⟩
theorem inc_one : inc (1 : JP F) = 1 := rfl
theorem inc_mul (x y : JP F) : inc (x * y) = inc x * inc y := rfl

instance : NonAssocCommRing (JP F) where
  __ := (inferInstance : AddCommGroup (JP F))
  mul := (· * ·)
  one := 1
  zero_mul x := inc_injective (by rw [inc_mul, map_zero, zero_mul])
  mul_zero x := inc_injective (by rw [inc_mul, map_zero, mul_zero])
  one_mul x := inc_injective (by rw [inc_mul, inc_one, one_mul])
  mul_one x := inc_injective (by rw [inc_mul, inc_one, mul_one])
  left_distrib x y z := inc_injective (by simp only [inc_mul, map_add, mul_add])
  right_distrib x y z := inc_injective (by simp only [inc_mul, map_add, add_mul])
  mul_comm x y := inc_injective (by rw [inc_mul, inc_mul, mul_comm])

theorem isJordan : IsJordanAlgebra F (JP F) :=
  ⟨⟨fun c x y => inc_injective (by
      simp only [smul_eq_mul, inc_mul, map_smul, smul_mul_assoc])⟩,
   ⟨fun c x y => inc_injective (by
      simp only [smul_eq_mul, inc_mul, map_smul, mul_smul_comm])⟩,
   ⟨fun x y => inc_injective (by
      simp only [inc_mul]; rw [IsCommJordan.lmul_comm_rmul_rmul])⟩⟩

theorem isSpecial : IsSpecial.{u, u, u} F (JP F) :=
  ⟨Matrix (Fin 2) (Fin 2) (R F), inferInstance, inferInstance, Herm.val ∘ₗ inc,
    Herm.val_injective.comp inc_injective, fun x y => by
      change (inc (x * y)).val = _
      rw [inc_mul, Herm.val_mul]; rfl⟩

/-- `JP` contains `H_2(F)`. -/
theorem isH2 : IsH2Algebra F (JP F) := by
  have two : (2 : F) ≠ 0 := NeZero.ne _
  refine ⟨isJordan, ?_⟩
  let g : Herm (Involution.id F) →ₗ[F] Herm (σR F) :=
    { toFun := fun X => ⟨X.val.map (algebraMap F (R F)), fun i j => by
        rw [Matrix.map_apply, Matrix.map_apply, σR_algebraMap]
        exact congrArg _ (X.herm i j)⟩
      map_add' := fun X Y => Herm.val_injective (by
        ext i j; exact map_add (algebraMap F (R F)) (X.val i j) (Y.val i j))
      map_smul' := fun c X => Herm.val_injective (by
        ext i j
        change algebraMap F (R F) (c * X.val i j) = c • algebraMap F (R F) (X.val i j)
        rw [map_mul, Algebra.smul_def]) }
  have gv : ∀ X i j, (g X).val i j = algebraMap F (R F) (X.val i j) := fun _ _ _ => rfl
  have hinj : Function.Injective (algebraMap F (R F)) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨g.codRestrict (JPsub F) fun X => ?_, ?_, ?_, ?_⟩
  · have hx : X.val 1 0 = X.val 0 1 := (X.herm 1 0).symm
    refine ⟨(2⁻¹ * (X.val 0 0 + X.val 1 1),
      ![2⁻¹ * (X.val 1 1 - X.val 0 0), X.val 0 1, 0, 0, 0, 0]), ?_⟩
    have ht : tl ![2⁻¹ * (X.val 1 1 - X.val 0 0), X.val 0 1, 0, 0, 0, 0] = 0 := by
      funext i; fin_cases i <;> rfl
    refine (del_apply _).trans ?_
    ext i j
    rw [mapPi_apply, gv, AlgHom.commutes]
    fin_cases i <;> fin_cases j
    · change algebraMap F (Cl F) (2⁻¹ * (X.val 0 0 + X.val 1 1)
        - 2⁻¹ * (X.val 1 1 - X.val 0 0)) = algebraMap F _ (X.val 0 0)
      congr 1; field_simp; ring
    · change algebraMap F (Cl F) (X.val 0 1) + CliffordAlgebra.ι _ (tl _) = _
      rw [ht, map_zero, add_zero]; rfl
    · change algebraMap F (Cl F) (X.val 0 1) - CliffordAlgebra.ι _ (tl _)
        = algebraMap F _ (X.val 1 0)
      rw [ht, map_zero, sub_zero, hx]
    · change algebraMap F (Cl F) (2⁻¹ * (X.val 0 0 + X.val 1 1)
        + 2⁻¹ * (X.val 1 1 - X.val 0 0)) = algebraMap F _ (X.val 1 1)
      congr 1; field_simp; ring
  · intro X Y h
    have h' : g X = g Y := congrArg inc h
    apply Herm.val_injective
    ext i j
    apply hinj
    rw [← gv, ← gv, h']
  · apply inc_injective
    change g 1 = 1
    apply Herm.val_injective
    ext i j
    rw [gv, Herm.val_one, Herm.val_one]
    fin_cases i <;> fin_cases j <;> simp
  · intro X Y
    apply inc_injective
    change g (X * Y) = g X * g Y
    apply Herm.val_injective
    ext i j
    rw [gv, Herm.mul_apply, Herm.mul_apply]
    simp only [gv, smul_eq_mul, map_mul, map_add, Algebra.smul_def]
end JP
end H2ALG
