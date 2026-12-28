import H2ALG.Example

/-! # The example is prime and not the algebra of a bilinear form -/

namespace H2ALG
universe u v w
open Herm

section ids
variable {F : Type u} {A : Type v} [Field F] [NeZero (2 : F)] [Ring A] [Algebra F A]
  {σ : Involution F A}

/-- `[[0, b], [b^*, 0]]` -/
def off (σ : Involution F A) (b : A) : Herm σ := mk σ 0 0 b (map_zero _) (map_zero _)

theorem id1 (X : Herm σ) : X - (X * U σ 1 (s1 σ)) * U σ 1 (s1 σ) = off σ (X.val 0 1) := by
  apply Herm.ext' <;>
  simp only [map_sub, Matrix.sub_apply, Herm.mul_apply, off, U, mk_00, mk_01, mk_10, mk_11,
    map_zero, mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, mul_one, one_mul,
    ← neg_add, smul_neg, neg_neg, half_two, sub_self, neg_add_cancel, add_neg_cancel, smul_zero,
    sub_zero, neg_zero]

theorem id2 (b : A) (h) : off σ b * H σ 1 (s1 σ) = Z σ ((2⁻¹ : F) • (b + σ.toFun b)) h := by
  apply Herm.ext' <;>
  simp only [Herm.mul_apply, off, H, Z, mk_00, mk_01, mk_10, mk_11, map_zero, mul_zero,
    zero_mul, add_zero, zero_add, mul_one, one_mul, s1, smul_zero, add_comm]

theorem id3 (b : A) (hb : σ.toFun b = -b) (h) : off σ b * off σ b = Z σ (-(b * b)) h := by
  apply Herm.ext' <;>
  simp only [Herm.mul_apply, off, Z, mk_00, mk_01, mk_10, mk_11, mul_zero,
    zero_mul, add_zero, zero_add, hb, mul_neg, neg_mul, half_two, smul_zero]

theorem id4 (X : Herm σ) (hb : X.val 0 1 = 0) (h) : (X * H σ 1 (s1 σ)) * H σ 1 (s1 σ)
    = Z σ ((2⁻¹ : F) • (X.val 0 0 + X.val 1 1)) h := by
  have hb' : X.val 1 0 = 0 := by rw [← X.herm, hb, map_zero]
  apply Herm.ext' <;>
  simp only [Herm.mul_apply, H, Z, mk_00, mk_01, mk_10, mk_11, map_zero, mul_zero,
    zero_mul, add_zero, zero_add, mul_one, one_mul, s1, smul_zero, hb, hb',
    add_comm (X.val 1 1) (X.val 0 0), half_two]

theorem id5 (X : Herm σ) (hb : X.val 0 1 = 0) (hs : X.val 1 1 = -X.val 0 0) (h) :
    X * U σ 1 (s1 σ) = Z σ (-X.val 0 0) h := by
  have hb' : X.val 1 0 = 0 := by rw [← X.herm, hb, map_zero]
  apply Herm.ext' <;>
  simp only [Herm.mul_apply, U, Z, mk_00, mk_01, mk_10, mk_11, map_zero, mul_zero,
    zero_mul, add_zero, zero_add, mul_one, one_mul, smul_zero, hb, hb', hs, mul_neg, neg_mul,
    half_two, neg_zero]

theorem id6 (z w : A) (hz hw h) :
    (2 : F) • (Z σ z hz * (Z σ z hz * Z σ w hw)) - (Z σ z hz * Z σ z hz) * Z σ w hw
      = Z σ (z * w * z) h := by
  apply Herm.ext' <;>
  simp only [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, Herm.mul_apply, Z, mk_00,
    mk_01, mk_10, mk_11, map_zero, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero]
  all_goals
    have : (2 : F) ≠ 0 := NeZero.ne _
    simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_add, add_mul, mul_assoc]
    match_scalars <;> field_simp <;> ring

theorem Z_mul_self (z : A) (hz h) : Z σ z hz * Z σ z hz = Z σ (z * z) h := by
  apply Herm.ext' <;>
  simp only [Herm.mul_apply, Z, mk_00, mk_01, mk_10, mk_11, map_zero, mul_zero, zero_mul,
    add_zero, zero_add, smul_zero, half_two]

theorem H1_H (z : A) (hz) : H σ 1 (s1 σ) * H σ z hz = Z σ z hz := by
  apply Herm.ext' <;>
  simp only [Herm.mul_apply, H, Z, mk_00, mk_01, mk_10, mk_11, map_zero, mul_zero, zero_mul,
    add_zero, zero_add, smul_zero, mul_one, one_mul, hz, s1, half_two]

theorem U1_Z (z : A) (hz) : U σ 1 (s1 σ) * Z σ z hz = U σ z hz := by
  apply Herm.ext' <;>
  simp only [Herm.mul_apply, U, Z, mk_00, mk_01, mk_10, mk_11, map_zero, mul_zero, zero_mul,
    add_zero, zero_add, smul_zero, mul_one, one_mul, mul_neg, neg_mul, half_two, neg_zero]

theorem U_mul_self (z : A) (hz h) : U σ z hz * U σ z hz = Z σ (z * z) h := by
  apply Herm.ext' <;>
  simp only [Herm.mul_apply, U, Z, mk_00, mk_01, mk_10, mk_11, map_zero, mul_zero, zero_mul,
    add_zero, zero_add, smul_zero, mul_neg, neg_mul, neg_neg, half_two]

theorem U1_H (z : A) (hz) : U σ 1 (s1 σ) * H σ z hz = 0 := by
  apply Herm.ext' <;>
  simp [Herm.mul_apply, U, H, mk_00, mk_01, mk_10, mk_11]

theorem U_H (q w : A) (hq hw) : (U σ q hq * H σ w hw).val 0 1
    = (2⁻¹ : F) • (w * q - q * w) := by
  simp only [Herm.mul_apply, U, H, mk_00, mk_01, mk_10, mk_11, map_zero, mul_zero, zero_mul,
    add_zero, zero_add, neg_mul]
  congr 1; abel
end ids

variable {F : Type u} [Field F] [NeZero (2 : F)]

namespace JP
/-- `(e₂₂ - e₁₁) ⊗ 1` in `JP`. -/
def u1 : JP F := ⟨U (σR F) 1 (s1 _), (0, ![1, 0, 0, 0, 0, 0]), by
  refine (del_apply _).trans ?_
  have ht : tl ![(1 : F), 0, 0, 0, 0, 0] = 0 := by funext i; fin_cases i <;> rfl
  ext i j
  rw [mapPi_apply]
  fin_cases i <;> fin_cases j <;> simp [ht, U, mk_00, mk_01, mk_10, mk_11]⟩
/-- `h ⊗ 1` in `JP`. -/
def h1 : JP F := ⟨H (σR F) 1 (s1 _), (0, ![0, 1, 0, 0, 0, 0]), by
  refine (del_apply _).trans ?_
  have ht : tl ![(0 : F), 1, 0, 0, 0, 0] = 0 := by funext i; fin_cases i <;> rfl
  ext i j
  rw [mapPi_apply]
  fin_cases i <;> fin_cases j <;> simp [ht, H, mk_00, mk_01, mk_10, mk_11, s1]⟩
/-- `h ⊗ z` in `JP` for `z` symmetric with `π(z) = 0`. -/
def hz (z : R F) (h : (σR F).toFun z = z) (h0 : piR F z = 0) : JP F := ⟨H (σR F) z h, 0, by
  rw [map_zero]
  ext i j
  rw [mapPi_apply]
  fin_cases i <;> fin_cases j <;> simp [H, mk_00, mk_01, mk_10, mk_11, h, h0]⟩
theorem inc_u1 : inc (u1 (F := F)) = U (σR F) 1 (s1 _) := rfl
theorem inc_h1 : inc (h1 (F := F)) = H (σR F) 1 (s1 _) := rfl
theorem inc_hz (z : R F) (h h0) : inc (hz z h h0) = H (σR F) z h := rfl

theorem exists_even {K : Submodule F (JP F)} (hK : IsIdealOf F (JP F) K) (h0 : K ≠ ⊥) :
    ∃ x ∈ K, ∃ z hz, z ≠ 0 ∧ inc x = Z (σR F) z hz := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have c0 : (2⁻¹ : F) ≠ 0 := inv_ne_zero (NeZero.ne _)
  have hp := (inc x).herm 0 0
  have hs := (inc x).herm 1 1
  by_cases hb : (inc x).val 0 1 = 0
  · by_cases hps : (inc x).val 0 0 + (inc x).val 1 1 = 0
    · have hs' : (inc x).val 1 1 = -(inc x).val 0 0 := (neg_eq_of_add_eq_zero_right hps).symm
      refine ⟨x * u1, hK x hx _, -(inc x).val 0 0, by rw [map_neg, hp], ?_, ?_⟩
      · intro h
        rw [neg_eq_zero] at h
        apply hx0
        apply inc_injective
        rw [map_zero]
        apply Herm.ext'
        · rw [h]; rfl
        · rw [hs', h, neg_zero]; rfl
        · rw [hb]; rfl
      · rw [inc_mul, inc_u1]; exact id5 _ hb hs' _
    · refine ⟨x * h1 * h1, hK _ (hK x hx _) _, (2⁻¹ : F) • ((inc x).val 0 0 + (inc x).val 1 1),
        by rw [map_smul, map_add, hp, hs], smul_ne_zero c0 hps, ?_⟩
      rw [inc_mul, inc_mul, inc_h1]; exact id4 _ hb _
  · have hy : x - x * u1 * u1 ∈ K := K.sub_mem hx (hK _ (hK x hx _) _)
    have ey : inc (x - x * u1 * u1) = off (σR F) ((inc x).val 0 1) := by
      rw [map_sub, inc_mul, inc_mul, inc_u1, id1]
    by_cases hbs : (inc x).val 0 1 + (σR F).toFun ((inc x).val 0 1) = 0
    · have hb' := (neg_eq_of_add_eq_zero_right hbs).symm
      refine ⟨(x - x * u1 * u1) * (x - x * u1 * u1), hK _ hy _,
        -((inc x).val 0 1 * (inc x).val 0 1), ?_, neg_ne_zero.2 (mul_ne_zero hb hb), ?_⟩
      · rw [map_neg, (σR F).map_mul, hb', neg_mul_neg]
      · rw [inc_mul, ey]; exact id3 _ hb' _
    · refine ⟨(x - x * u1 * u1) * h1, hK _ hy _,
        (2⁻¹ : F) • ((inc x).val 0 1 + (σR F).toFun ((inc x).val 0 1)), ?_,
        smul_ne_zero c0 hbs, ?_⟩
      · rw [map_smul, map_add, (σR F).invol, add_comm]
      · rw [inc_mul, ey, inc_h1]; exact id2 _ _

/-- The example is prime. -/
theorem isPrime : IsPrimeAlgebra F (JP F) := by
  intro K L hK hL hKL
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨x, hx, z, hz, z0, ex⟩ := exists_even hK hcon.1
  obtain ⟨y, hy, w, hw, w0, ey⟩ := exists_even hL hcon.2
  let t : JP F := (2 : F) • (x * (x * y)) - (x * x) * y
  have tK : t ∈ K := K.sub_mem (K.smul_mem _ (hK _ hx _)) (hK _ (hK _ hx _) _)
  have tL : t ∈ L := by
    have a : x * y ∈ L := by rw [mul_comm]; exact hL _ hy _
    refine L.sub_mem (L.smul_mem _ ?_) ?_
    · rw [mul_comm]; exact hL _ a _
    · rw [mul_comm]; exact hL _ hy _
  have hzw : (σR F).toFun (z * w * z) = z * w * z := by
    rw [(σR F).map_mul, (σR F).map_mul, hz, hw, mul_assoc]
  have et : inc t = Z (σR F) (z * w * z) hzw := by
    change inc ((2 : F) • (x * (x * y)) - (x * x) * y) = _
    rw [map_sub, map_smul, inc_mul, inc_mul, inc_mul, inc_mul, ex, ey]
    exact id6 z w hz hw hzw
  have h := congrArg inc (hKL t tK t tL)
  rw [inc_mul, et, map_zero, Z_mul_self _ _ (by rw [(σR F).map_mul, hzw])] at h
  have h00 : (z * w * z) * (z * w * z) = 0 := congrArg (fun X : Herm (σR F) => X.val 0 0) h
  have n0 := mul_ne_zero (mul_ne_zero z0 w0) z0
  exact mul_ne_zero n0 n0 h00

/-- `x_i² + 1` is symmetric. -/
theorem sym_sq (i : Fin 4) : (σR F).toFun (FreeAlgebra.ι F i * FreeAlgebra.ι F i + 1)
    = FreeAlgebra.ι F i * FreeAlgebra.ι F i + 1 := by
  rw [map_add, (σR F).map_mul, σR_ι, neg_mul_neg, s1]

/-- `x_i² + 1` lies in the kernel of `π`. -/
theorem piR_sq (i : Fin 4) : piR F (FreeAlgebra.ι F i * FreeAlgebra.ι F i + 1) = 0 := by
  rw [map_add, map_mul, piR_ι, map_one, vv, CliffordAlgebra.ι_sq_scalar]
  have : Q4 F (Pi.single i 1) = -1 := by
    simp [Q4, LinearMap.BilinMap.toQuadraticMap_apply, dotForm_apply, Pi.single_apply]
  rw [this, map_neg, map_one, neg_add_cancel]

/-- `(x₁²+1)²` and `x₂²+1` do not commute in the free algebra. -/
theorem not_comm : ((FreeAlgebra.ι F (1 : Fin 4) * FreeAlgebra.ι F 1 + 1)
      * ((FreeAlgebra.ι F 0 * FreeAlgebra.ι F 0 + 1) * (FreeAlgebra.ι F 0 * FreeAlgebra.ι F 0 + 1))
    - ((FreeAlgebra.ι F 0 * FreeAlgebra.ι F 0 + 1) * (FreeAlgebra.ι F 0 * FreeAlgebra.ι F 0 + 1))
      * (FreeAlgebra.ι F 1 * FreeAlgebra.ι F 1 + 1)) ≠ 0 := by
  intro h
  let ρ : R F →ₐ[F] Matrix (Fin 2) (Fin 2) F :=
    FreeAlgebra.lift F ![!![1, 1; 0, 1], !![1, 0; 1, 1], 0, 0]
  have r0 : ρ (FreeAlgebra.ι F 0) = !![1, 1; 0, 1] := by simp [ρ]
  have r1 : ρ (FreeAlgebra.ι F 1) = !![1, 0; 1, 1] := by simp [ρ]
  have h' := congrFun (congrFun (congrArg ρ h) 0) 0
  simp only [map_sub, map_mul, map_add, map_one, map_zero, r0, r1, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val, Matrix.zero_apply] at h'
  norm_num at h'
  have h16 : (2 : F) ^ 4 = 0 := by linear_combination h'
  exact pow_ne_zero 4 (NeZero.ne (2 : F)) h16

/-- The example is not the algebra of a bilinear form. -/
theorem not_bilinear : ¬ IsBilinearFormType.{u, u, w} F (JP F) := by
  rintro ⟨A, _, _, V, _, _, _, _, f, hf, φ, hφ⟩
  have key : ∀ a b c b' c' : JP F, (((a * b) * c - a * (b * c)) * ((a * b) * c - a * (b * c)) * b')
      * c' = (((a * b) * c - a * (b * c)) * ((a * b) * c - a * (b * c))) * (b' * c') := by
    intro a b c b' c'
    apply φ.injective
    simp only [hφ, map_sub]
    exact BilAlg.assoc_sq hf (φ a) (φ b) (φ c) (φ b') (φ c') _ rfl
  have h := congrArg inc (key u1 h1 (hz _ (sym_sq 0) (piR_sq 0)) u1 (hz _ (sym_sq 1) (piR_sq 1)))
  simp only [inc_mul, map_sub, inc_u1, inc_h1, inc_hz, U1_H1, U1_H, H1_H, U1_Z, zero_mul,
    mul_zero, zero_sub, neg_mul_neg] at h
  rw [U_mul_self _ _ (by rw [(σR F).map_mul, sym_sq]), mul_comm (Z _ _ _), U1_Z] at h
  have h' := congrArg (fun X : Herm (σR F) => X.val 0 1) h
  simp only [U_H] at h'
  have c0 : (2⁻¹ : F) ≠ 0 := inv_ne_zero (NeZero.ne _)
  exact not_comm ((smul_eq_zero.1 (h'.trans rfl)).resolve_left c0)
end JP
end H2ALG
