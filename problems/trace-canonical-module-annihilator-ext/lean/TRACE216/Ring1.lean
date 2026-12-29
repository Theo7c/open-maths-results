import TRACE216.Canon2

/-! `R1 D = D[x,y]/(x,y)^3`, on the basis `1, x, y, x², xy, y²`. -/

namespace TRACE216

/-- `D[x,y]/(x,y)^3`: coordinates on `1, x, y, x², xy, y²` -/
@[ext] structure R1 (D : Type) where
  (a b c d e f : D)

namespace R1
variable {D : Type} [CommRing D]

/-- coordinates -/
def eqv : R1 D ≃ (Fin 6 → D) where
  toFun r := ![r.a, r.b, r.c, r.d, r.e, r.f]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

instance : Zero (R1 D) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One (R1 D) := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩
instance : Add (R1 D) := ⟨fun r s => ⟨r.a + s.a, r.b + s.b, r.c + s.c, r.d + s.d, r.e + s.e, r.f + s.f⟩⟩
instance : Neg (R1 D) := ⟨fun r => ⟨-r.a, -r.b, -r.c, -r.d, -r.e, -r.f⟩⟩
instance : Mul (R1 D) := ⟨fun r s => ⟨r.a * s.a, r.a * s.b + r.b * s.a, r.a * s.c + r.c * s.a,
  r.a * s.d + r.b * s.b + r.d * s.a, r.a * s.e + r.b * s.c + r.c * s.b + r.e * s.a,
  r.a * s.f + r.c * s.c + r.f * s.a⟩⟩

@[simp] lemma zero_def : (0 : R1 D) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
@[simp] lemma one_def : (1 : R1 D) = ⟨1, 0, 0, 0, 0, 0⟩ := rfl
@[simp] lemma add_def (r s : R1 D) :
  r + s = ⟨r.a + s.a, r.b + s.b, r.c + s.c, r.d + s.d, r.e + s.e, r.f + s.f⟩ := rfl
@[simp] lemma neg_def (r : R1 D) : -r = ⟨-r.a, -r.b, -r.c, -r.d, -r.e, -r.f⟩ := rfl
@[simp] lemma mul_def (r s : R1 D) : r * s = ⟨r.a * s.a, r.a * s.b + r.b * s.a,
  r.a * s.c + r.c * s.a, r.a * s.d + r.b * s.b + r.d * s.a,
  r.a * s.e + r.b * s.c + r.c * s.b + r.e * s.a, r.a * s.f + r.c * s.c + r.f * s.a⟩ := rfl

instance : CommRing (R1 D) where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- constants -/
def C : D →+* R1 D where
  toFun d := ⟨d, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp

instance : Algebra D (R1 D) := C.toAlgebra
lemma alg_def (d : D) : algebraMap D (R1 D) d = ⟨d, 0, 0, 0, 0, 0⟩ := rfl
@[simp] lemma smul_def (d : D) (r : R1 D) :
    d • r = ⟨d * r.a, d * r.b, d * r.c, d * r.d, d * r.e, d * r.f⟩ := by
  rw [Algebra.smul_def, alg_def]; ext <;> simp

/-- coordinates, linearly -/
def leqv : R1 D ≃ₗ[D] (Fin 6 → D) :=
  { eqv with
    map_add' := fun r s => by ext i; fin_cases i <;> rfl
    map_smul' := fun d r => by ext i; rw [smul_def]; fin_cases i <;> rfl }

instance : Module.Finite D (R1 D) := Module.Finite.equiv leqv.symm
instance : Module.Free D (R1 D) := Module.Free.of_equiv leqv.symm

/-- `x, y ↦ 0` -/
def aug : R1 D →ₐ[D] D where
  toFun r := r.a
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma aug_nil (t : D) (r : R1 D) (h : aug r = 0) :
    ∃ (n : ℕ) (q : R1 D), r ^ n = algebraMap D _ t * q := by
  refine ⟨3, 0, ?_⟩
  have h : r.a = 0 := h
  rw [mul_zero, pow_succ, pow_two]
  ext <;> simp [h]

/-- `x` -/
def X : R1 D := ⟨0, 1, 0, 0, 0, 0⟩
/-- `y` -/
def Y : R1 D := ⟨0, 0, 1, 0, 0, 0⟩

/-- the functional with given values on the basis -/
def fn (v0 v1 v2 v3 v4 v5 : D) : Om D (R1 D) := show R1 D →ₗ[D] D from
  { toFun := fun r => r.a * v0 + r.b * v1 + r.c * v2 + r.d * v3 + r.e * v4 + r.f * v5
    map_add' := fun r s => by simp; ring
    map_smul' := fun d r => by simp; ring }

@[simp] lemma fn_apply (v0 v1 v2 v3 v4 v5 : D) (r : R1 D) : fn v0 v1 v2 v3 v4 v5 r =
  r.a * v0 + r.b * v1 + r.c * v2 + r.d * v3 + r.e * v4 + r.f * v5 := rfl

lemma eq_fn (p : Om D (R1 D)) : ∃ v0 v1 v2 v3 v4 v5, p = fn v0 v1 v2 v3 v4 v5 := by
  refine ⟨p ⟨1,0,0,0,0,0⟩, p ⟨0,1,0,0,0,0⟩, p ⟨0,0,1,0,0,0⟩, p ⟨0,0,0,1,0,0⟩, p ⟨0,0,0,0,1,0⟩,
    p ⟨0,0,0,0,0,1⟩, Om.ext fun r => ?_⟩
  rw [fn_apply]
  simp only [← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

lemma smul_fn (r : R1 D) (v0 v1 v2 v3 v4 v5 : D) : r • fn v0 v1 v2 v3 v4 v5 =
    fn (r.a * v0 + r.b * v1 + r.c * v2 + r.d * v3 + r.e * v4 + r.f * v5)
      (r.a * v1 + r.b * v3 + r.c * v4) (r.a * v2 + r.b * v4 + r.c * v5)
      (r.a * v3) (r.a * v4) (r.a * v5) := by
  refine Om.ext fun s => ?_
  simp only [Om.smul_apply, fn_apply, mul_def]; ring

lemma fn_inj {v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5 : D}
    (h : fn v0 v1 v2 v3 v4 v5 = fn w0 w1 w2 w3 w4 w5) :
    v0 = w0 ∧ v1 = w1 ∧ v2 = w2 ∧ v3 = w3 ∧ v4 = w4 ∧ v5 = w5 := by
  have := fun r => DFunLike.congr_fun h r
  simp only [fn_apply] at this
  exact ⟨by simpa using this ⟨1,0,0,0,0,0⟩, by simpa using this ⟨0,1,0,0,0,0⟩,
    by simpa using this ⟨0,0,1,0,0,0⟩, by simpa using this ⟨0,0,0,1,0,0⟩,
    by simpa using this ⟨0,0,0,0,1,0⟩, by simpa using this ⟨0,0,0,0,0,1⟩⟩

lemma fn_sub (v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5 : D) :
    fn v0 v1 v2 v3 v4 v5 - fn w0 w1 w2 w3 w4 w5 =
      fn (v0 - w0) (v1 - w1) (v2 - w2) (v3 - w3) (v4 - w4) (v5 - w5) := by
  refine Om.ext fun s => ?_
  simp only [Om.sub_apply, fn_apply]; ring

lemma fn_add (v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5 : D) :
    fn v0 v1 v2 v3 v4 v5 + fn w0 w1 w2 w3 w4 w5 =
      fn (v0 + w0) (v1 + w1) (v2 + w2) (v3 + w3) (v4 + w4) (v5 + w5) := by
  refine Om.ext fun s => ?_
  simp only [Om.add_apply, fn_apply]; ring

lemma fn_zero : fn 0 0 0 0 0 0 = (0 : Om D (R1 D)) := Om.ext fun s => by simp

end R1
end TRACE216
