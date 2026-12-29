import TRACE216.Canon2

/-! `R2 t = D[x,y]/(y², x²y, x³(x-t))`, on the basis `1, x, x², x³, y, xy`. -/

namespace TRACE216

/-- `D[x,y]/(y², x²y, x³(x-t))`: coordinates on `1, x, x², x³, y, xy` -/
@[ext] structure R2 {D : Type} (t : D) where
  (a b c d e f : D)

namespace R2
variable {D : Type} [CommRing D] {t : D}

/-- coordinates -/
def eqv : R2 t ≃ (Fin 6 → D) where
  toFun r := ![r.a, r.b, r.c, r.d, r.e, r.f]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

instance : Zero (R2 t) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One (R2 t) := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩
instance : Add (R2 t) := ⟨fun r s => ⟨r.a + s.a, r.b + s.b, r.c + s.c, r.d + s.d, r.e + s.e, r.f + s.f⟩⟩
instance : Neg (R2 t) := ⟨fun r => ⟨-r.a, -r.b, -r.c, -r.d, -r.e, -r.f⟩⟩
instance : Mul (R2 t) := ⟨fun r s => ⟨r.a * s.a, r.a * s.b + r.b * s.a,
  r.a * s.c + r.b * s.b + r.c * s.a,
  r.a * s.d + r.b * s.c + r.c * s.b + r.d * s.a + t * (r.b * s.d + r.c * s.c + r.d * s.b)
    + t ^ 2 * (r.c * s.d + r.d * s.c) + t ^ 3 * (r.d * s.d),
  r.a * s.e + r.e * s.a, r.a * s.f + r.f * s.a + r.b * s.e + r.e * s.b⟩⟩

@[simp] lemma zero_def : (0 : R2 t) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
@[simp] lemma one_def : (1 : R2 t) = ⟨1, 0, 0, 0, 0, 0⟩ := rfl
@[simp] lemma add_def (r s : R2 t) :
  r + s = ⟨r.a + s.a, r.b + s.b, r.c + s.c, r.d + s.d, r.e + s.e, r.f + s.f⟩ := rfl
@[simp] lemma neg_def (r : R2 t) : -r = ⟨-r.a, -r.b, -r.c, -r.d, -r.e, -r.f⟩ := rfl
@[simp] lemma mul_def (r s : R2 t) : r * s = ⟨r.a * s.a, r.a * s.b + r.b * s.a,
  r.a * s.c + r.b * s.b + r.c * s.a,
  r.a * s.d + r.b * s.c + r.c * s.b + r.d * s.a + t * (r.b * s.d + r.c * s.c + r.d * s.b)
    + t ^ 2 * (r.c * s.d + r.d * s.c) + t ^ 3 * (r.d * s.d),
  r.a * s.e + r.e * s.a, r.a * s.f + r.f * s.a + r.b * s.e + r.e * s.b⟩ := rfl

instance : CommRing (R2 t) where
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
def C : D →+* R2 t where
  toFun d := ⟨d, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp

instance : Algebra D (R2 t) := C.toAlgebra
lemma alg_def (d : D) : algebraMap D (R2 t) d = ⟨d, 0, 0, 0, 0, 0⟩ := rfl
@[simp] lemma smul_def (d : D) (r : R2 t) :
    d • r = ⟨d * r.a, d * r.b, d * r.c, d * r.d, d * r.e, d * r.f⟩ := by
  rw [Algebra.smul_def, alg_def]; ext <;> simp

/-- coordinates, linearly -/
def leqv : R2 t ≃ₗ[D] (Fin 6 → D) :=
  { eqv with
    map_add' := fun r s => by ext i; fin_cases i <;> rfl
    map_smul' := fun d r => by ext i; rw [smul_def]; fin_cases i <;> rfl }

instance : Module.Finite D (R2 t) := Module.Finite.equiv leqv.symm
instance : Module.Free D (R2 t) := Module.Free.of_equiv leqv.symm

/-- `x, y ↦ 0` -/
def aug : R2 t →ₐ[D] D where
  toFun r := r.a
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma aug_nil (r : R2 t) (h : aug r = 0) :
    ∃ (n : ℕ) (q : R2 t), r ^ n = algebraMap D _ t * q := by
  have h : r.a = 0 := h
  refine ⟨4, ⟨0, 0, 0, (r * r).c * (r * r).c + 2 * t * (r * r).c * (r * r).d
    + t ^ 2 * (r * r).d * (r * r).d, 0, 0⟩, ?_⟩
  have h1 : (r * r).a = 0 := by simp [h]
  have h2 : (r * r).b = 0 := by simp [h]
  have h3 : (r * r).e = 0 := by simp [h]
  rw [show r ^ 4 = (r * r) * (r * r) by ring]
  generalize r * r = s at *
  rw [alg_def, mul_def, mul_def]
  ext <;> simp only [h1, h2, h3] <;> ring

/-- `x` -/
def X : R2 t := ⟨0, 1, 0, 0, 0, 0⟩
/-- `y` -/
def Y : R2 t := ⟨0, 0, 0, 0, 1, 0⟩

/-- the functional with given values on the basis -/
def fn (v0 v1 v2 v3 v4 v5 : D) : Om D (R2 t) := show R2 t →ₗ[D] D from
  { toFun := fun r => r.a * v0 + r.b * v1 + r.c * v2 + r.d * v3 + r.e * v4 + r.f * v5
    map_add' := fun r s => by simp; ring
    map_smul' := fun d r => by simp; ring }

@[simp] lemma fn_apply (v0 v1 v2 v3 v4 v5 : D) (r : R2 t) : fn v0 v1 v2 v3 v4 v5 r =
  r.a * v0 + r.b * v1 + r.c * v2 + r.d * v3 + r.e * v4 + r.f * v5 := rfl

lemma eq_fn (p : Om D (R2 t)) : ∃ v0 v1 v2 v3 v4 v5, p = fn v0 v1 v2 v3 v4 v5 := by
  refine ⟨p ⟨1,0,0,0,0,0⟩, p ⟨0,1,0,0,0,0⟩, p ⟨0,0,1,0,0,0⟩, p ⟨0,0,0,1,0,0⟩, p ⟨0,0,0,0,1,0⟩,
    p ⟨0,0,0,0,0,1⟩, Om.ext fun r => ?_⟩
  rw [fn_apply]
  simp only [← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

lemma smul_fn (r : R2 t) (v0 v1 v2 v3 v4 v5 : D) : r • fn v0 v1 v2 v3 v4 v5 =
    fn (t := t) (r.a * v0 + r.b * v1 + r.c * v2 + r.d * v3 + r.e * v4 + r.f * v5)
      (r.a * v1 + r.b * v2 + (r.c + t * r.d) * v3 + r.e * v5)
      (r.a * v2 + (r.b + t * r.c + t ^ 2 * r.d) * v3)
      ((r.a + t * r.b + t ^ 2 * r.c + t ^ 3 * r.d) * v3) (r.a * v4 + r.b * v5) (r.a * v5) := by
  refine Om.ext fun s => ?_
  simp only [Om.smul_apply, fn_apply, mul_def]; ring

lemma fn_inj {v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5 : D}
    (h : fn (t := t) v0 v1 v2 v3 v4 v5 = fn w0 w1 w2 w3 w4 w5) :
    v0 = w0 ∧ v1 = w1 ∧ v2 = w2 ∧ v3 = w3 ∧ v4 = w4 ∧ v5 = w5 := by
  have := fun r => DFunLike.congr_fun h r
  simp only [fn_apply] at this
  exact ⟨by simpa using this ⟨1,0,0,0,0,0⟩, by simpa using this ⟨0,1,0,0,0,0⟩,
    by simpa using this ⟨0,0,1,0,0,0⟩, by simpa using this ⟨0,0,0,1,0,0⟩,
    by simpa using this ⟨0,0,0,0,1,0⟩, by simpa using this ⟨0,0,0,0,0,1⟩⟩

lemma fn_sub (v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5 : D) :
    fn (t := t) v0 v1 v2 v3 v4 v5 - fn w0 w1 w2 w3 w4 w5 =
      fn (v0 - w0) (v1 - w1) (v2 - w2) (v3 - w3) (v4 - w4) (v5 - w5) := by
  refine Om.ext fun s => ?_
  simp only [Om.sub_apply, fn_apply]; ring

lemma fn_add (v0 v1 v2 v3 v4 v5 w0 w1 w2 w3 w4 w5 : D) :
    fn (t := t) v0 v1 v2 v3 v4 v5 + fn w0 w1 w2 w3 w4 w5 =
      fn (v0 + w0) (v1 + w1) (v2 + w2) (v3 + w3) (v4 + w4) (v5 + w5) := by
  refine Om.ext fun s => ?_
  simp only [Om.add_apply, fn_apply]; ring

lemma fn_zero : fn 0 0 0 0 0 0 = (0 : Om D (R2 t)) := Om.ext fun s => by simp

end R2
end TRACE216
