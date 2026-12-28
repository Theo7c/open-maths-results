import H2ALG.Defs

/-! # The 16-dimensional associative algebra with involution -/

namespace H2ALG
universe u
variable (F : Type u) [Field F]

/-- The free associative algebra on `a, b, m` (the paper's `z1, z2, m`) modulo monomials with
a repeated letter. Basis, in order:
`1, a, b, m, ab, ba, am, ma, bm, mb, abm, amb, bam, bma, mab, mba`. -/
def A16 : Type u := Fin 16 → F

namespace A16
instance : AddCommGroup (A16 F) := inferInstanceAs (AddCommGroup (Fin 16 → F))
instance : Module F (A16 F) := inferInstanceAs (Module F (Fin 16 → F))
variable {F}
omit [Field F] in
theorem ext {x y : A16 F} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5) (h6 : x 6 = y 6) (h7 : x 7 = y 7) (h8 : x 8 = y 8) (h9 : x 9 = y 9) (h10 : x 10 = y 10) (h11 : x 11 = y 11) (h12 : x 12 = y 12) (h13 : x 13 = y 13) (h14 : x 14 = y 14) (h15 : x 15 = y 15) : x = y := by
  funext i; fin_cases i <;> assumption
instance : One (A16 F) := ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
/-- The coefficient of a word in a product is the sum over the ways of cutting the word. -/
instance : Mul (A16 F) := ⟨fun x y => ![
  x 0 * y 0,
  x 0 * y 1 + x 1 * y 0,
  x 0 * y 2 + x 2 * y 0,
  x 0 * y 3 + x 3 * y 0,
  x 0 * y 4 + x 1 * y 2 + x 4 * y 0,
  x 0 * y 5 + x 2 * y 1 + x 5 * y 0,
  x 0 * y 6 + x 1 * y 3 + x 6 * y 0,
  x 0 * y 7 + x 3 * y 1 + x 7 * y 0,
  x 0 * y 8 + x 2 * y 3 + x 8 * y 0,
  x 0 * y 9 + x 3 * y 2 + x 9 * y 0,
  x 0 * y 10 + x 1 * y 8 + x 4 * y 3 + x 10 * y 0,
  x 0 * y 11 + x 1 * y 9 + x 6 * y 2 + x 11 * y 0,
  x 0 * y 12 + x 2 * y 6 + x 5 * y 3 + x 12 * y 0,
  x 0 * y 13 + x 2 * y 7 + x 8 * y 1 + x 13 * y 0,
  x 0 * y 14 + x 3 * y 4 + x 7 * y 2 + x 14 * y 0,
  x 0 * y 15 + x 3 * y 5 + x 9 * y 1 + x 15 * y 0]⟩
theorem mul_0 (x y : A16 F) : (x * y) 0 = x 0 * y 0 := rfl
theorem mul_1 (x y : A16 F) : (x * y) 1 = x 0 * y 1 + x 1 * y 0 := rfl
theorem mul_2 (x y : A16 F) : (x * y) 2 = x 0 * y 2 + x 2 * y 0 := rfl
theorem mul_3 (x y : A16 F) : (x * y) 3 = x 0 * y 3 + x 3 * y 0 := rfl
theorem mul_4 (x y : A16 F) : (x * y) 4 = x 0 * y 4 + x 1 * y 2 + x 4 * y 0 := rfl
theorem mul_5 (x y : A16 F) : (x * y) 5 = x 0 * y 5 + x 2 * y 1 + x 5 * y 0 := rfl
theorem mul_6 (x y : A16 F) : (x * y) 6 = x 0 * y 6 + x 1 * y 3 + x 6 * y 0 := rfl
theorem mul_7 (x y : A16 F) : (x * y) 7 = x 0 * y 7 + x 3 * y 1 + x 7 * y 0 := rfl
theorem mul_8 (x y : A16 F) : (x * y) 8 = x 0 * y 8 + x 2 * y 3 + x 8 * y 0 := rfl
theorem mul_9 (x y : A16 F) : (x * y) 9 = x 0 * y 9 + x 3 * y 2 + x 9 * y 0 := rfl
theorem mul_10 (x y : A16 F) : (x * y) 10 = x 0 * y 10 + x 1 * y 8 + x 4 * y 3 + x 10 * y 0 := rfl
theorem mul_11 (x y : A16 F) : (x * y) 11 = x 0 * y 11 + x 1 * y 9 + x 6 * y 2 + x 11 * y 0 := rfl
theorem mul_12 (x y : A16 F) : (x * y) 12 = x 0 * y 12 + x 2 * y 6 + x 5 * y 3 + x 12 * y 0 := rfl
theorem mul_13 (x y : A16 F) : (x * y) 13 = x 0 * y 13 + x 2 * y 7 + x 8 * y 1 + x 13 * y 0 := rfl
theorem mul_14 (x y : A16 F) : (x * y) 14 = x 0 * y 14 + x 3 * y 4 + x 7 * y 2 + x 14 * y 0 := rfl
theorem mul_15 (x y : A16 F) : (x * y) 15 = x 0 * y 15 + x 3 * y 5 + x 9 * y 1 + x 15 * y 0 := rfl
theorem one_0 : (1 : A16 F) 0 = 1 := rfl
theorem one_1 : (1 : A16 F) 1 = 0 := rfl
theorem one_2 : (1 : A16 F) 2 = 0 := rfl
theorem one_3 : (1 : A16 F) 3 = 0 := rfl
theorem one_4 : (1 : A16 F) 4 = 0 := rfl
theorem one_5 : (1 : A16 F) 5 = 0 := rfl
theorem one_6 : (1 : A16 F) 6 = 0 := rfl
theorem one_7 : (1 : A16 F) 7 = 0 := rfl
theorem one_8 : (1 : A16 F) 8 = 0 := rfl
theorem one_9 : (1 : A16 F) 9 = 0 := rfl
theorem one_10 : (1 : A16 F) 10 = 0 := rfl
theorem one_11 : (1 : A16 F) 11 = 0 := rfl
theorem one_12 : (1 : A16 F) 12 = 0 := rfl
theorem one_13 : (1 : A16 F) 13 = 0 := rfl
theorem one_14 : (1 : A16 F) 14 = 0 := rfl
theorem one_15 : (1 : A16 F) 15 = 0 := rfl
theorem add_apply (x y : A16 F) (i) : (x + y) i = x i + y i := rfl
theorem smul_apply (c : F) (x : A16 F) (i) : (c • x) i = c * x i := rfl
theorem zero_apply (i) : (0 : A16 F) i = 0 := rfl

/-- Reduce an identity in `A16` to its 16 coordinates. -/
macro "a16" : tactic => `(tactic|
  (apply A16.ext <;> simp only [add_apply, smul_apply, zero_apply, mul_0, mul_1, mul_2, mul_3, mul_4, mul_5, mul_6, mul_7, mul_8, mul_9, mul_10, mul_11, mul_12, mul_13, mul_14, mul_15, one_0, one_1, one_2, one_3, one_4, one_5, one_6, one_7, one_8, one_9, one_10, one_11, one_12, one_13, one_14, one_15] <;> ring))

instance : Ring (A16 F) where
  __ := (inferInstance : AddCommGroup (A16 F))
  mul := (· * ·)
  one := 1
  zero_mul x := by a16
  mul_zero x := by a16
  one_mul x := by a16
  mul_one x := by a16
  left_distrib x y z := by a16
  right_distrib x y z := by a16
  mul_assoc x y z := by a16

instance : Algebra F (A16 F) :=
  Algebra.ofModule (fun c x y => by a16) (fun c x y => by a16)

theorem finrank : Module.finrank F (A16 F) = 16 := by
  change Module.finrank F (Fin 16 → F) = 16
  simp

/-- The involution fixing `a, b` and sending `m` to `-m`: it reverses words. -/
def invFun (x : A16 F) : A16 F := ![x 0, x 1, x 2, -x 3, x 5, x 4, -x 7, -x 6, -x 9, -x 8, -x 15, -x 13, -x 14, -x 11, -x 12, -x 10]
theorem inv_0 (x : A16 F) : invFun x 0 = x 0 := rfl
theorem inv_1 (x : A16 F) : invFun x 1 = x 1 := rfl
theorem inv_2 (x : A16 F) : invFun x 2 = x 2 := rfl
theorem inv_3 (x : A16 F) : invFun x 3 = -x 3 := rfl
theorem inv_4 (x : A16 F) : invFun x 4 = x 5 := rfl
theorem inv_5 (x : A16 F) : invFun x 5 = x 4 := rfl
theorem inv_6 (x : A16 F) : invFun x 6 = -x 7 := rfl
theorem inv_7 (x : A16 F) : invFun x 7 = -x 6 := rfl
theorem inv_8 (x : A16 F) : invFun x 8 = -x 9 := rfl
theorem inv_9 (x : A16 F) : invFun x 9 = -x 8 := rfl
theorem inv_10 (x : A16 F) : invFun x 10 = -x 15 := rfl
theorem inv_11 (x : A16 F) : invFun x 11 = -x 13 := rfl
theorem inv_12 (x : A16 F) : invFun x 12 = -x 14 := rfl
theorem inv_13 (x : A16 F) : invFun x 13 = -x 11 := rfl
theorem inv_14 (x : A16 F) : invFun x 14 = -x 12 := rfl
theorem inv_15 (x : A16 F) : invFun x 15 = -x 10 := rfl

/-- `invFun` as an involution. -/
def inv : Involution F (A16 F) where
  toFun :=
    { toFun := invFun
      map_add' := fun x y => by
        apply A16.ext <;> simp only [add_apply, inv_0, inv_1, inv_2, inv_3, inv_4, inv_5, inv_6, inv_7, inv_8, inv_9, inv_10, inv_11, inv_12, inv_13, inv_14, inv_15] <;> ring
      map_smul' := fun c x => by
        apply A16.ext <;> simp only [smul_apply, RingHom.id_apply, inv_0, inv_1, inv_2, inv_3, inv_4, inv_5, inv_6, inv_7, inv_8, inv_9, inv_10, inv_11, inv_12, inv_13, inv_14, inv_15] <;> ring }
  map_mul x y := by
    change invFun (x * y) = invFun y * invFun x
    apply A16.ext <;> simp only [mul_0, mul_1, mul_2, mul_3, mul_4, mul_5, mul_6, mul_7, mul_8, mul_9, mul_10, mul_11, mul_12, mul_13, mul_14, mul_15, inv_0, inv_1, inv_2, inv_3, inv_4, inv_5, inv_6, inv_7, inv_8, inv_9, inv_10, inv_11, inv_12, inv_13, inv_14, inv_15] <;> ring
  invol x := by
    change invFun (invFun x) = x
    apply A16.ext <;> simp only [inv_0, inv_1, inv_2, inv_3, inv_4, inv_5, inv_6, inv_7, inv_8, inv_9, inv_10, inv_11, inv_12, inv_13, inv_14, inv_15] <;> ring

end A16
end H2ALG
