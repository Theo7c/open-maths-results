import H2ALG.Defs

/-! # The 15-dimensional algebra `JA`, by its multiplication table -/

namespace H2ALG
universe u
variable {F : Type u} [Field F]

/-! ## The table

The even part `S₀` has basis `1, z1, z2, W = [z1,m]`; the odd part `S₁` has basis
`m, N = z2 m + m z2, P = z1 z2 m + m z2 z1` (the paper's `w1 = W/4`, `n2 = N/2`, `t = -P/8`).
-/

/-- `x.y` for `x, y` even. -/
def dot₀ (x y : Fin 4 → F) : Fin 4 → F :=
  ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 2 * y 0, x 0 * y 3 + x 3 * y 0]
/-- `x.r` for `x` even, `r` odd: `z2.m = N/2`, `z1.N = P`. -/
def dot₁ (x : Fin 4 → F) (r : Fin 3 → F) : Fin 3 → F :=
  ![x 0 * r 0, x 0 * r 1 + 2⁻¹ * (x 2 * r 0), x 0 * r 2 + x 1 * r 1]
/-- `[x,y]` for `x, y` even: `[z2,W] = -2P`. -/
def br₀ (x y : Fin 4 → F) : Fin 3 → F := ![0, 0, -2 * (x 2 * y 3 - x 3 * y 2)]
/-- `[x,r]` for `x` even, `r` odd: `[z1,m] = W`. -/
def br₁ (x : Fin 4 → F) (r : Fin 3 → F) : Fin 4 → F := ![0, 0, 0, x 1 * r 0]

variable (F) in
/-- The 15-dimensional algebra: `(p, s, q, r)` stands for the matrix
`[[p, q + r], [q - r, s]]`, that is `e₁₁ ⊗ p + e₂₂ ⊗ s + h ⊗ q + k ⊗ r`. -/
def JA : Type u := (Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F) × (Fin 3 → F)

namespace JA
instance : AddCommGroup (JA F) :=
  inferInstanceAs (AddCommGroup ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F) × (Fin 3 → F)))
instance : Module F (JA F) :=
  inferInstanceAs (Module F ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F) × (Fin 3 → F)))

/-- The element of `JA` with the given entries. -/
def of (a b c : Fin 4 → F) (d : Fin 3 → F) : JA F := (a, b, c, d)
/-- Entries of an element of `JA`. -/
def p (x : JA F) := x.1
def s (x : JA F) := x.2.1
def q (x : JA F) := x.2.2.1
def r (x : JA F) := x.2.2.2

omit [Field F] in
theorem ext {x y : JA F} (p0 : x.p 0 = y.p 0) (p1 : x.p 1 = y.p 1) (p2 : x.p 2 = y.p 2) (p3 : x.p 3 = y.p 3)
    (s0 : x.s 0 = y.s 0) (s1 : x.s 1 = y.s 1) (s2 : x.s 2 = y.s 2) (s3 : x.s 3 = y.s 3)
    (q0 : x.q 0 = y.q 0) (q1 : x.q 1 = y.q 1) (q2 : x.q 2 = y.q 2) (q3 : x.q 3 = y.q 3)
    (r0 : x.r 0 = y.r 0) (r1 : x.r 1 = y.r 1) (r2 : x.r 2 = y.r 2) : x = y :=
  Prod.ext (funext fun i => by fin_cases i <;> assumption)
    (Prod.ext (funext fun i => by fin_cases i <;> assumption)
      (Prod.ext (funext fun i => by fin_cases i <;> assumption)
        (funext fun i => by fin_cases i <;> assumption)))

instance : One (JA F) := ⟨of ![1, 0, 0, 0] ![1, 0, 0, 0] 0 0⟩
instance : Mul (JA F) := ⟨fun x y =>
  (dot₀ x.p y.p + dot₀ x.q y.q - (2⁻¹ : F) • (br₁ x.q y.r + br₁ y.q x.r),
   dot₀ x.s y.s + dot₀ x.q y.q + (2⁻¹ : F) • (br₁ x.q y.r + br₁ y.q x.r),
   (2⁻¹ : F) • (dot₀ (x.p + x.s) y.q + dot₀ (y.p + y.s) x.q)
     + (4⁻¹ : F) • (br₁ (x.p - x.s) y.r + br₁ (y.p - y.s) x.r),
   (2⁻¹ : F) • (dot₁ (x.p + x.s) y.r + dot₁ (y.p + y.s) x.r)
     + (4⁻¹ : F) • (br₀ (x.p - x.s) y.q + br₀ (y.p - y.s) x.q))⟩

theorem mul_p (x y : JA F) : (x * y).p =
  dot₀ x.p y.p + dot₀ x.q y.q - (2⁻¹ : F) • (br₁ x.q y.r + br₁ y.q x.r) := rfl
theorem mul_s (x y : JA F) : (x * y).s =
  dot₀ x.s y.s + dot₀ x.q y.q + (2⁻¹ : F) • (br₁ x.q y.r + br₁ y.q x.r) := rfl
theorem mul_q (x y : JA F) : (x * y).q =
   (2⁻¹ : F) • (dot₀ (x.p + x.s) y.q + dot₀ (y.p + y.s) x.q)
     + (4⁻¹ : F) • (br₁ (x.p - x.s) y.r + br₁ (y.p - y.s) x.r) := rfl
theorem mul_r (x y : JA F) : (x * y).r =
   (2⁻¹ : F) • (dot₁ (x.p + x.s) y.r + dot₁ (y.p + y.s) x.r)
     + (4⁻¹ : F) • (br₀ (x.p - x.s) y.q + br₀ (y.p - y.s) x.q) := rfl
theorem add_p (x y : JA F) : (x + y).p = x.p + y.p := rfl
theorem add_s (x y : JA F) : (x + y).s = x.s + y.s := rfl
theorem add_q (x y : JA F) : (x + y).q = x.q + y.q := rfl
theorem add_r (x y : JA F) : (x + y).r = x.r + y.r := rfl
theorem smul_p (c : F) (x : JA F) : (c • x).p = c • x.p := rfl
theorem smul_s (c : F) (x : JA F) : (c • x).s = c • x.s := rfl
theorem smul_q (c : F) (x : JA F) : (c • x).q = c • x.q := rfl
theorem smul_r (c : F) (x : JA F) : (c • x).r = c • x.r := rfl
theorem zero_p : (0 : JA F).p = 0 := rfl
theorem zero_s : (0 : JA F).s = 0 := rfl
theorem zero_q : (0 : JA F).q = 0 := rfl
theorem zero_r : (0 : JA F).r = 0 := rfl
theorem one_p : (1 : JA F).p = ![1, 0, 0, 0] := rfl
theorem one_s : (1 : JA F).s = ![1, 0, 0, 0] := rfl
theorem one_q : (1 : JA F).q = 0 := rfl
theorem one_r : (1 : JA F).r = 0 := rfl
omit [Field F] in
theorem mk_p (a b c d) : p (of (F := F) a b c d) = a := rfl
omit [Field F] in
theorem mk_s (a b c d) : s (of (F := F) a b c d) = b := rfl
omit [Field F] in
theorem mk_q (a b c d) : q (of (F := F) a b c d) = c := rfl
omit [Field F] in
theorem mk_r (a b c d) : r (of (F := F) a b c d) = d := rfl

/-- Reduce an identity in `JA` to its 15 coordinates. -/
macro "ja_ext" : tactic => `(tactic|
  (apply JA.ext <;>
    simp only [mul_p, mul_s, mul_q, mul_r, add_p, add_s, add_q, add_r, smul_p, smul_s, smul_q,
      smul_r, zero_p, zero_s, zero_q, zero_r, one_p, one_s, one_q, one_r,
      mk_p, mk_s, mk_q, mk_r, dot₀, dot₁, br₀, br₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, Matrix.cons_val]))

theorem finrank : Module.finrank F (JA F) = 15 := by
  change Module.finrank F ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F) × (Fin 3 → F)) = 15
  simp

variable [h2 : NeZero (2 : F)]

theorem two_ne : (2 : F) ≠ 0 := NeZero.ne _
theorem four_ne : (4 : F) ≠ 0 := by
  have := mul_ne_zero (two_ne (F := F)) two_ne
  norm_num at this; exact this

protected theorem mul_comm (x y : JA F) : x * y = y * x := by ja_ext <;> ring
protected theorem one_mul (x : JA F) : 1 * x = x := by
  have := two_ne (F := F)
  have := four_ne (F := F)
  ja_ext <;> field_simp <;> try ring
omit h2 in
protected theorem mul_add (x y z : JA F) : x * (y + z) = x * y + x * z := by ja_ext <;> ring

instance : NonAssocCommRing (JA F) where
  __ := (inferInstance : AddCommGroup (JA F))
  mul := (· * ·)
  one := 1
  mul_comm := JA.mul_comm
  one_mul := JA.one_mul
  mul_one x := by rw [JA.mul_comm, JA.one_mul]
  left_distrib := JA.mul_add
  right_distrib x y z := by rw [JA.mul_comm, JA.mul_add, JA.mul_comm z x, JA.mul_comm z y]
  zero_mul x := by ja_ext <;> ring
  mul_zero x := by ja_ext <;> ring

instance : IsScalarTower F (JA F) (JA F) := ⟨fun c x y => by
  simp only [smul_eq_mul]; ja_ext <;> ring⟩
instance : SMulCommClass F (JA F) (JA F) := ⟨fun c x y => by
  simp only [smul_eq_mul]; ja_ext <;> ring⟩

end JA
end H2ALG
