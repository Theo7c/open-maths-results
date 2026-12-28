import MSM.Sum

/-! The parameters of Theorem D as powers of two, and the inequalities between them. -/

namespace MSM

/-- `K = 2^k = 1/h`. -/
noncomputable def KK (k : ℕ) : ℝ := (2 : ℝ) ^ (k : ℤ)
/-- `σ = 2^(k-p)`. -/
noncomputable def sg (p k : ℕ) : ℝ := (2 : ℝ) ^ ((k : ℤ) - p)
/-- `m = 2^(2k-p)`. -/
noncomputable def mm (p k : ℕ) : ℝ := (2 : ℝ) ^ (2 * (k : ℤ) - p)

/-- Range of the parameters in Theorem D. -/
structure Good (p k : ℕ) : Prop where
  a : 20 ≤ p
  b : p < 3 * k
  c : 5 * k ≤ 2 * p

/-- All relations between the parameters that the proof uses. -/
structure Rel (p k : ℕ) : Prop where
  hpos : 0 < h k
  Kpos : 0 < KK k
  spos : 0 < sg p k
  mpos : 0 < mm p k
  epos : 0 < eps p
  hK : h k * KK k = 1
  mh : mm p k * h k = sg p k
  sK : sg p k * KK k = mm p k
  eK : eps p * KK k = sg p k
  m16 : 16 * mm p k ≤ 1
  em : 256 * eps p ≤ mm p k * mm p k
  hm : 256 * h k ≤ mm p k * KK k
  h128 : 128 * h k ≤ 1
  X1 : mm p k * mm p k * KK k ≤ 1
  K128 : 128 ≤ KK k
  s1 : 2048 * sg p k ≤ 1

variable {p k : ℕ}

theorem Good.rel (G : Good p k) : Rel p k := by
  obtain ⟨a, b, c⟩ := G
  have hK : h k * KK k = 1 := by
    unfold h KK; rw [← zpow_add₀ two_ne_zero]; simp
  have mh : mm p k * h k = sg p k := by
    unfold h mm sg; rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  have sK : sg p k * KK k = mm p k := by
    unfold sg mm KK; rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  have eK : eps p * KK k = sg p k := by
    unfold sg eps KK; rw [← zpow_add₀ two_ne_zero]; congr 1; ring
  have hpos : 0 < h k := two_zpow_pos _
  have mpos : 0 < mm p k := two_zpow_pos _
  have m16 : 16 * mm p k ≤ 1 := by
    have : (2 : ℝ) ^ ((4 : ℤ) + (2 * (k : ℤ) - p)) ≤ 2 ^ (0 : ℤ) := two_zpow_le.2 (by omega)
    rw [zpow_add₀ two_ne_zero, zpow_zero, show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at this
    exact this
  have h128 : 128 * h k ≤ 1 := by
    have : (2 : ℝ) ^ ((7 : ℤ) + (-(k : ℤ))) ≤ 2 ^ (0 : ℤ) := two_zpow_le.2 (by omega)
    rw [zpow_add₀ two_ne_zero, zpow_zero, show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num] at this
    exact this
  refine ⟨hpos, two_zpow_pos _, two_zpow_pos _, mpos, two_zpow_pos _, hK, mh, sK, eK, m16, ?_, ?_, h128, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ ((8 : ℤ) + (-(p : ℤ))) ≤ 2 ^ ((2 * (k : ℤ) - p) + (2 * (k : ℤ) - p)) := two_zpow_le.2 (by omega)
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (8 : ℤ) = 256 by norm_num] at this
    exact this
  · have : (2 : ℝ) ^ ((8 : ℤ) + (-(k : ℤ))) ≤ 2 ^ ((2 * (k : ℤ) - p) + (k : ℤ)) := two_zpow_le.2 (by omega)
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (8 : ℤ) = 256 by norm_num] at this
    exact this
  · have : (2 : ℝ) ^ ((2 * (k : ℤ) - p) + (2 * (k : ℤ) - p) + (k : ℤ)) ≤ 2 ^ (0 : ℤ) := two_zpow_le.2 (by omega)
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_zero] at this
    exact this
  · have : (2 : ℝ) ^ (7 : ℤ) ≤ 2 ^ (k : ℤ) := two_zpow_le.2 (by omega)
    rw [show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num] at this
    exact this
  · rw [← mh]; nlinarith

theorem δ_eq : δ p k = 5 / 8 * sg p k := rfl

theorem div_h (G : Good p k) (a : ℝ) : a / h k = a * KK k := by
  have := G.rel.hK; have := G.rel.hpos
  rw [div_eq_iff this.ne']; linear_combination -a * G.rel.hK

theorem isFloat_small (hp : 20 ≤ p) (a t : ℤ) (ha : |a| ≤ 1000) : IsFloat p ((a : ℝ) * 2 ^ t) := by
  refine ⟨a, t, ha.trans_lt ?_, rfl⟩
  calc (1000 : ℤ) < 2 ^ 20 := by norm_num
    _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp

theorem isFloat_zpow (hp : 20 ≤ p) (t : ℤ) : IsFloat p ((2 : ℝ) ^ t) := by
  simpa using isFloat_small hp 1 t (by norm_num)

theorem isFloat_int (hp : 20 ≤ p) (a : ℤ) (ha : |a| ≤ 1000) : IsFloat p (a : ℝ) := by
  simpa using isFloat_small hp a 0 ha

theorem isFloat_one (hp : 20 ≤ p) : IsFloat p (1 : ℝ) := by simpa using isFloat_int hp 1 (by norm_num)
theorem isFloat_three (hp : 20 ≤ p) : IsFloat p (3 : ℝ) := by simpa using isFloat_int hp 3 (by norm_num)

theorem δ3_eq : 3 * δ p k = ((15 : ℤ) : ℝ) * 2 ^ ((k : ℤ) - p - 3) := by
  rw [δ_eq, sg, zpow_sub₀ two_ne_zero _ 3]; norm_num; ring
theorem δ1_eq : δ p k = ((5 : ℤ) : ℝ) * 2 ^ ((k : ℤ) - p - 3) := by
  rw [δ_eq, sg, zpow_sub₀ two_ne_zero _ 3]; norm_num; ring

theorem isFloat_δ (hp : 20 ≤ p) : IsFloat p (δ p k) := by rw [δ1_eq]; exact isFloat_small hp 5 _ (by norm_num)
theorem isFloat_3δ (hp : 20 ≤ p) : IsFloat p (3 * δ p k) := by rw [δ3_eq]; exact isFloat_small hp 15 _ (by norm_num)

/-- Entries of the data are floats. -/
theorem isFloat_A (hp : 20 ≤ p) (i j : Fin 3) : IsFloat p (A₀ k i j) := by
  have := isFloat_one hp
  have := isFloat_zero (p := p)
  have : IsFloat p (h k) := isFloat_zpow hp _
  fin_cases i <;> fin_cases j <;> assumption
theorem isFloat_u (hp : 20 ≤ p) (i : Fin 3) : IsFloat p (u₀ p k i) := by
  have := isFloat_one hp
  have := isFloat_zero (p := p)
  have := isFloat_δ (k := k) hp
  fin_cases i <;> assumption
theorem isFloat_v (hp : 20 ≤ p) (i : Fin 3) : IsFloat p (v₀ i) := by
  have := isFloat_three hp
  have := isFloat_zero (p := p)
  fin_cases i <;> assumption
theorem isFloat_b (hp : 20 ≤ p) (i : Fin 3) : IsFloat p (b₀ p k i) := by
  have := isFloat_three hp
  have : IsFloat p (h k) := isFloat_zpow hp _
  have := isFloat_3δ (k := k) hp
  fin_cases i <;> assumption

/-- Powers of two that occur as spacings and ends of binades. -/
theorem two_mul_zpow (t : ℤ) : (2 : ℝ) ^ (t + 1) = 2 * 2 ^ t := by rw [zpow_add₀ two_ne_zero, zpow_one]; ring

theorem U_eq : (2 : ℝ) ^ (4 + 3 * (k : ℤ) - 2 * p) = 16 * (mm p k * sg p k) := by
  unfold mm sg
  rw [← zpow_add₀ two_ne_zero, show 4 + 3 * (k : ℤ) - 2 * p = 4 + (2 * (k : ℤ) - p + ((k : ℤ) - p)) by ring,
    zpow_add₀ two_ne_zero]
  norm_num
theorem lo_eq : (2 : ℝ) ^ (4 + 3 * (k : ℤ) - 2 * p + p - 1) = 8 * (mm p k * KK k) := by
  unfold mm KK
  rw [← zpow_add₀ two_ne_zero, show 4 + 3 * (k : ℤ) - 2 * p + p - 1 = 3 + (2 * (k : ℤ) - p + (k : ℤ)) by ring,
    zpow_add₀ two_ne_zero]
  norm_num
theorem hi_eq : (2 : ℝ) ^ (4 + 3 * (k : ℤ) - 2 * p + p) = 16 * (mm p k * KK k) := by
  unfold mm KK
  rw [← zpow_add₀ two_ne_zero, show 4 + 3 * (k : ℤ) - 2 * p + p = 4 + (2 * (k : ℤ) - p + (k : ℤ)) by ring,
    zpow_add₀ two_ne_zero]
  norm_num

/-- Numbers on the grid `16mσ` below `16mK` are floats. -/
theorem isFloat_U {x : ℝ} (hx : Grid (4 + 3 * (k : ℤ) - 2 * p) x) (h : |x| < 16 * (mm p k * KK k)) : IsFloat p x :=
  hx.isFloat (by rw [hi_eq]; exact h)
/-- Floats of size at least `8mK` lie on the grid `16mσ`. -/
theorem grid_U {x : ℝ} (hx : IsFloat p x) (h : 8 * (mm p k * KK k) ≤ |x|) : Grid (4 + 3 * (k : ℤ) - 2 * p) x :=
  hx.grid (by rw [lo_eq]; exact h)
/-- Rounding in the binade `[8mK, 16mK)`. -/
theorem fl_U {x y : ℝ} (hy : Grid (4 + 3 * (k : ℤ) - 2 * p) y) (h1 : 8 * (mm p k * KK k) ≤ x)
    (h2 : x < 16 * (mm p k * KK k)) (h0 : 0 < x) (h : |x - y| < 8 * (mm p k * sg p k)) : fl p x = y :=
  fl_near _ hy (by rw [lo_eq, abs_of_pos h0]; exact h1) (by rw [hi_eq, abs_of_pos h0]; exact h2)
    (by rw [U_eq]; linarith)

end MSM
