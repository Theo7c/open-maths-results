import MSM.Solves
import MSM.Bounds

/-! Steps 3 to 8: the trace of every run on the family of Theorem D. -/

namespace MSM

open Matrix

variable {p k : ℕ}

/-- `3 - θ` is a float. -/
theorem isFloat_sub3 (hp : 20 ≤ p) {θ : ℝ} (hθ : IsFloat p θ) (h1 : 3 < θ) (h2 : θ < 4) : IsFloat p (3 - θ) := by
  have g : Grid (2 - (p : ℤ)) θ := hθ.grid (by
    rw [show 2 - (p : ℤ) + p - 1 = 1 by ring, zpow_one, abs_of_pos (by linarith)]; linarith)
  have g3 : Grid (2 - (p : ℤ)) (3 : ℝ) := by simpa using (grid_mk 3 0).mono (show 2 - (p : ℤ) ≤ 0 by omega)
  refine (g3.sub g).isFloat ?_
  rw [show 2 - (p : ℤ) + p = 2 by ring, abs_lt]; norm_num; constructor <;> linarith

theorem isFloat_beta (G : Good p k) : IsFloat p (1 - 3 * mm p k) := by
  have R := G.rel; have := R.m16; have := R.mpos; have := G.a; have := G.b
  have g1 : Grid (-(p : ℤ)) (1 : ℝ) := by simpa using grid_zpow (show -(p : ℤ) ≤ 0 by omega)
  have g2 : Grid (-(p : ℤ)) (3 * mm p k) := by
    simpa [mm] using (grid_mk 3 (2 * (k : ℤ) - p)).mono (show -(p : ℤ) ≤ 2 * (k : ℤ) - p by omega)
  refine (g1.sub g2).isFloat ?_
  rw [neg_add_cancel, zpow_zero, abs_lt]; constructor <;> linarith

/-- Second component of Step 4. -/
theorem step4_mid (G : Good p k) {θ : ℝ} (h1 : 9 * mm p k < θ - 3) (h2 : θ - 3 < 11.1 * mm p k) :
    fl p (3 * δ p k - fl p (δ p k * θ)) = -(fl p (δ p k * θ) - 3 * δ p k) := by
  have R := G.rel; have m16 := R.m16; have mp := R.mpos; have sp := R.spos
  have := G.a; have := G.b; have := G.c
  have hp : 1 ≤ p := by omega
  obtain ⟨q1, q2⟩ := q_bounds R h1 h2
  have q3 : mm p k * sg p k ≤ 1 / 16 * sg p k := mul_le_mul_of_nonneg_right (by linarith) sp.le
  have g : Grid ((k : ℤ) + 1 - 2 * p) (fl p (δ p k * θ)) := (isFloat_fl hp _).grid (by
    rw [show (k : ℤ) + 1 - 2 * p + p - 1 = k - p by ring]
    change sg p k ≤ _
    rw [δ_eq] at *
    rw [abs_of_pos (by linarith)]; linarith)
  have g3 : Grid ((k : ℤ) + 1 - 2 * p) (3 * δ p k) := by
    rw [δ3_eq]; exact (grid_mk 15 _).mono (by omega)
  rw [neg_sub]
  refine fl_float ((g3.sub g).isFloat ?_)
  rw [show (k : ℤ) + 1 - 2 * p + p = k - p + 1 by ring, two_mul_zpow]
  change _ < 2 * sg p k
  rw [abs_lt]; constructor <;> linarith

/-- Step 5. -/
theorem solve_w (G : Good p k) {q t : ℝ} {d w : Fin 3 → ℝ} (d0 : d 0 = h k) (d1 : d 1 = -q) (d2 : d 2 = -t)
    (hf : ∀ i, IsFloat p (d i)) (q1 : 0 < q) (q2 : q < 7 * (mm p k * sg p k)) (h1 : 9 * mm p k < t)
    (h2 : t < 11.1 * mm p k) (H : IsSolve p 1 (A₀ k) d w) :
    w 0 = 1 ∧ w 1 = t * KK k ∧ w 2 = -(t * KK k) := by
  obtain ⟨e2, e1, s, hs, e0⟩ := solveA G hf H
  have R := G.rel; have mp := R.mpos; have sp := R.spos; have hpos := R.hpos; have Kp := R.Kpos; have hm := R.hm
  have := G.a; have := G.b; have := G.c
  have ft : IsFloat p t := by have := (hf 2).neg; rwa [d2, neg_neg] at this
  have ftK : IsFloat p (t * KK k) := isFloat_mulK ft
  have b1 : 9 * (mm p k * KK k) < t * KK k := by nlinarith
  have b2 : t * KK k < 11.1 * (mm p k * KK k) := by nlinarith
  have mK : 0 < mm p k * KK k := mul_pos mp Kp
  have b3 : mm p k * sg p k ≤ mm p k * KK k / 256 := by
    have : 256 * sg p k ≤ KK k := by linarith [R.s1, R.K128]
    nlinarith
  have gt : Grid (4 + 3 * (k : ℤ) - 2 * p) (t * KK k) := grid_U ftK (by
    rw [abs_of_pos (by linarith)]; linarith)
  have gh : Grid (4 + 3 * (k : ℤ) - 2 * p) (h k) := grid_zpow (by omega)
  have ms : 0 < mm p k * sg p k := mul_pos mp sp
  rw [d2, neg_mul, fl_float ftK.neg] at e2
  rw [d1, e2, neg_neg] at e1
  have e1 : w 1 = t * KK k := by
    rw [e1]
    refine fl_U gt ?_ ?_ ?_ ?_
    · linarith
    · linarith
    · linarith
    · rw [abs_lt]; constructor <;> linarith
  refine ⟨?_, e1, e2⟩
  rw [e1, e2, neg_neg, d0] at hs
  have hs := hs.three_exact (by simpa using isFloat_zero)
    (isFloat_U (gh.add gt) (by rw [abs_lt]; constructor <;> linarith))
    (isFloat_U (gh.add gt.neg) (by rw [abs_lt]; constructor <;> linarith))
    (isFloat_U ((gh.add gt.neg).add gt) (by rw [abs_lt]; constructor <;> linarith))
  rw [e0, hs, show (h k + -(t * KK k) + t * KK k) * KK k = h k * KK k by ring, R.hK, fl_float (isFloat_one G.a)]

/-- What Steps 1 to 6 compute, in every run. -/
structure Facts (p k : ℕ) (y z d w : Fin 3 → ℝ) (θ₁ q t T : ℝ) : Prop where
  y0 : y 0 = 1
  y1 : y 1 = -(3 * KK k)
  y2 : y 2 = 3 * KK k
  z0 : z 0 = -mm p k
  z1 : z 1 = -(KK k - sg p k)
  z2 : z 2 = KK k
  d0 : d 0 = h k
  d1 : d 1 = -q
  d2 : d 2 = -t
  w0 : w 0 = 1
  w1 : w 1 = t * KK k
  w2 : w 2 = -(t * KK k)
  hθ : θ₁ = -T
  q1 : 0 < q
  q2 : q < 7 * (mm p k * sg p k)
  t1 : 9 * mm p k < t
  t2 : t < 11.1 * mm p k
  T1 : 9 * mm p k < T
  T2 : T < 13.7 * mm p k
  D1 : 26 * (mm p k * mm p k) < T - t
  D2 : T - t < 41.2 * (mm p k * mm p k)
  ft : IsFloat p t
  fT : IsFloat p T

theorem run_facts (G : Good p k) {fused : Bool} (R : Run p fused (A₀ k) (u₀ p k) v₀ (b₀ p k)) :
    R.σ = 1 ∧ R.M = A₀ k ∧ R.β ≠ 0 ∧ ∃ q t T, Facts p k R.y R.z R.d R.w R.θ₁ q t T := by
  obtain ⟨σ, M, y, z, d, w, x, α, β, θ, s, θ₁, hfac, s1, s2, sα, sβ, sθ, s4, s5, s6s, s6, s78⟩ := R
  dsimp only
  have hp : 1 ≤ p := by have := G.a; omega
  have f3 := isFloat_three G.a
  have f1 := isFloat_one G.a
  obtain ⟨rfl, rfl⟩ := gepp_upper A_upper (isFloat_A G.a) hfac
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨y0, y1, y2⟩ := solve_y G s1
  obtain ⟨z0, z1, z2⟩ := solve_z G s2
  have P := G.rel
  have m16 := P.m16; have mp := P.mpos
  have v0 : v₀ 0 = 3 := rfl
  have v1 : v₀ 1 = 0 := rfl
  have v2 : v₀ 2 = 0 := rfl
  have f3m : IsFloat p (3 * -mm p k) := by
    have := (isFloat_small G.a 3 (2 * (k : ℤ) - p) (by norm_num)).neg
    rw [show 3 * -mm p k = -(((3 : ℤ) : ℝ) * 2 ^ (2 * (k : ℤ) - p)) by unfold mm; push_cast; ring]
    exact this
  rw [prods3, v0, v1, v2, zero_mul, zero_mul, fl_zero, y0, mul_one, fl_float f3] at sα
  have eα := sα.z2 hp f3
  rw [prods3, v0, v1, v2, zero_mul, zero_mul, fl_zero, z0, fl_float f3m] at sβ
  have eβ := sβ.z3 hp f1 f3m
  rw [show 1 + 3 * -mm p k = 1 - 3 * mm p k by ring, fl_float (isFloat_beta G)] at eβ
  rw [eα, eβ] at sθ
  have hb := theta_bounds P
  rw [← sθ] at hb
  obtain ⟨t1, t2⟩ := hb
  have fθ : IsFloat p θ := by rw [sθ]; exact isFloat_fl hp _
  have ft3 := isFloat_sub3 G.a fθ (by linarith) (by linarith)
  have ft : IsFloat p (θ - 3) := by have := ft3.neg; rwa [neg_sub] at this
  have d0 : d 0 = h k := by
    rw [s4 0, show u₀ p k 0 = 0 from rfl, show b₀ p k 0 = h k from rfl, zero_mul, fl_zero, sub_zero]
    exact fl_float (isFloat_zpow G.a _)
  have d1 : d 1 = -(fl p (δ p k * θ) - 3 * δ p k) := by
    rw [s4 1]; exact step4_mid G t1 t2
  have d2 : d 2 = -(θ - 3) := by
    rw [s4 2, show u₀ p k 2 = 1 from rfl, show b₀ p k 2 = 3 from rfl, one_mul, fl_float fθ, fl_float ft3]; ring
  obtain ⟨q1, q2⟩ := q_bounds P t1 t2
  obtain ⟨w0, w1, w2⟩ := solve_w G d0 d1 d2 (fun i => by rw [s4]; exact isFloat_fl hp _) q1 q2 t1 t2 s5
  rw [prods3, v0, v1, v2, zero_mul, zero_mul, fl_zero, w0, mul_one, fl_float f3] at s6s
  have es := s6s.z3 hp fθ.neg f3
  rw [show -θ + 3 = 3 - θ by ring, fl_float ft3] at es
  rw [es, eβ, show 3 - θ = -(θ - 3) by ring] at s6
  obtain ⟨T1, T2, D1, D2⟩ := T_bounds P t1 t2 (T := -θ₁) (by rw [neg_neg]; exact s6)
  have fT : IsFloat p (-θ₁) := by rw [s6]; exact (isFloat_fl hp _).neg
  exact ⟨by rw [eβ]; intro h0; linarith, _, _, _, y0, y1, y2, z0, z1, z2, d0, d1, d2, w0, w1, w2, (neg_neg _).symm, q1, q2, t1, t2, T1, T2, D1, D2, ft, fT⟩

end MSM
