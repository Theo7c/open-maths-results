/-
M4, step 3: the explicit solution of the limiting equation along the moving argument, one Euler
step of it, and a discrete Grönwall bound in `ℝ≥0∞`.
-/
import Mathlib
import Extract

set_option autoImplicit false

namespace B301

open scoped ENNReal

/-- The limit profile: `bsol p q 0 = 1/((1-p)(1-q))`, `bsol p q 1 = limBf p q`. -/
noncomputable def bsol (p q t : ℝ) : ℝ :=
  (1 - p * q) * (1 - p * q * Real.exp (t * (1 - p * q)))⁻¹ / ((1 - p) * (1 - q))

lemma bsol_one (p q : ℝ) : bsol p q 1 = limBf p q := by rw [bsol, limBf, one_mul]

lemma small_w {p q : ℝ} (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) : |p * q| ≤ 1 / 1000 := by
  rw [abs_mul]
  calc |p| * |q| ≤ 1 / 32 * (1 / 32) := by gcongr
    _ ≤ _ := by norm_num

lemma bsol_zero {p q : ℝ} (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) :
    bsol p q 0 = (1 - p)⁻¹ * (1 - q)⁻¹ := by
  have hw := abs_le.1 (small_w hp hq)
  have : (1 - p * q) ≠ 0 := by linarith
  rw [bsol]; simp [this, mul_comm]

lemma exp_le_three {w t : ℝ} (hw : |w| ≤ 1 / 1000) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * (1 - w)) ≤ 3 := by
  have h := abs_le.1 hw
  have h1 : t * (1 - w) ≤ 1 + 1 / 1000 := by nlinarith
  refine (Real.exp_le_exp.2 h1).trans ?_
  rw [Real.exp_add]
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (1 / 1000) ≤ 1.01 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 1000) (by norm_num) (by norm_num)
    refine this.trans ?_
    norm_num
  have := Real.exp_pos 1
  nlinarith [Real.exp_pos (1 / 1000 : ℝ)]

lemma den_facts {w t : ℝ} (hw : |w| ≤ 1 / 1000) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0.99 ≤ 1 - w * Real.exp (t * (1 - w)) := by
  have h1 := exp_le_three hw ht ht1
  have h0 := Real.exp_pos (t * (1 - w))
  have : w * Real.exp (t * (1 - w)) ≤ 1 / 1000 * 3 := by
    calc _ ≤ |w| * Real.exp (t * (1 - w)) := by gcongr; exact le_abs_self w
      _ ≤ _ := by gcongr
  linarith

lemma pq_facts {p : ℝ} (hp : |p| ≤ 1 / 32) : 31 / 32 ≤ 1 - p ∧ 1 - p ≤ 33 / 32 := by
  have := abs_le.1 hp
  constructor <;> linarith

lemma bsol_bound {p q t : ℝ} (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bsol p q t ∧ bsol p q t ≤ 2 := by
  have hw := small_w hp hq
  have h1 := den_facts hw ht ht1
  have h2 := abs_le.1 hw
  obtain ⟨p1, p2⟩ := pq_facts hp
  obtain ⟨q1, q2⟩ := pq_facts hq
  have hD : 0 < 1 - p * q * Real.exp (t * (1 - p * q)) := by linarith
  have hP : 0 < (1 - p) * (1 - q) := by apply mul_pos <;> linarith
  have hPQ : 0.9 ≤ (1 - p) * (1 - q) := by nlinarith
  have hw1 : 0 ≤ 1 - p * q := by linarith
  refine ⟨by rw [bsol]; positivity, ?_⟩
  rw [bsol, div_le_iff₀ hP]
  have h3 : (1 - p * q * Real.exp (t * (1 - p * q)))⁻¹ ≤ 1.02 :=
    (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  calc _ ≤ (1.01 * 1.02 : ℝ) := by
        have := inv_pos.2 hD
        apply mul_le_mul _ h3 this.le (by norm_num)
        norm_num at *; linarith
    _ ≤ _ := by norm_num at *; linarith

set_option maxHeartbeats 800000 in
/-- One Euler step for `B' = PQ B (B - 1/P - 1/Q + 1)`. -/
lemma bsol_step {p q t δ : ℝ} (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 4) (ht1 : t + δ ≤ 1) :
    |bsol p q (t + δ) - bsol p q t - δ * ((1 - p) * (1 - q) * bsol p q t
        * (bsol p q t - (1 - p)⁻¹ - (1 - q)⁻¹ + 1))| ≤ 10 * δ ^ 2 := by
  have hw := small_w hp hq
  obtain ⟨p1, p2⟩ := pq_facts hp
  obtain ⟨q1, q2⟩ := pq_facts hq
  have hP : 1 - p ≠ 0 := by linarith
  have hQ : 1 - q ≠ 0 := by linarith
  have hD := den_facts hw ht (by linarith)
  have hD' := den_facts hw (by linarith : 0 ≤ t + δ) ht1
  have hE := exp_le_three hw ht (by linarith)
  have hE0 := Real.exp_pos (t * (1 - p * q))
  have eg : Real.exp ((t + δ) * (1 - p * q))
      = Real.exp (t * (1 - p * q)) * Real.exp (δ * (1 - p * q)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hw' := abs_le.1 hw
  have hu : |δ * (1 - p * q)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hδ (by linarith))]; nlinarith
  have hg := Real.abs_exp_sub_one_sub_id_le hu
  have hw2 : p + q - p * q - (1 - (1 - p) * (1 - q)) = 0 := by ring
  rw [bsol, bsol]
  rw [eg] at hD' ⊢
  set E := Real.exp (t * (1 - p * q))
  set g := Real.exp (δ * (1 - p * q))
  have hPQ : 0.9 ≤ (1 - p) * (1 - q) := by nlinarith
  have e1 : (1 - p)⁻¹ + (1 - q)⁻¹ - 1 = (1 - p * q) / ((1 - p) * (1 - q)) := by
    field_simp; ring
  set w := p * q
  set κ := (1 - p) * (1 - q)
  set D := 1 - w * E
  set D' := 1 - w * (E * g)
  have hκ : κ ≠ 0 := by norm_num at hPQ; intro h; rw [h] at hPQ; norm_num at hPQ
  have hDn : D ≠ 0 := by intro h; rw [h] at hD; norm_num at hD
  have hDn' : D' ≠ 0 := by intro h; rw [h] at hD'; norm_num at hD'
  have key : (1 - w) * D'⁻¹ / κ - (1 - w) * D⁻¹ / κ
      - δ * (κ * ((1 - w) * D⁻¹ / κ) * ((1 - w) * D⁻¹ / κ - (1 - p)⁻¹ - (1 - q)⁻¹ + 1))
      = (1 - w) * w * E * (D⁻¹ * D'⁻¹) / κ * ((g - 1 - δ * (1 - w))
          + δ * (1 - w) * (w * E * (g - 1)) * D⁻¹) := by
    have e2 : (1 - w) * D⁻¹ / κ - (1 - p)⁻¹ - (1 - q)⁻¹ + 1
        = (1 - w) * D⁻¹ / κ - (1 - w) / κ := by rw [← e1]; ring
    rw [e2]
    field_simp
    simp only [D, D']
    ring
  rw [key]
  have i1 : D⁻¹ ≤ 1.02 := (inv_anti₀ (by norm_num) hD).trans (by norm_num)
  have i2 : D'⁻¹ ≤ 1.02 := (inv_anti₀ (by norm_num) hD').trans (by norm_num)
  have i3 : κ⁻¹ ≤ 1.2 := (inv_anti₀ (by norm_num) hPQ).trans (by norm_num)
  have j1 : 0 < D⁻¹ := inv_pos.2 (by norm_num at hD; linarith)
  have j2 : 0 < D'⁻¹ := inv_pos.2 (by norm_num at hD'; linarith)
  have j3 : 0 < κ⁻¹ := inv_pos.2 (by norm_num at hPQ; linarith)
  have hw1 : |1 - w| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hwE : |w * E| ≤ 1 := by
    rw [abs_mul, abs_of_pos hE0]
    calc |w| * E ≤ 1 / 1000 * 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hδw : |δ * (1 - w)| ≤ 2 * δ := by rw [abs_mul, abs_of_nonneg hδ]; nlinarith
  have hg2 : |g - 1 - δ * (1 - w)| ≤ 4 * δ ^ 2 := by
    refine hg.trans ?_
    rw [← sq_abs]
    calc _ ≤ (2 * δ) ^ 2 := by gcongr
      _ = _ := by ring
  have hg1 : |g - 1| ≤ 3 * δ := by
    have : g - 1 = (g - 1 - δ * (1 - w)) + δ * (1 - w) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have f1 : |(1 - w) * w * E * (D⁻¹ * D'⁻¹) / κ| ≤ 0.1 := by
    have e : (1 - w) * w * E * (D⁻¹ * D'⁻¹) / κ = (1 - w) * w * E * (D⁻¹ * D'⁻¹) * κ⁻¹ := by ring
    rw [e, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hE0, abs_of_pos (mul_pos j1 j2),
      abs_of_pos j3]
    calc _ ≤ (2 * (1 / 1000) * 3 * (1.02 * 1.02) * 1.2 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have f2 : |(g - 1 - δ * (1 - w)) + δ * (1 - w) * (w * E * (g - 1)) * D⁻¹| ≤ 20 * δ ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    have : |δ * (1 - w) * (w * E * (g - 1)) * D⁻¹| ≤ 2 * δ * (1 * (3 * δ)) * 1.02 := by
      rw [abs_mul, abs_mul, abs_mul (w * E), abs_of_pos j1]
      gcongr
    have hs := sq_nonneg δ
    have e3 : 2 * δ * (1 * (3 * δ)) * 1.02 = 6.12 * δ ^ 2 := by ring
    rw [e3] at this
    linarith
  rw [abs_mul]
  have hs := sq_nonneg δ
  calc _ ≤ 0.1 * (20 * δ ^ 2) := mul_le_mul f1 f2 (abs_nonneg _) (by norm_num)
    _ = 2 * δ ^ 2 := by ring
    _ ≤ _ := by linarith

/-- Discrete Grönwall. -/
lemma gronwall_enn {e : ℕ → ℝ≥0∞} {N : ℕ} {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hN : 0 < N)
    (h0 : e 0 = 0)
    (h : ∀ n < N, e (n + 1) ≤ ENNReal.ofReal (1 + C / N) * e n + ENNReal.ofReal (η / N)) :
    e N ≤ ENNReal.ofReal (Real.exp C * η) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ n ≤ N, e n ≤ ENNReal.ofReal ((1 + C / N) ^ n * (n * (η / N))) := by
    intro n
    induction n with
    | zero => intro _; simp [h0]
    | succ n ih =>
      intro hn
      refine (h n (by omega)).trans ?_
      refine (add_le_add_left (mul_le_mul_right (ih (by omega)) _) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 1 ≤ (1 + C / N) ^ (n + 1) := one_le_pow₀ (by linarith [show 0 ≤ C / N by positivity])
      have h2 : η / N ≤ (1 + C / N) ^ (n + 1) * (η / N) :=
        le_mul_of_one_le_left (by positivity) this
      calc _ ≤ (1 + C / N) * ((1 + C / N) ^ n * (n * (η / N))) + (1 + C / N) ^ (n + 1) * (η / N) := by
            linarith
        _ = _ := by push_cast; ring
  refine (h1 N le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : (1 + C / N) ^ N ≤ Real.exp C := by
    calc (1 + C / N) ^ N ≤ Real.exp (C / N) ^ N := by
          gcongr; linarith [Real.add_one_le_exp (C / N)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [mul_div_cancel₀ _ hN0.ne']
  gcongr

end B301

#print axioms B301.bsol_step
#print axioms B301.gronwall_enn
