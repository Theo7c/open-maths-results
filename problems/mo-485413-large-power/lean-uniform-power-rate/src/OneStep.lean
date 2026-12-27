/-
Step M4 of `uniform-power-rate.md` (G7): one new factor changes `τ(R_x)` by a small error and
`τ(R_x R_yᵀ)` by `F(b)/d` plus a small error, `x` and `y` moving along the characteristics.
-/
import Mathlib
import Resolvent

set_option autoImplicit false

namespace B301

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### One step -/

/-- The seven matrices whose quadratic forms enter. -/
noncomputable def devSum (x y : ℝ) (A : Mat) (v : Fin d → ℝ) : ℝ :=
  let R := res x A
  let S := res y Aᵀ
  |qf R v - ntr R| + |qf S v - ntr S| + |qf ((R - 1) * R) v - ntr ((R - 1) * R)|
    + |qf ((R - 1) * S * R) v - ntr ((R - 1) * S * R)|
    + |qf (S * R * (S - 1)) v - ntr (S * R * (S - 1))|
    + |qf ((R - 1) * (S - 1)) v - ntr ((R - 1) * (S - 1))|
    + |qf (S * R) v - ntr (S * R)|

lemma inv_dev {P r e : ℝ} (hP : 31 / 32 ≤ P) (hP' : P ≤ 33 / 32) (hr : 6 / 7 ≤ r)
    (h : |r - P⁻¹| ≤ e) : |r⁻¹ - P| ≤ 2 * e := by
  have h0 : 0 < P := by linarith
  have h1 : 0 < r := by linarith
  have e1 : r⁻¹ - P = -(P * r⁻¹ * (r - P⁻¹)) := by field_simp; ring
  have h2 : r⁻¹ ≤ 7 / 6 := by rw [show (7 / 6 : ℝ) = (6 / 7)⁻¹ by norm_num]; gcongr
  rw [e1, abs_neg, abs_mul, abs_of_pos (by positivity)]
  have he : 0 ≤ e := (abs_nonneg _).trans h
  calc P * r⁻¹ * |r - P⁻¹| ≤ 33 / 32 * (7 / 6) * e := by gcongr
    _ ≤ _ := by linarith

lemma transport_dev {P r t q e e' : ℝ} (hP : 31 / 32 ≤ P) (hP' : P ≤ 33 / 32) (hr : 6 / 7 ≤ r)
    (h : |r - P⁻¹| ≤ e) (hq : |q| ≤ 2) (hqt : |q - t| ≤ e') :
    |P * t - q * r⁻¹| ≤ 4 * e + 2 * e' := by
  have h1 := inv_dev hP hP' hr h
  have e1 : P * t - q * r⁻¹ = -(P * (q - t)) - q * (r⁻¹ - P) := by ring
  rw [e1]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < P)]
  have he : 0 ≤ e := (abs_nonneg _).trans h
  have he' : 0 ≤ e' := (abs_nonneg _).trans hqt
  have h2 : P * |q - t| ≤ 33 / 32 * e' := by gcongr
  have h3 : |q| * |r⁻¹ - P| ≤ 2 * (2 * e) := by gcongr
  linarith

lemma prod4_dev {a b c e a' b' c' e' : ℝ} (hb : |b| ≤ 5) (hc : |c| ≤ 5) (he : |e| ≤ 5)
    (ha' : |a'| ≤ 5) (hb' : |b'| ≤ 5) (hc' : |c'| ≤ 5) :
    |a * b * c * e - a' * b' * c' * e'|
      ≤ 125 * (|a - a'| + |b - b'| + |c - c'| + |e - e'|) := by
  have e1 : a * b * c * e - a' * b' * c' * e' = (a - a') * (b * c * e) + a' * (b - b') * (c * e)
      + a' * b' * (c - c') * e + a' * b' * c' * (e - e') := by ring
  rw [e1]
  have k1 : |(a - a') * (b * c * e)| ≤ |a - a'| * (5 * 5 * 5) := by
    rw [abs_mul, abs_mul, abs_mul]; gcongr
  have k2 : |a' * (b - b') * (c * e)| ≤ 5 * |b - b'| * (5 * 5) := by
    rw [abs_mul, abs_mul, abs_mul]; gcongr
  have k3 : |a' * b' * (c - c') * e| ≤ 5 * 5 * |c - c'| * 5 := by
    rw [abs_mul, abs_mul, abs_mul]; gcongr
  have k4 : |a' * b' * c' * (e - e')| ≤ 5 * 5 * 5 * |e - e'| := by
    rw [abs_mul, abs_mul, abs_mul]; gcongr
  refine (abs_add_le _ _).trans ?_
  have := (abs_add_le ((a - a') * (b * c * e) + a' * (b - b') * (c * e)) (a' * b' * (c - c') * e))
  have := abs_add_le ((a - a') * (b * c * e)) (a' * (b - b') * (c * e))
  linarith

/-- The bookkeeping of `one_step`, real numbers only. `rR, rS, q1, …, q7` are quadratic forms,
`tR, tS, T1, T2, T3, tB` the traces they approximate. -/
lemma scalar_step {δ P Q a a₂ b ε rR rS q1 q2 q3 q6 q7 tR tS T1 T2 T3 tB aN bN : ℝ}
    (hδ0 : 0 < δ) (hP : 31 / 32 ≤ P) (hP' : P ≤ 33 / 32) (hQ : 31 / 32 ≤ Q) (hQ' : Q ≤ 33 / 32)
    (hε : ε = |rR - tR| + |rS - tS| + |q1 - T1| + |q2 - T2| + |q3 - T3|
      + |q6 - (tB - tR - tS + 1)| + |q7 - tB| + δ + |a - P⁻¹| + |a₂ - Q⁻¹|)
    (m1 : |tR - a - δ * P * T1| ≤ (2 * δ) ^ 2) (m2 : |tR - a| ≤ 2 * δ) (m3 : |tS - a₂| ≤ 2 * δ)
    (m4 : |tB - b - δ * P * T2 - δ * Q * T3| ≤ 2 * (2 * δ) ^ 2) (m5 : |tB - b| ≤ 2 * (2 * δ))
    (hr : 6 / 7 ≤ rR) (hr' : 6 / 7 ≤ rS) (hq1 : |q1| ≤ 2) (hq2 : |q2| ≤ 2) (hq3 : |q3| ≤ 2)
    (hq7 : |q7| ≤ 2) (hb1 : |b| ≤ 64 / 49)
    (t1 : aN = tR - δ * (q1 * rR⁻¹))
    (t2 : bN = tB - δ * (q2 * rR⁻¹) - δ * (q3 * rS⁻¹) + δ * (q6 * q7 * rR⁻¹ * rS⁻¹)) :
    |aN - a| ≤ 100 * (δ * ε) ∧
      |bN - b - δ * (P * Q * b * (b - P⁻¹ - Q⁻¹ + 1))| ≤ 5000 * (δ * ε) := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hr0 : 0 < rR := by linarith
  have hr0' : 0 < rS := by linarith
  have hPi : P⁻¹ ≤ 32 / 31 := by
    rw [show (32 / 31 : ℝ) = (31 / 32)⁻¹ by norm_num]; gcongr
  have hQi : Q⁻¹ ≤ 32 / 31 := by
    rw [show (32 / 31 : ℝ) = (31 / 32)⁻¹ by norm_num]; gcongr
  have hPi0 : 0 < P⁻¹ := by positivity
  have hQi0 : 0 < Q⁻¹ := by positivity
  have hri : |rR⁻¹| ≤ 5 := by
    rw [abs_of_pos (by positivity)]
    calc rR⁻¹ ≤ (6 / 7)⁻¹ := by gcongr
      _ ≤ 5 := by norm_num
  have hri' : |rS⁻¹| ≤ 5 := by
    rw [abs_of_pos (by positivity)]
    calc rS⁻¹ ≤ (6 / 7)⁻¹ := by gcongr
      _ ≤ 5 := by norm_num
  have hz : |b - P⁻¹ - Q⁻¹ + 1| ≤ 5 := by
    have := abs_le.1 hb1
    rw [abs_le]; constructor <;> linarith
  -- nonnegativity of the parts of ε
  have n1 := abs_nonneg (rR - tR)
  have n2 := abs_nonneg (rS - tS)
  have n3 := abs_nonneg (q1 - T1)
  have n4 := abs_nonneg (q2 - T2)
  have n5 := abs_nonneg (q3 - T3)
  have n6 := abs_nonneg (q6 - (tB - tR - tS + 1))
  have n7 := abs_nonneg (q7 - tB)
  have n8 := abs_nonneg (a - P⁻¹)
  have n9 := abs_nonneg (a₂ - Q⁻¹)
  have d1 : |rR - P⁻¹| ≤ 2 * ε := by
    have := abs_sub_le (rR) (tR) P⁻¹
    have := abs_sub_le (tR) a P⁻¹
    linarith
  have d2 : |rS - Q⁻¹| ≤ 2 * ε := by
    have := abs_sub_le (rS) (tS) Q⁻¹
    have := abs_sub_le (tS) a₂ Q⁻¹
    linarith
  have ε0 : 0 < ε := by linarith
  have hδε : δ ^ 2 ≤ δ * ε := by rw [sq]; gcongr; linarith
  have w1 := transport_dev hP hP' hr d1 hq1 (e' := ε) (by linarith)
  have w2 := transport_dev hP hP' hr d1 hq2 (e' := ε) (by linarith)
  have w3 := transport_dev hQ hQ' hr' d2 hq3 (e' := ε) (by linarith)
  constructor
  · have e : aN - a = (tR - a - δ * P * T1)
        + δ * (P * T1 - q1 * (rR)⁻¹) := by rw [t1]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hδ0]
    have : δ * |P * T1 - q1 * (rR)⁻¹| ≤ δ * (4 * (2 * ε) + 2 * ε) := by gcongr
    have hpos : 0 < δ * ε := by positivity
    have h2 : (2 * δ) ^ 2 = 4 * δ ^ 2 := by ring
    rw [h2] at m1
    linarith
  · have i1 := inv_dev hP hP' hr d1
    have i2 := inv_dev hQ hQ' hr' d2
    have k6 : |q6 - (b - P⁻¹ - Q⁻¹ + 1)| ≤ 10 * ε := by
      have e : q6 - (b - P⁻¹ - Q⁻¹ + 1)
          = (q6 - (tB - tR - tS + 1)) + (tB - b)
            - (tR - a) - (tS - a₂) - (a - P⁻¹) - (a₂ - Q⁻¹) := by ring
      rw [e]
      have := abs_sub ((q6 - (tB - tR - tS + 1))
        + (tB - b) - (tR - a) - (tS - a₂) - (a - P⁻¹)) (a₂ - Q⁻¹)
      have := abs_sub ((q6 - (tB - tR - tS + 1))
        + (tB - b) - (tR - a) - (tS - a₂)) (a - P⁻¹)
      have := abs_sub ((q6 - (tB - tR - tS + 1))
        + (tB - b) - (tR - a)) (tS - a₂)
      have := abs_sub ((q6 - (tB - tR - tS + 1))
        + (tB - b)) (tR - a)
      have := abs_add_le (q6 - (tB - tR - tS + 1))
        (tB - b)
      linarith
    have k7 : |q7 - b| ≤ 5 * ε := by
      have := abs_sub_le (q7) (tB) b
      linarith
    have w4 := prod4_dev (a := q6) (a' := b - P⁻¹ - Q⁻¹ + 1)
      (b := q7) (b' := b) (c := (rR)⁻¹) (c' := P) (e := (rS)⁻¹) (e' := Q)
      (by linarith) hri hri' hz (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
    have e : bN - b - δ * (P * Q * b * (b - P⁻¹ - Q⁻¹ + 1))
        = (tB - b - δ * P * T2 - δ * Q * T3)
          + δ * (P * T2 - q2 * (rR)⁻¹)
          + δ * (Q * T3 - q3 * (rS)⁻¹)
          + δ * (q6 * q7 * (rR)⁻¹ * (rS)⁻¹
            - (b - P⁻¹ - Q⁻¹ + 1) * b * P * Q) := by rw [t2]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ0]
    have y1 : δ * |P * T2 - q2 * (rR)⁻¹| ≤ δ * (4 * (2 * ε) + 2 * ε) := by
      gcongr
    have y2 : δ * |Q * T3 - q3 * (rS)⁻¹| ≤ δ * (4 * (2 * ε) + 2 * ε) := by
      gcongr
    have y3 : δ * |q6 * q7 * (rR)⁻¹ * (rS)⁻¹
            - (b - P⁻¹ - Q⁻¹ + 1) * b * P * Q| ≤ δ * (125 * (10 * ε + 5 * ε + 2 * (2 * ε)
            + 2 * (2 * ε))) := by
      gcongr
      refine w4.trans ?_
      gcongr
    have hpos : 0 < δ * ε := by positivity
    have h2 : (2 * δ) ^ 2 = 4 * δ ^ 2 := by ring
    rw [h2] at m4
    linarith

/-- **One step.** `P = 1-p`, `Q = 1-q`; `x, y` are the old and `x', y'` the new points; `a`, `a₂`,
`b` are the old traces. -/
theorem one_step (hd : 4 ≤ d) {A : Mat} (hA : ‖A‖ ≤ 1) {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1)
    {P Q x x' y y' : ℝ} (hP : 31 / 32 ≤ P) (hP' : P ≤ 33 / 32) (hQ : 31 / 32 ≤ Q)
    (hQ' : Q ≤ 33 / 32) (hx : |x| ≤ 1 / 8) (hx' : |x'| ≤ 1 / 8) (hy : |y| ≤ 1 / 8)
    (hy' : |y'| ≤ 1 / 8) (h : x = x' * Real.exp (-(P / d))) (h' : y = y' * Real.exp (-(Q / d))) :
    let A' := (1 - vecMulVec v v) * A
    let a := ntr (res x A)
    let a₂ := ntr (res y Aᵀ)
    let b := ntr (res x A * res y Aᵀ)
    let ε := devSum x' y' A v + 1 / d + |a - P⁻¹| + |a₂ - Q⁻¹|
    |ntr (res x' A') - a| ≤ 100 / d * ε ∧
      |ntr (res x' A' * res y' A'ᵀ) - b - 1 / d * (P * Q * b * (b - P⁻¹ - Q⁻¹ + 1))|
        ≤ 5000 / d * ε := by
  intro A' a a₂ b ε
  have hd0 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d := by linarith
  have hAt : ‖Aᵀ‖ ≤ 1 := by rwa [norm_transpose']
  set δ : ℝ := 1 / d with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd0
  have hPd : P / d = δ * P := by rw [hδ]; ring
  have hQd : Q / d = δ * Q := by rw [hδ]; ring
  rw [hPd] at h
  rw [hQd] at h'
  have hu : |δ * P| ≤ 2 * δ := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have hw : |δ * Q| ≤ 2 * δ := by rw [abs_of_nonneg (by positivity)]; nlinarith
  obtain ⟨m1, m2, m3, m4, m5⟩ := move_traces hA hx hx' hu h hy hy' hw h' (by linarith)
  have t1 := trace_update hA hx' hv
  have t2 := trace_update2 hA hx' hy' hv
  obtain ⟨-, -, g3, g4⟩ := res_facts hA hx'
  obtain ⟨-, -, k3, k4⟩ := res_facts hAt hy'
  have hε : ε = devSum x' y' A v + δ + |a - P⁻¹| + |a₂ - Q⁻¹| := rfl
  simp only [devSum] at hε
  change ntr (res x' A') = _ at t1
  change ntr (res x' A' * res y' A'ᵀ) = _ at t2
  set R := res x' A
  set S := res y' Aᵀ
  have hqR : qf (R - 1) v = qf R v - 1 := by simp [qf, sub_mulVec, hv]
  have hqS : qf (S - 1) v = qf S v - 1 := by simp [qf, sub_mulVec, hv]
  have hr : 6 / 7 ≤ qf R v := by
    have := (abs_le.1 ((abs_qf_le (R - 1) hv).trans g4)).1; linarith
  have hr' : 6 / 7 ≤ qf S v := by
    have := (abs_le.1 ((abs_qf_le (S - 1) hv).trans k4)).1; linarith
  have hr2 : qf R v ≤ 8 / 7 := (le_abs_self _).trans ((abs_qf_le R hv).trans g3)
  -- sizes
  have nmul : ∀ {M N : Mat} {s t : ℝ}, ‖M‖ ≤ s → ‖N‖ ≤ t → ‖M * N‖ ≤ s * t := fun {M N s t} h1 h2 =>
    (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  have q1 : |qf ((R - 1) * R) v| ≤ 2 := (abs_qf_le _ hv).trans ((nmul g4 g3).trans (by norm_num))
  have q2 : |qf ((R - 1) * S * R) v| ≤ 2 :=
    (abs_qf_le _ hv).trans ((nmul (nmul g4 k3) g3).trans (by norm_num))
  have q3 : |qf (S * R * (S - 1)) v| ≤ 2 :=
    (abs_qf_le _ hv).trans ((nmul (nmul k3 g3) k4).trans (by norm_num))
  have q6 : |qf ((R - 1) * (S - 1)) v| ≤ 2 :=
    (abs_qf_le _ hv).trans ((nmul g4 k4).trans (by norm_num))
  have q7 : |qf (S * R) v| ≤ 2 := (abs_qf_le _ hv).trans ((nmul k3 g3).trans (by norm_num))
  have hb : |b| ≤ 64 / 49 := by
    obtain ⟨-, -, z1, -⟩ := res_facts hA hx
    obtain ⟨-, -, z2, -⟩ := res_facts hAt hy
    exact (abs_ntr_le _).trans ((nmul z1 z2).trans (by norm_num))
  -- rename
  set T1 := ntr ((R - 1) * R) with hT1
  set T2 := ntr ((R - 1) * S * R) with hT2
  set T3 := ntr (S * R * (S - 1)) with hT3
  have c1 : ntr (R * (R - 1)) = T1 := by rw [hT1, ntr_mul_comm]
  have c2 : ntr (R * (R - 1) * S) = T2 := by
    rw [hT2, Matrix.mul_assoc, ntr_mul_comm]
  have c3 : ntr (R * S * (S - 1)) = T3 := by
    have hc : S * (S - 1) = (S - 1) * S := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hT3, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ntr_mul_comm, ← Matrix.mul_assoc]
  have c7 : ntr (S * R) = ntr (R * S) := ntr_mul_comm _ _
  have c6 : ntr ((R - 1) * (S - 1)) = ntr (R * S) - ntr R - ntr S + 1 := by
    have e : (R - 1) * (S - 1) = R * S - R - S + 1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [e, ntr_add, ntr_sub, ntr_sub, ntr_one (by omega)]
  rw [c1] at m1
  rw [c2, c3] at m4
  rw [c7, c6] at hε
  change |ntr R - a - _| ≤ _ at m1
  change |ntr R - a| ≤ _ at m2
  change |ntr S - a₂| ≤ _ at m3
  change |ntr (R * S) - b - _ - _| ≤ _ at m4
  change |ntr (R * S) - b| ≤ _ at m5
  have := scalar_step hδ0 hP hP' hQ hQ' hε m1 m2 m3 m4 m5 hr hr' q1 q2 q3 q7 hb t1 t2
  rw [show 100 / (d : ℝ) * ε = 100 * (δ * ε) by rw [hδ]; ring,
    show 5000 / (d : ℝ) * ε = 5000 * (δ * ε) by rw [hδ]; ring]
  exact this

end
end B301

#print axioms B301.one_step
