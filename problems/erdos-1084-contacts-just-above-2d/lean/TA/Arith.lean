/- Section 6 of contact-theorem.md: the three-point obstruction, in coordinates scaled so that contacts have
squared distance two. -/
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

open Finset

namespace TA

/-- `d + 1` is the square of an odd number. -/
def OddSq (d : ℕ) : Prop := ∃ m : ℕ, Odd m ∧ d + 1 = m ^ 2

lemma sum_signs {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ k ∈ s, f k = 1 ∨ f k = -1) :
    ∃ z : ℤ, ∑ k ∈ s, f k = s.card + 2 * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨z, hz⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hz]
    rcases h a (Finset.mem_insert_self a s) with h1 | h1 <;> rw [h1]
    · exact ⟨z, by push_cast; ring⟩
    · exact ⟨z - 1, by push_cast; ring⟩

lemma irr_coeff {r : ℝ} (hr : Irrational r) {x y : ℤ} (h : (x : ℝ) * r = y) : x = 0 := by
  by_contra hx
  have hx' : (x : ℝ) ≠ 0 := Int.cast_ne_zero.2 hx
  refine hr ⟨(y : ℚ) / x, ?_⟩
  push_cast
  field_simp
  linarith

lemma r_cases {d : ℕ} {r : ℝ} (hr : r ^ 2 = d + 1) (hr0 : 0 < r) :
    Irrational r ∨ ∃ m : ℕ, r = m ∧ d + 1 = m ^ 2 := by
  have h1 : r = √((d + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, ← hr, Real.sqrt_sq hr0.le]
  by_cases h : IsSquare (d + 1)
  · obtain ⟨m, hm⟩ := h
    right
    refine ⟨m, ?_, by rw [hm]; ring⟩
    rw [h1, hm, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
  · left
    rw [h1]
    exact irrational_sqrt_natCast_iff.2 h

lemma bounds {D r q v : ℝ} (hr : r ^ 2 = D + 1) (hr0 : 1 < r) (hq : q ^ 2 = D + v ^ 2) (hq0 : 0 < q)
    (hv1 : v < 1) (hv2 : -1 < v) : r - 1 < q - v ∧ q - v < r + 1 := by
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_pos (sub_pos.2 hr0) (sub_pos.2 hv1)]
  · have : q < r := by nlinarith
    linarith

/-- The arithmetic behind the obstruction. -/
theorem arith {d : ℕ} (hd : 8 ≤ d) (hodd : ¬ OddSq d) {r : ℝ} (hr : r ^ 2 = d + 1) (hr0 : 0 < r)
    {q v q' v' : ℝ} {I I' : ℤ}
    (hq : q ^ 2 = d + v ^ 2) (hq0 : 0 < q) (hv1 : v < 1) (hv2 : -1 < v)
    (hq' : q' ^ 2 = d + v' ^ 2) (hq0' : 0 < q') (hv1' : v' < 1) (hv2' : -1 < v')
    (h1 : q - v + r = d + 1 + 2 * I) (h2 : q' - v' + r = d + 1 + 2 * I') :
    q' = q ∧ v' = v ∧ (∀ J : ℤ, 2 * q ≠ d + 2 * J) ∧ (∀ J : ℤ, 2 * q - 2 * v ≠ d + 2 * J) ∧
      (∀ J : ℤ, 2 * q + 2 * v ≠ d + 2 * J) ∧ (∀ J : ℤ, (q - 1) ^ 2 ≠ 2 * J) := by
  have hd' : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hr3 : 3 ≤ r := by nlinarith
  obtain ⟨b1, b2⟩ := bounds hr (by linarith) hq hq0 hv1 hv2
  obtain ⟨b1', b2'⟩ := bounds hr (by linarith) hq' hq0' hv1' hv2'
  have hI : I' = I := by
    have l1 : (I' : ℝ) < I + 1 := by linarith
    have l2 : (I : ℝ) < I' + 1 := by linarith
    have l1' : I' < I + 1 := by exact_mod_cast l1
    have l2' : I < I' + 1 := by exact_mod_cast l2
    omega
  rw [hI] at h2
  have hα : q' - v' = q - v := by linarith
  have hαβ : (q - v) * (q + v) = d := by linear_combination hq
  have hαβ' : (q - v) * (q' + v') = d := by rw [← hα]; linear_combination hq'
  have hpos : 0 < q - v := by linarith
  have hβ : q' + v' = q + v := mul_left_cancel₀ hpos.ne' (hαβ'.trans hαβ.symm)
  refine ⟨by linarith, by linarith, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = d + 1 + 2 * I := ⟨_, rfl⟩
  have hA' : (A : ℝ) = d + 1 + 2 * I := by rw [hA]; push_cast; ring
  have hα2 : q - v = A - r := by linarith
  obtain ⟨β, hβd⟩ : ∃ β, β = q + v := ⟨_, rfl⟩
  have hq2 : 2 * q = (A - r) + β := by rw [hβd]; linarith
  rw [← hβd, hα2] at hαβ
  have e1 : 2 * q - 2 * v = 2 * (A - r) := by linarith
  have e2 : 2 * q + 2 * v = 2 * β := by rw [hβd]; ring
  rw [e1, e2]
  rcases r_cases hr hr0 with hirr | ⟨m, hm, hmd⟩
  · obtain ⟨D, hD⟩ : ∃ D : ℤ, D = A ^ 2 - d - 1 := ⟨_, rfl⟩
    have hD' : (D : ℝ) = A ^ 2 - r ^ 2 := by rw [hD, hr]; push_cast; ring
    have hβD : β * D = d * (A + r) := by
      rw [hD']; linear_combination (A + r) * hαβ
    have hA1 : 2 * r - 1 < A := by linarith
    have hDd' : (d : ℝ) < D := by rw [hD']; nlinarith
    have hDd : (d : ℤ) < D := by exact_mod_cast hDd'
    have hA2' : (2 : ℝ) < A := by linarith
    have hA2 : 2 < A := by exact_mod_cast hA2'
    refine ⟨fun J h => ?_, fun J h => ?_, fun J h => ?_, fun J h => ?_⟩
    · have := irr_coeff hirr (x := d - D) (y := D * (d + 2 * J) - A * (D + d)) (by
        push_cast; linear_combination (-(D : ℝ)) * hq2 + (D : ℝ) * h - hβD)
      omega
    · have := irr_coeff hirr (x := -2) (y := d + 2 * J - 2 * A) (by push_cast; linarith)
      omega
    · have := irr_coeff hirr (x := 2 * d) (y := D * (d + 2 * J) - 2 * d * A) (by
        push_cast; linear_combination (D : ℝ) * h - 2 * hβD)
      omega
    · have hk : (2 * D * (q - 1) : ℝ) = (A * (D + d) - 2 * D) - r * (D - d) := by
        linear_combination (D : ℝ) * hq2 + hβD
      have := irr_coeff hirr (x := 2 * (A * (D + d) - 2 * D) * (D - d))
        (y := (A * (D + d) - 2 * D) ^ 2 + (D - d) ^ 2 * (d + 1) - 8 * D ^ 2 * J) (by
          push_cast
          have h3 : (2 * D * (q - 1) : ℝ) ^ 2 = 8 * D ^ 2 * J := by
            rw [mul_pow, h]; ring
          rw [hk] at h3
          linear_combination ((D : ℝ) - d) ^ 2 * hr - h3)
      have p1 : 0 < A * (D + d) - 2 * D := by nlinarith
      have p2 : 0 < D - d := by omega
      have := mul_pos p1 p2
      nlinarith
  · have hme : ¬ Odd m := fun h => hodd ⟨m, h, hmd⟩
    obtain ⟨n, hn⟩ := Nat.not_odd_iff_even.1 hme
    have hm3 : 3 ≤ m := by
      have : (3 : ℝ) ≤ m := by rw [← hm]; exact hr3
      exact_mod_cast this
    have hA3 : A = 2 * m := by
      have l1 : (A : ℝ) < 2 * m + 1 := by rw [← hm]; linarith
      have l2 : (2 * m : ℝ) < A + 1 := by rw [← hm]; linarith
      have l1' : A < 2 * m + 1 := by exact_mod_cast l1
      have l2' : 2 * (m : ℤ) < A + 1 := by exact_mod_cast l2
      omega
    have hA4 : (A : ℝ) - r = m := by rw [hA3, hm]; push_cast; ring
    have hdm : (d : ℝ) = m ^ 2 - 1 := by rw [← hm]; linarith
    have hdm' : (d : ℤ) = m ^ 2 - 1 := by
      have : ((d + 1 : ℕ) : ℤ) = ((m ^ 2 : ℕ) : ℤ) := by rw [hmd]
      push_cast at this; linarith
    have hm3' : (3 : ℤ) ≤ m := by exact_mod_cast hm3
    have hn' : (m : ℤ) = 2 * n := by rw [hn]; push_cast; ring
    rw [hA4] at hαβ hq2
    rw [hA4]
    refine ⟨fun J h => ?_, fun J h => ?_, fun J h => ?_, fun J h => ?_⟩
    · have h4 : (m : ℤ) * (2 * m - (d + 2 * J)) = 1 := by
        have : (m : ℝ) * (2 * m - (d + 2 * J)) = 1 := by
          linear_combination (m : ℝ) * h - (m : ℝ) * hq2 - hαβ - hdm
        exact_mod_cast this
      have := Int.le_of_dvd one_pos ⟨_, h4.symm⟩
      omega
    · have h4 : 2 * (m : ℤ) = d + 2 * J := by exact_mod_cast h
      rw [hdm', hn'] at h4
      have : 2 * (2 * (n : ℤ) - 2 * n ^ 2 - J) = -1 := by linear_combination h4
      omega
    · have h4 : (m : ℤ) * (2 * m - (d + 2 * J)) = 2 := by
        have : (m : ℝ) * (2 * m - (d + 2 * J)) = 2 := by
          linear_combination (m : ℝ) * h - 2 * hαβ - 2 * hdm
        exact_mod_cast this
      have := Int.le_of_dvd two_pos ⟨_, h4.symm⟩
      omega
    · have h5 : 2 * m * (q - 1) = 2 * (m : ℝ) ^ 2 - 1 - 2 * m := by
        linear_combination (m : ℝ) * hq2 + hαβ + hdm
      have h4 : (2 * (m : ℤ) ^ 2 - 1 - 2 * m) ^ 2 = 8 * J * m ^ 2 := by
        have : (2 * (m : ℝ) ^ 2 - 1 - 2 * m) ^ 2 = 8 * J * m ^ 2 := by
          rw [← h5, mul_pow, h]; ring
        exact_mod_cast this
      have : 2 * (2 * ((m : ℤ) ^ 2 - m) ^ 2 - 2 * (m ^ 2 - m) - 4 * J * m ^ 2) = -1 := by
        linear_combination h4
      omega

/-! ### Points touching many vertices of the cross-polytope -/

variable {d : ℕ}

/-- Squared length. -/
def sq (y : Fin d → ℝ) : ℝ := ∑ k, y k ^ 2

lemma full_form {r : ℝ} (hd : 1 ≤ d) (hr : r ^ 2 = d + 1) (hr0 : 1 < r) {y : Fin d → ℝ}
    (h : ∀ k, sq y = 1 + 2 * |y k|) :
    ∃ s : Fin d → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧ sq y = 1 + 2 * (1 / (r - 1)) ∧
      ∀ k, y k = 1 / (r - 1) * s k := by
  obtain ⟨g, hg⟩ : ∃ g, g = (sq y - 1) / 2 := ⟨_, rfl⟩
  have hy : ∀ k, |y k| = g := fun k => by rw [hg, h k]; ring
  have hg0 : 0 ≤ g := by rw [← hy ⟨0, hd⟩]; exact abs_nonneg _
  have hS : sq y = d * g ^ 2 := by
    unfold sq
    rw [Finset.sum_congr rfl fun k _ => by rw [← sq_abs, hy k]]
    simp
  have hS2 : sq y = 1 + 2 * g := by rw [hg]; ring
  have h1 : (g + 1) ^ 2 = (g * r) ^ 2 := by rw [mul_pow, hr]; linarith
  have h2 : g + 1 = g * r := (pow_left_inj₀ (by linarith) (by positivity) two_ne_zero).1 h1
  have hr1 : r - 1 ≠ 0 := by linarith
  have h3 : g = 1 / (r - 1) := by rw [eq_div_iff hr1]; linarith
  have hgpos : 0 < g := by rw [h3]; exact div_pos one_pos (by linarith)
  refine ⟨fun k => y k / g, fun k => ?_, by rw [← h3]; exact hS2, fun k => ?_⟩
  · rcases abs_eq hg0 |>.1 (hy k) with h4 | h4
    · left; change y k / g = 1; rw [h4]; exact div_self hgpos.ne'
    · right; change y k / g = -1; rw [h4, neg_div, div_self hgpos.ne']
  · change y k = 1 / (r - 1) * (y k / g); rw [← h3]; field_simp

lemma near_form {z : Fin d → ℝ} {m : Fin d} (hm : 1 + 2 * |z m| < sq z)
    (h : ∀ k, k ≠ m → sq z = 1 + 2 * |z k|) :
    ∃ (q v : ℝ) (u : Fin d → ℝ), 1 < q ∧ q ^ 2 = d + v ^ 2 ∧ v < 1 ∧ -1 < v ∧ u m = v ∧
      (∀ k, k ≠ m → u k = 1 ∨ u k = -1) ∧ sq z = 1 + 2 * (1 / (q - 1)) ∧
      ∀ k, z k = 1 / (q - 1) * u k := by
  obtain ⟨g, hg⟩ : ∃ g, g = (sq z - 1) / 2 := ⟨_, rfl⟩
  have hz : ∀ k, k ≠ m → |z k| = g := fun k hk => by rw [hg, h k hk]; ring
  have hzm : |z m| < g := by rw [hg]; linarith
  have hgpos : 0 < g := lt_of_le_of_lt (abs_nonneg _) hzm
  have hS2 : sq z = 1 + 2 * g := by rw [hg]; ring
  have hS : sq z = z m ^ 2 + (d - 1) * g ^ 2 := by
    unfold sq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      Finset.sum_congr rfl fun k hk => by rw [← sq_abs, hz k (Finset.ne_of_mem_erase hk)]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by have := m.2; omega)]
    simp
  have habs := abs_lt.1 hzm
  refine ⟨1 + 1 / g, z m / g, fun k => z k / g, ?_, ?_, ?_, ?_, rfl, fun k hk => ?_, ?_, fun k => ?_⟩
  · linarith [one_div_pos.2 hgpos]
  · field_simp
    linarith
  · rw [div_lt_one hgpos]; exact habs.2
  · rw [lt_div_iff₀ hgpos]; linarith [habs.1]
  · rcases abs_eq hgpos.le |>.1 (hz k hk) with h4 | h4
    · left; change z k / g = 1; rw [h4]; exact div_self hgpos.ne'
    · right; change z k / g = -1; rw [h4, neg_div, div_self hgpos.ne']
  · rw [hS2]; simp
  · simp; field_simp

/-- A contact in terms of the normalised vectors. -/
lemma contact_sum {y z s u : Fin d → ℝ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (h1 : sq y = 1 + 2 * (1 / (a - 1))) (h2 : sq z = 1 + 2 * (1 / (b - 1)))
    (hy : ∀ k, y k = 1 / (a - 1) * s k) (hz : ∀ k, z k = 1 / (b - 1) * u k)
    (hc : ∑ k, (y k - z k) ^ 2 = 2) : ∑ k, s k * u k = a + b - 2 := by
  have e : ∑ k, (y k - z k) ^ 2 = sq y + sq z - 2 * ∑ k, y k * z k := by
    unfold sq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, y k * z k = 1 / (a - 1) * (1 / (b - 1)) * ∑ k, s k * u k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hy, hz]; ring
  rw [e, h1, h2, e2] at hc
  have ha' : a - 1 ≠ 0 := by linarith
  have hb' : b - 1 ≠ 0 := by linarith
  field_simp at hc
  linarith

/-- Two full points never touch unless `d + 1` is an odd square. -/
theorem full_full (hd : 8 ≤ d) (hodd : ¬ OddSq d) {y z : Fin d → ℝ}
    (hy : ∀ k, sq y = 1 + 2 * |y k|) (hz : ∀ k, sq z = 1 + 2 * |z k|) :
    ∑ k, (y k - z k) ^ 2 ≠ 2 := by
  intro hc
  have hd' : (8 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = d + 1 :=
    ⟨√(d + 1), by positivity, Real.sq_sqrt (by positivity)⟩
  have hr3 : 3 ≤ r := by nlinarith
  obtain ⟨s, hs, s1, s2⟩ := full_form (by omega) hr (by linarith) hy
  obtain ⟨u, hu, u1, u2⟩ := full_form (by omega) hr (by linarith) hz
  have h := contact_sum (by linarith) (by linarith) s1 u1 s2 u2 hc
  obtain ⟨J, hJ⟩ := sum_signs univ (fun k => s k * u k) (fun k _ => by
    rcases hs k with h1 | h1 <;> rcases hu k with h2 | h2 <;> simp [h1, h2])
  rw [h, Finset.card_univ, Fintype.card_fin] at hJ
  rcases r_cases hr hr0 with hirr | ⟨m, hm, hmd⟩
  · have := irr_coeff hirr (x := 2) (y := d + 2 * J + 2) (by push_cast; linarith)
    omega
  · refine hodd ⟨m, ?_, hmd⟩
    by_contra hme
    obtain ⟨n, hn⟩ := Nat.not_odd_iff_even.1 hme
    rw [hm] at hJ
    have h4 : 2 * (m : ℤ) - 2 = d + 2 * J := by
      have : 2 * (m : ℝ) - 2 = d + 2 * J := by linarith
      exact_mod_cast this
    have : d + 1 = 2 * (2 * n ^ 2) := by rw [hmd, hn]; ring
    omega

/-- **The three-point obstruction.** -/
theorem three_point (hd : 8 ≤ d) (hodd : ¬ OddSq d) {y z z' : Fin d → ℝ} {m m' : Fin d}
    (hy : ∀ k, sq y = 1 + 2 * |y k|)
    (hzm : 1 + 2 * |z m| < sq z) (hz : ∀ k, k ≠ m → sq z = 1 + 2 * |z k|)
    (hzm' : 1 + 2 * |z' m'| < sq z') (hz' : ∀ k, k ≠ m' → sq z' = 1 + 2 * |z' k|)
    (c1 : ∑ k, (y k - z k) ^ 2 = 2) (c2 : ∑ k, (y k - z' k) ^ 2 = 2)
    (c3 : ∑ k, (z k - z' k) ^ 2 = 2) : False := by
  have hd' : (8 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = d + 1 :=
    ⟨√(d + 1), by positivity, Real.sq_sqrt (by positivity)⟩
  have hr3 : 3 ≤ r := by nlinarith
  obtain ⟨s, hs, s1, s2⟩ := full_form (by omega) hr (by linarith) hy
  obtain ⟨q, v, u, q1, q2, v1, v2, um, us, u1, u2⟩ := near_form hzm hz
  obtain ⟨q', v', u', q1', q2', v1', v2', um', us', u1', u2'⟩ := near_form hzm' hz'
  have k1 := contact_sum (by linarith) q1 s1 u1 s2 u2 c1
  have k2 := contact_sum (by linarith) q1' s1 u1' s2 u2' c2
  have k3 := contact_sum q1 q1' u1 u1' u2 u2' c3
  have hss : ∀ k, s k * s k = 1 := fun k => by rcases hs k with h | h <;> rw [h] <;> norm_num
  have cardE : ∀ a : Fin d, ((univ.erase a).card : ℝ) = d - 1 := fun a => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have sgn : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (a * b = 1 ∨ a * b = -1) := by
    rintro a b (h | h) (h' | h') <;> rw [h, h'] <;> norm_num
  obtain ⟨I, hI⟩ := sum_signs (univ.erase m) (fun k => s k * u k)
    fun k hk => sgn _ _ (hs k) (us k (Finset.ne_of_mem_erase hk))
  obtain ⟨I', hI'⟩ := sum_signs (univ.erase m') (fun k => s k * u' k)
    fun k hk => sgn _ _ (hs k) (us' k (Finset.ne_of_mem_erase hk))
  rw [cardE] at hI hI'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hI, um] at k1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m'), hI', um'] at k2
  obtain ⟨w, hw⟩ : ∃ w, w = s m * v := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = s m' * v' := ⟨_, rfl⟩
  rw [← hw] at k1
  rw [← hw'] at k2
  have ws : w ^ 2 = v ^ 2 := by rw [hw, mul_pow, pow_two (s m), hss, one_mul]
  have ws' : w' ^ 2 = v' ^ 2 := by rw [hw', mul_pow, pow_two (s m'), hss, one_mul]
  have wb : w < 1 ∧ -1 < w := by
    rcases hs m with h | h <;> rw [hw, h] <;> constructor <;> linarith
  have wb' : w' < 1 ∧ -1 < w' := by
    rcases hs m' with h | h <;> rw [hw', h] <;> constructor <;> linarith
  obtain ⟨e1, e2, n0, n1, n2, n3⟩ := arith hd hodd hr hr0 (q := q) (v := w) (q' := q') (v' := w') (I := I) (I' := I')
    (by rw [ws]; exact q2) (by linarith) wb.1 wb.2 (by rw [ws']; exact q2') (by linarith)
    wb'.1 wb'.2 (by linarith) (by linarith)
  have tt : ∀ k, u k * u' k = (s k * u k) * (s k * u' k) := fun k => by
    linear_combination (-(u k * u' k)) * hss k
  by_cases hmm : m = m'
  · subst hmm
    obtain ⟨J, hJ⟩ := sum_signs (univ.erase m) (fun k => u k * u' k)
      fun k hk => sgn _ _ (us k (Finset.ne_of_mem_erase hk)) (us' k (Finset.ne_of_mem_erase hk))
    rw [cardE] at hJ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hJ, tt m, um, um', ← hw, ← hw', e1, e2] at k3
    refine n3 (-J) ?_
    push_cast
    nlinarith
  · obtain ⟨J, hJ⟩ := sum_signs ((univ.erase m).erase m') (fun k => u k * u' k) fun k hk => by
      have h1 := Finset.mem_erase.1 hk
      exact sgn _ _ (us k (Finset.ne_of_mem_erase h1.2)) (us' k h1.1)
    have hm'e : m' ∈ univ.erase m := Finset.mem_erase.2 ⟨Ne.symm hmm, Finset.mem_univ _⟩
    have hc2 : ((((univ : Finset (Fin d)).erase m).erase m').card : ℝ) = d - 2 := by
      rw [Finset.card_erase_of_mem hm'e, Nat.cast_sub (Finset.card_pos.2 ⟨m', hm'e⟩), cardE]
      push_cast; ring
    rw [hc2] at hJ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ hm'e, hJ, tt m,
      tt m', um, um', ← hw, ← hw', e1, e2] at k3
    have g1 := sgn _ _ (hs m) (us' m hmm)
    have g2 := sgn _ _ (hs m') (us m' (Ne.symm hmm))
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rw [g1, g2] at k3
    · exact n1 J (by linarith)
    · exact n0 J (by linarith)
    · exact n0 J (by linarith)
    · exact n2 J (by linarith)

end TA

#print axioms TA.full_full
#print axioms TA.three_point
