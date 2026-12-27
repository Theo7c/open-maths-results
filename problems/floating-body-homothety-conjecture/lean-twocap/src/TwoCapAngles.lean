import Mathlib

/-! Rigorous integer enclosures of cosines and sines of multiples of `π/11520`, by repeated
multiplication on the unit circle. Units `2^-60`. Computable, so the kernel can evaluate them. -/

namespace TwoCap

/-- `c, s, e` in units `2^-60`: `c + s i` is within `e` of `exp(i a)`. -/
structure Arc where
  c : ℤ
  s : ℤ
  e : ℤ

/-- unit -/
def P60 : ℤ := 1152921504606846976

lemma P60_real : (P60 : ℝ) = 1152921504606846976 := by norm_num [P60]

noncomputable def Arc.z (A : Arc) : ℂ := ⟨(A.c : ℝ) / P60, (A.s : ℝ) / P60⟩

def Arc.Ok (A : Arc) (a : ℝ) : Prop := ‖A.z - Complex.exp (a * Complex.I)‖ ≤ (A.e : ℝ) / P60

def Arc.mul (A B : Arc) : Arc where
  c := (A.c * B.c - A.s * B.s) / P60
  s := (A.s * B.c + A.c * B.s) / P60
  e := A.e + B.e + A.e * B.e / P60 + 3

lemma div_err (x : ℤ) : |((x / P60 : ℤ) : ℝ) - x / P60| ≤ 1 := by
  have h0 : (0 : ℤ) < P60 := by norm_num [P60]
  have h0' : (0 : ℝ) < P60 := by exact_mod_cast h0
  have h1 := Int.ediv_mul_le x h0.ne'
  have h2 := Int.lt_ediv_add_one_mul_self x h0
  have h1' : ((x / P60 : ℤ) : ℝ) * P60 ≤ x := by exact_mod_cast h1
  have h2' : (x : ℝ) < (((x / P60 : ℤ) : ℝ) + 1) * P60 := by exact_mod_cast h2
  have h3 : ((x / P60 : ℤ) : ℝ) ≤ x / P60 := (le_div_iff₀ h0').2 h1'
  have h4 : (x : ℝ) / P60 < ((x / P60 : ℤ) : ℝ) + 1 := (div_lt_iff₀ h0').2 h2'
  rw [abs_le]; constructor <;> linarith

lemma Arc.mul_ok {A B : Arc} {a b : ℝ} (hA : A.Ok a) (hB : B.Ok b) : (A.mul B).Ok (a + b) := by
  have h0 : (0 : ℝ) < P60 := by rw [P60_real]; norm_num
  have hE : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have r1 := div_err (A.c * B.c - A.s * B.s)
  have r2 := div_err (A.s * B.c + A.c * B.s)
  have r3 := div_err (A.e * B.e)
  have k1 : ‖(A.mul B).z - A.z * B.z‖ ≤ 2 / P60 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : ((A.mul B).z - A.z * B.z).re = (((A.c * B.c - A.s * B.s) / P60 : ℤ) -
        ((A.c * B.c - A.s * B.s : ℤ) : ℝ) / P60) / P60 := by
      simp [Arc.z, Arc.mul]; field_simp
    have e2 : ((A.mul B).z - A.z * B.z).im = (((A.s * B.c + A.c * B.s) / P60 : ℤ) -
        ((A.s * B.c + A.c * B.s : ℤ) : ℝ) / P60) / P60 := by
      simp [Arc.z, Arc.mul]; field_simp; ring
    rw [e1, e2, abs_div, abs_div, abs_of_pos h0, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) h0.le
  have hB' : ‖B.z‖ ≤ 1 + (B.e : ℝ) / P60 := by
    have := norm_add_le (B.z - Complex.exp (b * Complex.I)) (Complex.exp (b * Complex.I))
    rw [sub_add_cancel, hE] at this
    unfold Arc.Ok at hB; linarith
  have hAe : 0 ≤ (A.e : ℝ) / P60 := (norm_nonneg _).trans hA
  have k2 : ‖A.z * B.z - Complex.exp ((a + b : ℝ) * Complex.I)‖ ≤
      (A.e : ℝ) / P60 * (1 + (B.e : ℝ) / P60) + (B.e : ℝ) / P60 := by
    have e : A.z * B.z - Complex.exp ((a + b : ℝ) * Complex.I) =
        (A.z - Complex.exp (a * Complex.I)) * B.z +
          Complex.exp (a * Complex.I) * (B.z - Complex.exp (b * Complex.I)) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hA hB' (norm_nonneg _) hAe
    · rw [norm_mul, hE, one_mul]; exact hB
  unfold Arc.Ok
  have := norm_add_le ((A.mul B).z - A.z * B.z) (A.z * B.z - Complex.exp ((a + b : ℝ) * Complex.I))
  rw [sub_add_sub_cancel] at this
  refine this.trans ((add_le_add k1 k2).trans ?_)
  have r4 := (abs_le.1 r3).1
  have e3 : 2 / (P60 : ℝ) + ((A.e : ℝ) / P60 * (1 + (B.e : ℝ) / P60) + (B.e : ℝ) / P60) =
      (2 + A.e + B.e + A.e * B.e / P60) / P60 := by field_simp; ring
  rw [e3]
  refine div_le_div_of_nonneg_right ?_ h0.le
  simp only [Arc.mul]
  push_cast at r4 ⊢
  linarith

/-- the base angle `π/11520` -/
def arc0 : Arc := ⟨1152921461735756672, 314410562859727, 1000⟩

/-- `k`-fold product by repeated squaring, `n` binary digits -/
def Arc.pow (A : Arc) : ℕ → ℕ → Arc
  | 0, _ => ⟨P60, 0, 0⟩
  | n + 1, k => if k % 2 = 1 then ((A.mul A).pow n (k / 2)).mul A else (A.mul A).pow n (k / 2)

lemma Arc.pow_ok : ∀ (n k : ℕ) (A : Arc) (a : ℝ), k < 2 ^ n → A.Ok a → (A.pow n k).Ok (k * a) := by
  intro n
  induction n with
  | zero =>
    intro k A a hk _
    have : k = 0 := by simpa using hk
    subst this
    have h : (⟨P60, 0, 0⟩ : Arc).z = 1 := by
      apply Complex.ext <;> simp [Arc.z, P60]
    simp [Arc.pow, Arc.Ok, h]
  | succ n ih =>
    intro k A a hk hA
    have h1 := ih (k / 2) (A.mul A) (a + a) (by omega) (Arc.mul_ok hA hA)
    unfold Arc.pow
    split_ifs with h
    · have e : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = 2 * (k / 2) + 1)
      have := Arc.mul_ok h1 hA
      rwa [show (((k / 2 : ℕ) : ℝ)) * (a + a) + a = k * a by rw [e]; push_cast; ring] at this
    · have e : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k = 2 * (k / 2))
      rwa [show (((k / 2 : ℕ) : ℝ)) * (a + a) = k * a by rw [e]; ring] at h1

lemma arc0_ok : arc0.Ok (Real.pi / 11520) := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  set x := Real.pi / 11520 with hx
  have x1 : 3.14159265358979323846 / 11520 < x := by rw [hx]; linarith
  have x2 : x < 3.14159265358979323847 / 11520 := by rw [hx]; linarith
  have x0 : 0 < x := lt_trans (by norm_num) x1
  have hx1 : |x| ≤ 1 := by rw [abs_of_pos x0]; linarith
  have c := Real.cos_bound hx1
  have s := Real.sin_bound hx1
  rw [abs_of_pos x0] at c s
  have q1 : (3.14159265358979323846 / 11520) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) x1.le 2
  have q2 : x ^ 2 ≤ (3.14159265358979323847 / 11520) ^ 2 := pow_le_pow_left₀ x0.le x2.le 2
  have q3 : (3.14159265358979323846 / 11520) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) x1.le 3
  have q4 : x ^ 3 ≤ (3.14159265358979323847 / 11520) ^ 3 := pow_le_pow_left₀ x0.le x2.le 3
  have q5 : x ^ 4 ≤ (3.14159265358979323847 / 11520) ^ 4 := pow_le_pow_left₀ x0.le x2.le 4
  have q6 : x ^ 5 ≤ (3.14159265358979323847 / 11520) ^ 5 := pow_le_pow_left₀ x0.le x2.le 5
  rw [abs_le] at c s
  unfold Arc.Ok
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (arc0.z - Complex.exp ((x : ℝ) * Complex.I)).re =
      (1152921461735756672 : ℝ) / 1152921504606846976 - Real.cos x := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re]; simp [Arc.z, arc0, P60]
  have e2 : (arc0.z - Complex.exp ((x : ℝ) * Complex.I)).im =
      (314410562859727 : ℝ) / 1152921504606846976 - Real.sin x := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]; simp [Arc.z, arc0, P60]
  rw [e1, e2]
  have f1 : |(1152921461735756672 : ℝ) / 1152921504606846976 - Real.cos x| ≤
      800 / 1152921504606846976 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [c.1, c.2]
  have f2 : |(314410562859727 : ℝ) / 1152921504606846976 - Real.sin x| ≤
      200 / 1152921504606846976 := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [s.1, s.2]
  refine (add_le_add f1 f2).trans ?_
  norm_num [arc0, P60]

/-- enclosure of `cos (kπ/11520)`, `sin (kπ/11520)` -/
def arc (k : ℕ) : Arc := arc0.pow 14 k

lemma arc_bounds {k : ℕ} (hk : k < 2 ^ 14) {lo hi lo' hi' : ℤ}
    (h1 : lo * 1099511627776 ≤ (arc k).c - (arc k).e)
    (h2 : (arc k).c + (arc k).e ≤ hi * 1099511627776)
    (h3 : lo' * 1099511627776 ≤ (arc k).s - (arc k).e)
    (h4 : (arc k).s + (arc k).e ≤ hi' * 1099511627776) :
    ((lo : ℝ) ≤ 1048576 * Real.cos (k * (Real.pi / 11520)) ∧
      1048576 * Real.cos (k * (Real.pi / 11520)) ≤ hi) ∧
    ((lo' : ℝ) ≤ 1048576 * Real.sin (k * (Real.pi / 11520)) ∧
      1048576 * Real.sin (k * (Real.pi / 11520)) ≤ hi') := by
  have h := Arc.pow_ok 14 k arc0 _ hk arc0_ok
  change (arc k).Ok _ at h
  set a := (k : ℝ) * (Real.pi / 11520)
  generalize arc k = A at *
  have k1 := (Complex.abs_re_le_norm _).trans h
  have k2 := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at k1
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at k2
  simp only [Arc.z, P60_real] at k1 k2
  rw [abs_le] at k1 k2
  have h1' : (lo : ℝ) * 1099511627776 ≤ A.c - A.e := by exact_mod_cast h1
  have h2' : (A.c : ℝ) + A.e ≤ hi * 1099511627776 := by exact_mod_cast h2
  have h3' : (lo' : ℝ) * 1099511627776 ≤ A.s - A.e := by exact_mod_cast h3
  have h4' : (A.s : ℝ) + A.e ≤ hi' * 1099511627776 := by exact_mod_cast h4
  obtain ⟨k3, k4⟩ := k1
  obtain ⟨k5, k6⟩ := k2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma arc_cos_bounds {k : ℕ} (hk : k < 2 ^ 14) {lo hi : ℤ}
    (h1 : lo * 1099511627776 ≤ (arc k).c - (arc k).e)
    (h2 : (arc k).c + (arc k).e ≤ hi * 1099511627776) :
    (lo : ℝ) ≤ 1048576 * Real.cos (k * (Real.pi / 11520)) ∧
      1048576 * Real.cos (k * (Real.pi / 11520)) ≤ hi := by
  refine (arc_bounds hk h1 h2 (lo' := ((arc k).s - (arc k).e) / 1099511627776)
    (hi' := -(-((arc k).s + (arc k).e) / 1099511627776)) ?_ ?_).1
  · exact Int.ediv_mul_le _ (by norm_num)
  · have := Int.ediv_mul_le (-((arc k).s + (arc k).e)) (by norm_num : (1099511627776 : ℤ) ≠ 0)
    linarith

end TwoCap
