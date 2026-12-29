import TCHSH.Funcs
/-! Correctness of the checker's functions, second part. -/
open Finset
namespace TCHSH
open Eval

theorem sinc_tail {x : ℝ} (hx : |x| ≤ 8 / 5) :
    |Real.sinc x - ∑ k ∈ range 12, (-1) ^ k * x ^ (2 * k) / (2 * k + 1).factorial| ≤ 1 / 2 ^ 61 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [sum_range_succ]
  have hp : 0 < |x| := abs_pos.mpr h0
  have h := (trig_tail (x := x) (n := 12) (by norm_num at hx ⊢; linarith)).2
  have e : Real.sin x - ∑ k ∈ range 12, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial
      = x * (Real.sinc x - ∑ k ∈ range 12, (-1) ^ k * x ^ (2 * k) / (2 * k + 1).factorial) := by
    rw [Real.sinc_of_ne_zero h0, mul_sub, mul_sum, mul_div_cancel₀ _ h0]
    congr 1; exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
  rw [e, abs_mul] at h
  have h2 : |x| ^ 23 ≤ (8 / 5) ^ 23 := by gcongr
  have h3 : |x| ^ (2 * 12) / (2 * 12).factorial * 2 = |x| * (|x| ^ 23 / (2 * 12).factorial * 2) := by ring
  rw [h3] at h
  refine (le_of_mul_le_mul_left h hp).trans ?_
  have h4 : ((2 * 12).factorial : ℝ) = 620448401733239439360000 := by norm_num [Nat.factorial]
  rw [h4]
  calc _ ≤ (8 / 5 : ℝ) ^ 23 / 620448401733239439360000 * 2 := by gcongr
    _ ≤ _ := by norm_num

theorem cos_tail {x : ℝ} (hx : |x| ≤ 8 / 5) :
    |Real.cos x - ∑ k ∈ range 13, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial| ≤ 1 / 2 ^ 61 := by
  refine (trig_tail (x := x) (n := 13) (by norm_num at hx ⊢; linarith)).1.trans ?_
  have h4 : ((2 * 13).factorial : ℝ) = 403291461126605635584000000 := by norm_num [Nat.factorial]
  rw [h4]
  calc _ ≤ (8 / 5 : ℝ) ^ (2 * 13) / 403291461126605635584000000 * 2 := by gcongr
    _ ≤ _ := by norm_num

theorem last_ok {T : ℝ} (h : |T| ≤ 1 / 2 ^ 61) : |(1 + T) * 2 ^ 60 - ((1152921504606846976 : ℕ) : ℝ)| ≤ 1 := by
  rw [abs_le] at *; push_cast; constructor <;> norm_num at * <;> linarith [h.1, h.2]

section
variable {K L : Finset ℕ} {c : Cst} {z : ℕ → ℝ} {k : TM → Bool} (hc : CstFor K L c) (g0 : Geo K L z)
include hc g0

theorem sinc_ok {t : TM} {X : ℝ} (ht : Good K z t X) (h : Eval.sinc c t k = true) :
    ∃ r, Good K z r (Real.sinc X) ∧ k r = true := by
  unfold Eval.sinc at h
  obtain ⟨hX, h⟩ := small_ok g0 ht h
  obtain ⟨u, hu, h⟩ := mul_ok hc g0 ht ht h
  obtain ⟨r, hr, -, h⟩ := con_ok hc g0 h
  have hT := sinc_tail hX
  obtain ⟨T, eT⟩ : ∃ T, T = Real.sinc X - ∑ k ∈ range 12, (-1) ^ k * X ^ (2 * k) / (2 * k + 1).factorial := ⟨_, rfl⟩
  rw [← eT] at hT
  obtain ⟨r', hr', h⟩ := series_ok hc g0 hu sincCo [(true, 1 / 25852016738884976640000), (false, 1 / 51090942171709440000), (true, 1 / 121645100408832000), (false, 1 / 355687428096000), (true, 1 / 1307674368000), (false, 1 / 6227020800), (true, 1 / 39916800), (false, 1 / 362880), (true, 1 / 5040), (false, 1 / 120), (true, 1 / 6), (false, 1 + T)] (by
      unfold sincCo
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      exact .cons ⟨rfl, last_ok hT⟩ .nil) r _ hr h
  refine ⟨r', ?_, h⟩
  convert hr' using 1
  rw [eT]; simp only [horn, sg, sum_range_succ, range_zero, sum_empty]; norm_num [Nat.factorial]; ring

theorem cos_ok {t : TM} {X : ℝ} (ht : Good K z t X) (h : Eval.cos c t k = true) :
    ∃ r, Good K z r (Real.cos X) ∧ k r = true := by
  unfold Eval.cos at h
  obtain ⟨hX, h⟩ := small_ok g0 ht h
  obtain ⟨u, hu, h⟩ := mul_ok hc g0 ht ht h
  obtain ⟨r, hr, -, h⟩ := con_ok hc g0 h
  have hT := cos_tail hX
  obtain ⟨T, eT⟩ : ∃ T, T = Real.cos X - ∑ k ∈ range 13, (-1) ^ k * X ^ (2 * k) / (2 * k).factorial := ⟨_, rfl⟩
  rw [← eT] at hT
  obtain ⟨r', hr', h⟩ := series_ok hc g0 hu cosCo [(false, 1 / 620448401733239439360000), (true, 1 / 1124000727777607680000), (false, 1 / 2432902008176640000), (true, 1 / 6402373705728000), (false, 1 / 20922789888000), (true, 1 / 87178291200), (false, 1 / 479001600), (true, 1 / 3628800), (false, 1 / 40320), (true, 1 / 720), (false, 1 / 24), (true, 1 / 2), (false, 1 + T)] (by
      unfold cosCo
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      refine .cons ⟨rfl, by norm_num [abs_le]⟩ ?_
      exact .cons ⟨rfl, last_ok hT⟩ .nil) r _ hr h
  refine ⟨r', ?_, h⟩
  convert hr' using 1
  rw [eT]; simp only [horn, sg, sum_range_succ, range_zero, sum_empty]; norm_num [Nat.factorial]; ring

theorem sin_ok {t : TM} {X : ℝ} (ht : Good K z t X) (h : Eval.sin c t k = true) :
    ∃ r, Good K z r (Real.sin X) ∧ k r = true := by
  unfold Eval.sin at h
  obtain ⟨u, hu, h⟩ := sinc_ok hc g0 ht h
  obtain ⟨r, hr, h⟩ := mul_ok hc g0 hu ht h
  refine ⟨r, ?_, h⟩
  rcases eq_or_ne X 0 with rfl | h0
  · simpa using hr
  · rwa [Real.sinc_of_ne_zero h0, div_mul_cancel₀ _ h0] at hr

theorem invStep_ok {x two : TM} {X T : ℝ} (hx : Good K z x X) (h2 : Good K z two T) : ∀ (n : ℕ) (r : TM), r.e = 0 →
    (∃ R, Good K z r R) → Eval.invStep c x two n r k = true → ∃ r', r'.e = 0 ∧ (∃ R, Good K z r' R) ∧ k r' = true := by
  intro n
  induction n with
  | zero => intro r h0 hr h; exact ⟨r, h0, hr, h⟩
  | succ n ih =>
    rintro r h0 ⟨R, hr⟩ h
    obtain ⟨_, h3, h⟩ := mul_ok hc g0 hx hr h
    obtain ⟨_, h4, h⟩ := sub_ok hc h2 h3 h
    obtain ⟨_, h5, h⟩ := mul_ok hc g0 hr h4 h
    exact ih _ rfl h5.exact h

theorem inv_ok {x : TM} {X : ℝ} (hx : Good K z x X) (h : Eval.inv c x k = true) : ∃ r, Good K z r X⁻¹ ∧ k r = true := by
  unfold Eval.inv at h
  obtain ⟨_, h2, -, h⟩ := con_ok hc g0 h
  obtain ⟨_, h1, -, h⟩ := con_ok hc g0 h
  obtain ⟨_, h0, -, h⟩ := con_ok hc g0 h
  obtain ⟨r, e0, ⟨R, hr⟩, h⟩ := invStep_ok hc g0 hx h2 3 _ rfl h0.exact h
  obtain ⟨_, h3, h⟩ := mul_ok hc g0 hx hr h
  obtain ⟨d, h4, h⟩ := sub_ok hc h1 h3 h
  simp only [force_eq] at h; obtain ⟨hb, h⟩ := need_iff h
  have hb : 2 * (d.e + d.a) ≤ O := Nat.le_of_ble_eq_true hb
  rw [O_eq] at hb
  have h5 := h4.abs_le g0
  have h6 := hr.abs_le g0
  rw [e0, Nat.cast_zero, add_zero] at h6
  have e1' : ((O : ℕ) : ℝ) / 2 ^ 60 = 1 := by norm_num [O]
  rw [e1', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)] at h5
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)] at h6
  have hb' : 2 * ((d.e : ℝ) + d.a) ≤ 2 ^ 60 := by exact_mod_cast hb
  have h7 := inv_near (R := R) (X := X) (ε := ((d.a : ℝ) + d.e) / 2 ^ 60) (by rw [div_le_iff₀ (by positivity)]; linarith)
    (by rw [le_div_iff₀ (by positivity)]; exact h5)
  refine ⟨_, hr.near e0 ?_, h⟩
  have h8 : |X⁻¹ - R| * 2 ^ 60 ≤ (2 * r.a * (d.e + d.a) : ℝ) / 2 ^ 60 := by
    calc _ ≤ 2 * |R| * (((d.a : ℝ) + d.e) / 2 ^ 60) * 2 ^ 60 := by gcongr
      _ = 2 * (|R| * 2 ^ 60) * ((d.e : ℝ) + d.a) / 2 ^ 60 := by ring
      _ ≤ _ := by gcongr
  exact h8.trans (div_up (N := 2 * r.a * (d.e + d.a)) (by push_cast; exact le_rfl))
end
end TCHSH
#print axioms TCHSH.sin_ok
#print axioms TCHSH.cos_ok
#print axioms TCHSH.inv_ok
