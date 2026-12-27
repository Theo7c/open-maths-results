import S9.RLaplace
import S9.Limits

/-! # Section 9, step 5: the negative axis (9.2)

If `Φ(p) = 0` on `(0,1)` then, with `m = ∫_0^1 p`,
`e^{-ρ}ρ^α(Δ_p - Δ_0)(-ρ^α) = Σ_{n≥0} ρ^{-nβ} m^{n+1}/((n+1)! α^{n+2}) + O(e^{-ρ})`, `ρ ≥ 1`.
This is (9.6).  Hypotheses used: `Sec1Series` and `Sec5`. -/

open MeasureTheory Set Filter Topology

namespace AIM397.S9

open AIM397.NonrealZero AIM397.Assembly

/-- `m = ∫_0^1 p`. -/
noncomputable def mean (p : ℝ → ℝ) : ℝ := ∫ t in Ioo (0 : ℝ) 1, p t

/-- `a_n = m^{n+1}/((n+1)! α^{n+1})`. -/
noncomputable def co (m : ℝ) (n : ℕ) : ℝ := m ^ (n + 1) / ((n + 1).factorial * alpha ^ (n + 1))

/-- The mass bound (5.2) for `μ_{n+1}`. -/
noncomputable def bd (M : ℝ) (n : ℕ) : ℝ := 2 ^ (n + 1 + 1) * M ^ (n + 1) / (n + 1).factorial

lemma bd_nonneg {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 ≤ bd M n := by unfold bd; positivity

lemma bd_summable (M : ℝ) : Summable (bd M) := by
  refine (((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (2 * M))).mul_left 2).congr
    fun n => ?_
  rw [bd, mul_pow, pow_succ 2 (n + 1)]; ring

lemma alpha_pos : 0 < alpha := by norm_num [alpha]

lemma co_norm_summable (m : ℝ) : Summable fun n => |co m n| := by
  refine ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (|m| / alpha))).congr
    fun n => ?_
  have := alpha_pos
  rw [co, abs_div, abs_pow, abs_of_pos (by positivity : 0 < ((n + 1).factorial : ℝ) * alpha ^ (n + 1)),
    div_pow, div_div, mul_comm (alpha ^ (n + 1))]

lemma c_pos' : 0 < c := div_pos
  (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])) Real.pi_pos

/-- `Δ_0 = f_0` for every potential. -/
lemma char_zero_fTerm (h1 : Sec1Series) (p : ℝ → ℝ) {D₀ : ℂ → ℂ}
    (hD₀ : IsCharFun (9 / 5) (fun _ => 0) D₀) (lam : ℂ) : D₀ lam = fTerm p 0 lam := by
  have h := (h1 (fun _ => 0) continuousOn_const D₀ hD₀ lam).2
  have h2 : HasSum (fun n => fTerm (fun _ => 0) n lam) (fTerm (fun _ => 0) 0 lam) :=
    hasSum_single 0 fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [fTerm]
  rw [h.unique h2]
  simp [fTerm]

/-- The functions `E_1(p)`, `I^{(n-1)β}E_n(p)` (`n ≥ 2`), indexed by `n - 1`. -/
noncomputable def GF (p : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => E 1 p
  | m + 1 => PhiTerm p m

lemma beta_pos : 0 < Assembly.beta := by norm_num [Assembly.beta]

/-- One term: what `Sec5` gives for `f_{n+1}`. -/
lemma term_bound (h5 : Sec5) {p : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hp : ContinuousOn p (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |p t| ≤ M) (n : ℕ) :
    IntegrableOn (E (n + 1) p) (Ioo 0 1) ∧
    c / alpha * ∫ v in Ioo (0 : ℝ) 1, |E (n + 1) p v| ≤ bd M n ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ∃ X : ℝ,
      ((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) * fTerm p (n + 1) (-((ρ ^ alpha : ℝ) : ℂ)) =
        ((ρ ^ (-((n : ℝ) * Assembly.beta)) * (co (mean p) n / alpha) + X : ℝ) : ℂ) ∧
      |X + c / alpha * ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p n v| ≤
        Real.exp (-ρ) * ((1 + Real.exp 1) * bd M n) := by
  have hk : 0 < c / alpha := div_pos c_pos' alpha_pos
  obtain ⟨hE, P, N, hP, hN, ht, hd, hL⟩ := (h5 p M hp hb).2 (n + 1) (by omega)
  have hB := bd_nonneg hM n
  have hd' : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ico 0 1 →
      (P s).toReal - (N s).toReal = -(c / alpha) * ∫ v in s, E (n + 1) p v := hd
  have b1 := mu_L1 hk hB hE ht hd'
  refine ⟨hE, b1, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  set J := (∫ v, Real.exp (-(ρ * v)) ∂P) - ∫ v, Real.exp (-(ρ * v)) ∂N with hJ
  have b2 := mu_laplace hB hE hP hN ht hd' hρ0.le
  rw [← hJ] at b2
  refine ⟨ρ ^ (-((n : ℝ) * Assembly.beta)) * J, ?_, ?_⟩
  · rw [hL ρ hρ0]
    congr 1
    have e1 : (((n + 1 : ℕ) : ℝ) - 1) = n := by push_cast; ring
    rw [e1, mul_add]
    congr 2
    rw [co, mean, pow_succ alpha (n + 1), div_div, mul_assoc]
  · have hle : ρ ^ (-((n : ℝ) * Assembly.beta)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hρ (by have := beta_pos; simp; positivity)
    have hpos : 0 < ρ ^ (-((n : ℝ) * Assembly.beta)) := by positivity
    set I := ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * E (n + 1) p v with hI
    -- comparison of `ρ^{-κ} ∫ e^{-ρv}E` with `∫ e^{-ρv} I^κ E`
    have b3 : c / alpha * |(∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p n v) -
        ρ ^ (-((n : ℝ) * Assembly.beta)) * I| ≤ Real.exp (-ρ) * (Real.exp 1 * bd M n) := by
      cases n with
      | zero =>
        have : (∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p 0 v) = I := rfl
        rw [this]
        simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, one_mul, sub_self, abs_zero,
          mul_zero]
        positivity
      | succ m =>
        have hκ : 0 < ((m : ℝ) + 1) * Assembly.beta := by have := beta_pos; positivity
        have h := RL_tail hκ hρ hE
        have e : (((m + 1 : ℕ) : ℝ) * Assembly.beta) = ((m : ℝ) + 1) * Assembly.beta := by
          push_cast; ring
        rw [e]
        have h' : |(∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p (m + 1) v) -
            ρ ^ (-(((m : ℝ) + 1) * Assembly.beta)) * I| ≤
              Real.exp (1 - ρ) * ∫ s in Ioo (0 : ℝ) 1, |E (m + 1 + 1) p s| := h
        calc _ ≤ c / alpha * (Real.exp (1 - ρ) * ∫ s in Ioo (0 : ℝ) 1, |E (m + 1 + 1) p s|) := by
              gcongr
          _ = Real.exp (1 - ρ) * (c / alpha * ∫ s in Ioo (0 : ℝ) 1, |E (m + 1 + 1) p s|) := by ring
          _ ≤ Real.exp (1 - ρ) * bd M (m + 1) := by gcongr
          _ = _ := by rw [show 1 - ρ = -ρ + 1 by ring, Real.exp_add]; ring
    set K := ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p n v
    set q := ρ ^ (-((n : ℝ) * Assembly.beta))
    have e : q * J + c / alpha * K = q * (J + c / alpha * I) + c / alpha * (K - q * I) := by ring
    rw [e]
    calc _ ≤ |q * (J + c / alpha * I)| + |c / alpha * (K - q * I)| := abs_add_le _ _
      _ = q * |J + c / alpha * I| + c / alpha * |K - q * I| := by
          rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos hk]
      _ ≤ 1 * (Real.exp (-ρ) * bd M n) + Real.exp (-ρ) * (Real.exp 1 * bd M n) := by gcongr
      _ = _ := by ring

/-- The paper's claim that `ℳ` vanishes on `[0,1)`: `Σ_n ∫_0^1 e^{-ρv} I^{(n-1)β}E_n = 0`. -/
lemma sum_zero (h5 : Sec5) {p : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hp : ContinuousOn p (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |p t| ≤ M) (h0 : ∀ v ∈ Ioo (0 : ℝ) 1, PhiFun p v = 0)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    HasSum (fun n => ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p n v) 0 := by
  have hk : 0 < c / alpha := div_pos c_pos' alpha_pos
  have hκ : ∀ m : ℕ, 0 < ((m : ℝ) + 1) * Assembly.beta := fun m => by
    have := beta_pos; positivity
  have hE := fun n => (term_bound h5 hM hp hb n).1
  have hE1 := fun n => (term_bound h5 hM hp hb n).2.1
  have hn : ∀ m, IntegrableOn (fun v => Real.exp (-(ρ * v)) * GF p (m + 1) v) (Ioo 0 1) ∧
      ∫ v in Ioo (0 : ℝ) 1, |Real.exp (-(ρ * v)) * GF p (m + 1) v| ≤
        ∫ s in Ioo (0 : ℝ) 1, |E (m + 1 + 1) p s| := fun m => RL_near (hκ m) hρ (hE (m + 1))
  have hs : Summable fun m => ∫ v in Ioo (0 : ℝ) 1, ‖Real.exp (-(ρ * v)) * GF p (m + 1) v‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      (((summable_nat_add_iff 1).2 (bd_summable M)).mul_left (c / alpha)⁻¹)
    refine ((hn m).2).trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ hk, mul_comm]
    exact hE1 (m + 1)
  have h := hasSum_integral_of_summable_integral_norm (fun m => (hn m).1) hs
  have e : ∫ v in Ioo (0 : ℝ) 1, ∑' m, Real.exp (-(ρ * v)) * GF p (m + 1) v =
      -∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p 0 v := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    rw [tsum_mul_left]
    have h1 := h0 v hv
    rw [PhiFun, ← (h5 p M hp hb).1 v hv] at h1
    have h2 : ∑' m, GF p (m + 1) v = -GF p 0 v := by
      change ∑' m, PhiTerm p m v = -E 1 p v
      linarith
    rw [h2]; ring
  rw [e] at h
  have h2 := (hasSum_nat_add_iff (f := fun n =>
    ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p n v) 1).1 h
  simpa using h2

lemma main_summable (m : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Summable fun n : ℕ => ρ ^ (-((n : ℝ) * Assembly.beta)) * (co m n / alpha) := by
  have hα := alpha_pos
  refine Summable.of_norm_bounded ((co_norm_summable m).div_const alpha) fun n => ?_
  have hle : ρ ^ (-((n : ℝ) * Assembly.beta)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hρ (by have := beta_pos; simp; positivity)
  have h0 : 0 ≤ ρ ^ (-((n : ℝ) * Assembly.beta)) := Real.rpow_nonneg (by linarith) _
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs, abs_div, abs_of_pos hα]
  exact mul_le_of_le_one_left (by positivity) hle

/-- **(9.6).** -/
theorem neg_axis (h1 : Sec1Series) (h5 : Sec5) {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1))
    (h0 : ∀ v ∈ Ioo (0 : ℝ) 1, PhiFun p v = 0) {D D₀ : ℂ → ℂ} (hD : IsCharFun (9 / 5) p D)
    (hD₀ : IsCharFun (9 / 5) (fun _ => 0) D₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 1 ≤ ρ →
      ‖((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) *
          (D (-((ρ ^ alpha : ℝ) : ℂ)) - D₀ (-((ρ ^ alpha : ℝ) : ℂ))) -
        ((∑' n : ℕ, ρ ^ (-((n : ℝ) * Assembly.beta)) * (co (mean p) n / alpha) : ℝ) : ℂ)‖ ≤
          C * Real.exp (-ρ) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, |p t| ≤ M := hM
  refine ⟨∑' n, (1 + Real.exp 1) * bd M n,
    tsum_nonneg fun n => mul_nonneg (by positivity) (bd_nonneg hM0 n), fun ρ hρ => ?_⟩
  set lam : ℂ := -((ρ ^ alpha : ℝ) : ℂ) with hlam
  set w : ℂ := ((Real.exp (-ρ) * ρ ^ alpha : ℝ) : ℂ) with hw
  choose X hX1 hX2 using fun n => (term_bound h5 hM0 hp hb n).2.2 ρ hρ
  have hsum := (h1 p hp D hD lam).2
  have hsum1 : HasSum (fun n => fTerm p (n + 1) lam) (D lam - D₀ lam) := by
    have h := (hasSum_nat_add_iff' 1).2 hsum
    simpa [char_zero_fTerm h1 p hD₀ lam] using h
  have hsum2 : HasSum (fun n : ℕ => ((ρ ^ (-((n : ℝ) * Assembly.beta)) * (co (mean p) n / alpha) +
      X n : ℝ) : ℂ)) (w * (D lam - D₀ lam)) := by
    have h := hsum1.mul_left w
    have e : (fun n => w * fTerm p (n + 1) lam) = fun n : ℕ =>
        ((ρ ^ (-((n : ℝ) * Assembly.beta)) * (co (mean p) n / alpha) + X n : ℝ) : ℂ) := funext hX1
    rwa [e] at h
  have hS := (main_summable (mean p) hρ).hasSum
  have hz := ((sum_zero h5 hM0 hp hb h0 hρ).mul_left (c / alpha))
  rw [mul_zero] at hz
  have hXs : HasSum (fun n => (((X n + c / alpha *
      ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(ρ * v)) * GF p n v : ℝ)) : ℂ))
      (w * (D lam - D₀ lam) - ((∑' n : ℕ, ρ ^ (-((n : ℝ) * Assembly.beta)) *
        (co (mean p) n / alpha) : ℝ) : ℂ)) := by
    have hS' := Complex.ofRealCLM.hasSum hS
    have hz' := Complex.ofRealCLM.hasSum hz
    have h := (hsum2.sub hS').add hz'
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero, add_zero] at h
    refine h.congr_fun fun n => ?_
    push_cast; ring
  rw [← hXs.tsum_eq]
  have hbs : Summable fun n => Real.exp (-ρ) * ((1 + Real.exp 1) * bd M n) :=
    ((bd_summable M).mul_left _).mul_left _
  refine (tsum_of_norm_bounded hbs.hasSum fun n => ?_).trans ?_
  · rw [Complex.norm_real]; exact hX2 n
  · rw [tsum_mul_left, mul_comm]

end AIM397.S9
