/-
M4, step 5: the averaged one-step estimates are summed, giving the limits of the averaged resolvent
traces of the product of projections for all small real arguments.
-/
import Mathlib
import Product
import Recur

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The moving argument. -/
noncomputable def xmov (d : ℕ) (p : ℝ) (n : ℕ) : ℝ := p * Real.exp ((n / d : ℝ) * (1 - p))

lemma xmov_end (hd : 0 < d) (p : ℝ) : xmov d p d = xp p := by
  have : (d : ℝ) ≠ 0 := by positivity
  rw [xmov, xp, div_self this, one_mul]

lemma xmov_le {p : ℝ} (hp : |p| ≤ 1 / 32) {n : ℕ} (hn : n ≤ d) (hd : 0 < d) :
    |xmov d p n| ≤ 1 / 8 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨p1, p2⟩ := pq_facts hp
  have ht : (n / d : ℝ) ≤ 1 := by rw [div_le_one hd0]; exact_mod_cast hn
  have ht0 : (0 : ℝ) ≤ n / d := by positivity
  have h1 : (n / d : ℝ) * (1 - p) ≤ 33 / 32 := by nlinarith
  rw [xmov, abs_mul, Real.abs_exp]
  have h2 : Real.exp ((n / d : ℝ) * (1 - p)) ≤ 4 := by
    refine (Real.exp_le_exp.2 h1).trans ?_
    rw [show (33 / 32 : ℝ) = 1 + 1 / 32 by norm_num, Real.exp_add]
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 32) (by norm_num) (by norm_num)
    have h5 : Real.exp (1 / 32) ≤ 1.04 := h4.trans (by norm_num)
    have := Real.exp_pos 1
    have := Real.exp_pos (1 / 32 : ℝ)
    calc _ ≤ (2.7182818286 : ℝ) * 1.04 := by gcongr
      _ ≤ 4 := by norm_num
  calc _ ≤ 1 / 32 * (4 : ℝ) := by gcongr
    _ = _ := by norm_num

lemma xmov_step (hd : 0 < d) (p : ℝ) (n : ℕ) :
    xmov d p n = xmov d p (n + 1) * Real.exp (-((1 - p) / d)) := by
  have : (d : ℝ) ≠ 0 := by positivity
  rw [xmov, xmov, mul_assoc, ← Real.exp_add]
  congr 2
  push_cast; field_simp; ring

/-- Total deviation of the three traces from their limit profile after `n` steps. -/
noncomputable def err (p q : ℝ) (A : Mat) (n : ℕ) : ℝ :=
  |ntr (res (xmov d p n) A) - (1 - p)⁻¹| + |ntr (res (xmov d q n) Aᵀ) - (1 - q)⁻¹|
    + |ntr (res (xmov d p n) A * res (xmov d q n) Aᵀ) - bsol p q (n / d)|

lemma ntr_res_transpose (x : ℝ) (A : Mat) : ntr (res x Aᵀ) = ntr (res x A) := by
  rw [← res_transpose, ntr, ntr, trace_transpose]

lemma F_lip {p q b B : ℝ} (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) (hb : |b| ≤ 2) (hB : 0 ≤ B)
    (hB' : B ≤ 2) :
    |(1 - p) * (1 - q) * b * (b - (1 - p)⁻¹ - (1 - q)⁻¹ + 1)
      - (1 - p) * (1 - q) * B * (B - (1 - p)⁻¹ - (1 - q)⁻¹ + 1)| ≤ 8 * |b - B| := by
  obtain ⟨p1, p2⟩ := pq_facts hp
  obtain ⟨q1, q2⟩ := pq_facts hq
  have i1 : (1 - p)⁻¹ ≤ 32 / 31 := (inv_anti₀ (by norm_num) p1).trans (by norm_num)
  have i2 : (1 - q)⁻¹ ≤ 32 / 31 := (inv_anti₀ (by norm_num) q1).trans (by norm_num)
  have i3 : 0 < (1 - p)⁻¹ := inv_pos.2 (by linarith)
  have i4 : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
  have hb' := abs_le.1 hb
  have e : (1 - p) * (1 - q) * b * (b - (1 - p)⁻¹ - (1 - q)⁻¹ + 1)
      - (1 - p) * (1 - q) * B * (B - (1 - p)⁻¹ - (1 - q)⁻¹ + 1)
      = (1 - p) * (1 - q) * (b + B - (1 - p)⁻¹ - (1 - q)⁻¹ + 1) * (b - B) := by ring
  rw [e, abs_mul]
  gcongr
  rw [abs_mul]
  have h1 : |(1 - p) * (1 - q)| ≤ 33 / 32 * (33 / 32) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p), abs_of_nonneg (by linarith : 0 ≤ 1 - q)]
    gcongr
  have h2 : |b + B - (1 - p)⁻¹ - (1 - q)⁻¹ + 1| ≤ 6 := by rw [abs_le]; constructor <;> linarith
  calc _ ≤ 33 / 32 * (33 / 32) * (6 : ℝ) := by gcongr
    _ ≤ 8 := by norm_num

lemma err_step (hd : 4 ≤ d) {A : Mat} (hA : ‖A‖ ≤ 1) {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) {p q : ℝ}
    (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) {n : ℕ} (hn : n < d) :
    err p q ((1 - vecMulVec v v) * A) (n + 1) ≤ (1 + 6000 / d) * err p q A n
      + (6000 / d * devSum (xmov d p (n + 1)) (xmov d q (n + 1)) A v
        + 6000 / d * devSum (xmov d q (n + 1)) (xmov d p (n + 1)) A v + 6000 / d * (1 / d)) := by
  have hd1 : 0 < d := by omega
  have hd0 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < d := by linarith
  obtain ⟨p1, p2⟩ := pq_facts hp
  obtain ⟨q1, q2⟩ := pq_facts hq
  have hx := xmov_le hp hn.le hd1
  have hx' := xmov_le (n := n + 1) hp hn hd1
  have hy := xmov_le hq hn.le hd1
  have hy' := xmov_le (n := n + 1) hq hn hd1
  obtain ⟨s1, s2⟩ := one_step hd hA hv p1 p2 q1 q2 hx hx' hy hy' (xmov_step hd1 p n)
    (xmov_step hd1 q n)
  obtain ⟨s3, -⟩ := one_step hd hA hv q1 q2 p1 p2 hy hy' hx hx' (xmov_step hd1 q n)
    (xmov_step hd1 p n)
  have hAt : ‖Aᵀ‖ ≤ 1 := by rwa [norm_transpose']
  obtain ⟨-, -, r1, -⟩ := res_facts hA hx
  obtain ⟨-, -, r2, -⟩ := res_facts hAt hy
  have hb : |ntr (res (xmov d p n) A * res (xmov d q n) Aᵀ)| ≤ 2 := by
    refine (abs_ntr_le _).trans ((norm_mul_le _ _).trans ?_)
    calc _ ≤ (8 / 7 : ℝ) * (8 / 7) := by gcongr
      _ ≤ 2 := by norm_num
  have ht : (n / d : ℝ) + 1 / d ≤ 1 := by
    rw [← add_div, div_le_one hd2]; exact_mod_cast hn
  have ht0 : (0 : ℝ) ≤ n / d := by positivity
  have hδ : (0 : ℝ) < 1 / d := by positivity
  have hδ4 : (1 / d : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd0
  obtain ⟨c1, c2⟩ := bsol_bound hp hq ht0 (by linarith)
  have hF := F_lip hp hq hb c1 c2
  have hS := bsol_step hp hq ht0 hδ.le hδ4 ht
  have et : ((n + 1 : ℕ) / d : ℝ) = n / d + 1 / d := by push_cast; ring
  have dn1 := devSum_nonneg (xmov d p (n + 1)) (xmov d q (n + 1)) A v
  have dn2 := devSum_nonneg (xmov d q (n + 1)) (xmov d p (n + 1)) A v
  simp only [err, et]
  rw [ntr_res_transpose (xmov d p n)] at s3
  rw [← ntr_res_transpose (xmov d q (n + 1)), ← ntr_res_transpose (xmov d q n)] at s3
  have e100 : (100 / d : ℝ) = 100 * (1 / d) := by ring
  have e5000 : (5000 / d : ℝ) = 5000 * (1 / d) := by ring
  have e6000 : (6000 / d : ℝ) = 6000 * (1 / d) := by ring
  rw [e100] at s1 s3
  rw [e5000] at s2
  rw [e6000]
  set δ : ℝ := 1 / d
  set D1 := devSum (xmov d p (n + 1)) (xmov d q (n + 1)) A v
  set D2 := devSum (xmov d q (n + 1)) (xmov d p (n + 1)) A v
  set A' := (1 - vecMulVec v v) * A
  set a := ntr (res (xmov d p n) A)
  set a₂ := ntr (res (xmov d q n) Aᵀ)
  set b := ntr (res (xmov d p n) A * res (xmov d q n) Aᵀ)
  set a' := ntr (res (xmov d p (n + 1)) A')
  set a₂' := ntr (res (xmov d q (n + 1)) A'ᵀ)
  set b' := ntr (res (xmov d p (n + 1)) A' * res (xmov d q (n + 1)) A'ᵀ)
  set B := bsol p q (n / d)
  set B' := bsol p q (n / d + δ)
  set Fb := (1 - p) * (1 - q) * b * (b - (1 - p)⁻¹ - (1 - q)⁻¹ + 1)
  set FB := (1 - p) * (1 - q) * B * (B - (1 - p)⁻¹ - (1 - q)⁻¹ + 1)
  have t1 : |a' - (1 - p)⁻¹| ≤ |a' - a| + |a - (1 - p)⁻¹| := abs_sub_le _ _ _
  have t2 : |a₂' - (1 - q)⁻¹| ≤ |a₂' - a₂| + |a₂ - (1 - q)⁻¹| := abs_sub_le _ _ _
  have t3 : |b' - B'| ≤ |b' - b - δ * Fb| + |b - B| + δ * |Fb - FB| + |B' - B - δ * FB| := by
    have e : b' - B' = (b' - b - δ * Fb) + (b - B) + δ * (Fb - FB) - (B' - B - δ * FB) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hδ]
    gcongr
    exact abs_add_le _ _
  have t4 : δ * |Fb - FB| ≤ δ * (8 * |b - B|) := by gcongr
  set u := |a - (1 - p)⁻¹|
  set w := |a₂ - (1 - q)⁻¹|
  set z := |b - B|
  have hu : 0 ≤ δ * u := by positivity
  have hw : 0 ≤ δ * w := by positivity
  have hz : 0 ≤ δ * z := by positivity
  have h1 : 0 ≤ δ * D1 := by positivity
  have h2 : 0 ≤ δ * D2 := by positivity
  have h3 : 0 ≤ δ * δ := by positivity
  have E1 : 100 * δ * (D1 + δ + u + w) = 100 * (δ * D1) + 100 * (δ * δ) + 100 * (δ * u)
    + 100 * (δ * w) := by ring
  have E2 : 5000 * δ * (D1 + δ + u + w) = 5000 * (δ * D1) + 5000 * (δ * δ) + 5000 * (δ * u)
    + 5000 * (δ * w) := by ring
  have E3 : 100 * δ * (D2 + δ + w + u) = 100 * (δ * D2) + 100 * (δ * δ) + 100 * (δ * w)
    + 100 * (δ * u) := by ring
  rw [E1] at s1
  rw [E2] at s2
  rw [E3] at s3
  have E4 : (1 + 6000 * δ) * (u + w + z) + (6000 * δ * D1 + 6000 * δ * D2 + 6000 * δ * δ)
      = u + w + z + 6000 * (δ * u) + 6000 * (δ * w) + 6000 * (δ * z) + 6000 * (δ * D1)
        + 6000 * (δ * D2) + 6000 * (δ * δ) := by ring
  rw [E4]
  have E5 : δ * (8 * z) = 8 * (δ * z) := by ring
  rw [E5] at t4
  have E6 : 10 * δ ^ 2 = 10 * (δ * δ) := by ring
  rw [E6] at hS
  linarith

lemma err_zero (hd : 0 < d) {p q : ℝ} (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) :
    err p q (1 : Mat) 0 = 0 := by
  obtain ⟨p1, p2⟩ := pq_facts hp
  obtain ⟨q1, q2⟩ := pq_facts hq
  have h : ∀ {r : ℝ}, 31 / 32 ≤ 1 - r → res r (1 : Mat) = (1 - r)⁻¹ • 1 := by
    intro r hr
    refine inv_eq_right_inv ?_
    have : 1 - r ≠ 0 := by linarith
    rw [show (1 : Mat) - r • 1 = (1 - r) • 1 by rw [sub_smul, one_smul], smul_mul_smul_comm,
      mul_inv_cancel₀ this, one_smul, one_mul]
  have e : ∀ r, xmov d r 0 = r := fun r => by simp [xmov]
  rw [err, e, e, transpose_one, h p1, h q1, smul_mul_smul_comm, one_mul, ntr_smul, ntr_smul,
    ntr_smul, ntr_one hd]
  simp [bsol_zero hp hq]

lemma m_err (p q : ℝ) (n k : ℕ) : Measurable fun z : Fin d → Fin d → ℝ => err p q (pp z n) k := by
  have h := em_pp (d := d) n
  exact ((((m_ntr (em_res h _)).sub_const _).abs).add (((m_ntr (em_res h.tr _)).sub_const _).abs)).add
    ((m_ntr ((em_res h _).mul (em_res h.tr _))).sub_const _).abs

lemma err_nonneg (p q : ℝ) (A : Mat) (n : ℕ) : 0 ≤ err p q A n := by unfold err; positivity

/-- **The averaged deviation after all `d` steps is `O(1/√d)`.** -/
theorem err_avg (hd : 4 ≤ d) {p q : ℝ} (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) :
    ∫⁻ z, ENNReal.ofReal (err p q (pp z d) d) ∂colLaw d
      ≤ ENNReal.ofReal (Real.exp 6000 * (6000 * (28 * Cq / √d + 1 / d))) := by
  have hd1 : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hC : 0 ≤ Cq := by have := kap_nonneg; unfold Cq; linarith
  refine gronwall_enn (e := fun n => ∫⁻ z, ENNReal.ofReal (err p q (pp z n) n) ∂colLaw d)
    (by norm_num) (by positivity) hd1 ?_ ?_
  · simp [pp, err_zero hd1 hp hq]
  intro n hn
  have hx' := xmov_le (n := n + 1) hp hn hd1
  have hy' := xmov_le (n := n + 1) hq hn hd1
  set D1 := fun z : Fin d → Fin d → ℝ =>
    devSum (xmov d p (n + 1)) (xmov d q (n + 1)) (pp z n) (nv (colN z n))
  set D2 := fun z : Fin d → Fin d → ℝ =>
    devSum (xmov d q (n + 1)) (xmov d p (n + 1)) (pp z n) (nv (colN z n))
  have m1 : Measurable D1 := m_devSum (em_pp n) (ev_nv (ev_col n)) _ _
  have m2 : Measurable D2 := m_devSum (em_pp n) (ev_nv (ev_col n)) _ _
  have m0 := m_err (d := d) p q n n
  have i1 : ∫⁻ z, ENNReal.ofReal (D1 z) ∂colLaw d ≤ _ := devSum_step hn hx' hy'
  have i2 : ∫⁻ z, ENNReal.ofReal (D2 z) ∂colLaw d ≤ _ := devSum_step hn hy' hx'
  have h60 : (0 : ℝ) ≤ 6000 / d := by positivity
  calc ∫⁻ z, ENNReal.ofReal (err p q (pp z (n + 1)) (n + 1)) ∂colLaw d
      ≤ ∫⁻ z, (ENNReal.ofReal (1 + 6000 / d) * ENNReal.ofReal (err p q (pp z n) n)
          + (ENNReal.ofReal (6000 / d) * ENNReal.ofReal (D1 z)
            + ENNReal.ofReal (6000 / d) * ENNReal.ofReal (D2 z)
            + ENNReal.ofReal (6000 / d * (1 / d)))) ∂colLaw d := by
        refine lintegral_mono_ae ((col_ne_zero hn).mono fun z hz => ?_)
        have h1 := devSum_nonneg (xmov d p (n + 1)) (xmov d q (n + 1)) (pp z n) (nv (colN z n))
        have h2 := devSum_nonneg (xmov d q (n + 1)) (xmov d p (n + 1)) (pp z n) (nv (colN z n))
        have h3 := err_nonneg p q (pp z n) n
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h60,
          ← ENNReal.ofReal_mul h60, ← ENNReal.ofReal_add (mul_nonneg h60 h1) (mul_nonneg h60 h2),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h60 h1) (mul_nonneg h60 h2)) (by positivity),
          ← ENNReal.ofReal_add (by positivity)
            (add_nonneg (add_nonneg (mul_nonneg h60 h1) (mul_nonneg h60 h2)) (by positivity))]
        exact ENNReal.ofReal_le_ofReal (err_step hd (norm_pp_le z n) (nv_dot hz) hp hq hn)
    _ = ENNReal.ofReal (1 + 6000 / d) * ∫⁻ z, ENNReal.ofReal (err p q (pp z n) n) ∂colLaw d
          + (ENNReal.ofReal (6000 / d) * ∫⁻ z, ENNReal.ofReal (D1 z) ∂colLaw d
            + ENNReal.ofReal (6000 / d) * ∫⁻ z, ENNReal.ofReal (D2 z) ∂colLaw d
            + ENNReal.ofReal (6000 / d * (1 / d))) := by
        rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
        simp
    _ ≤ ENNReal.ofReal (1 + 6000 / d) * ∫⁻ z, ENNReal.ofReal (err p q (pp z n) n) ∂colLaw d
          + (ENNReal.ofReal (6000 / d) * ENNReal.ofReal (14 * Cq / √d)
            + ENNReal.ofReal (6000 / d) * ENNReal.ofReal (14 * Cq / √d)
            + ENNReal.ofReal (6000 / d * (1 / d))) := by gcongr
    _ = _ := by
        congr 1
        rw [← ENNReal.ofReal_mul h60, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma rate_tendsto : Tendsto (fun d : ℕ => Real.exp 6000 * (6000 * (28 * Cq / √d + 1 / d)))
    atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => (1 : ℝ) / d) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun d : ℕ => 28 * Cq / √(d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using ((h2.add h1).const_mul 6000).const_mul (Real.exp 6000)

/-- A bounded function close on average to a constant has average close to it. -/
lemma avg_close {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f g : α → ℝ} {c K ε : ℝ} (hf : Measurable f) (hK : ∀ a, |f a| ≤ K) (h : ∀ a, |f a - c| ≤ g a)
    (hε : 0 ≤ ε) (hg : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ ENNReal.ofReal ε) :
    |∫ a, f a ∂μ - c| ≤ ε := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hK)
  have e : ∫ a, f a ∂μ - c = ∫ a, (f a - c) ∂μ := by
    rw [integral_sub hi (integrable_const _)]; simp
  rw [e]
  have h9 := norm_integral_le_lintegral_norm (μ := μ) (fun a => f a - c)
  rw [Real.norm_eq_abs] at h9
  refine h9.trans ?_
  refine ENNReal.toReal_le_of_le_ofReal hε (le_trans (lintegral_mono fun a => ?_) hg)
  exact ENNReal.ofReal_le_ofReal (h a)

theorem avg_res_tendsto {p : ℝ} (hp : |p| ≤ 1 / 32) :
    Tendsto (fun d : ℕ => ∫ z, ntr (res (xp p) (pp z d)) ∂colLaw d) atTop (𝓝 (1 - p)⁻¹) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ rate_tendsto
  filter_upwards [eventually_ge_atTop 4] with d hd
  have hd1 : 0 < d := by omega
  have hC : 0 ≤ Cq := by have := kap_nonneg; unfold Cq; linarith
  have hx := xmov_le hp le_rfl hd1
  rw [xmov_end hd1] at hx
  refine avg_close (colLaw d) (g := fun z => err p p (pp z d) d) (K := 8 / 7)
    (m_ntr (em_res (em_pp d) _)) (fun z => (abs_ntr_le _).trans (res_facts (norm_pp_le z d) hx).2.2.1)
    (fun z => ?_) (by positivity) (err_avg hd hp hp)
  rw [err, xmov_end hd1, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

theorem avg_res2_tendsto {p q : ℝ} (hp : |p| ≤ 1 / 32) (hq : |q| ≤ 1 / 32) :
    Tendsto (fun d : ℕ => ∫ z, ntr (res (xp p) (pp z d) * res (xp q) (pp z d)ᵀ) ∂colLaw d) atTop
      (𝓝 (limBf p q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ rate_tendsto
  filter_upwards [eventually_ge_atTop 4] with d hd
  have hd1 : 0 < d := by omega
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hC : 0 ≤ Cq := by have := kap_nonneg; unfold Cq; linarith
  have hx := xmov_le hp le_rfl hd1
  have hy := xmov_le hq le_rfl hd1
  rw [xmov_end hd1] at hx hy
  refine avg_close (colLaw d) (g := fun z => err p q (pp z d) d) (K := 8 / 7 * (8 / 7))
    (m_ntr ((em_res (em_pp d) _).mul (em_res (em_pp d).tr _))) (fun z => ?_)
    (fun z => ?_) (by positivity) (err_avg hd hp hq)
  · have hA := norm_pp_le z d
    have hAt : ‖(pp z d)ᵀ‖ ≤ 1 := by rwa [norm_transpose']
    refine (abs_ntr_le _).trans ((norm_mul_le _ _).trans ?_)
    exact mul_le_mul (res_facts hA hx).2.2.1 (res_facts hAt hy).2.2.1 (norm_nonneg _) (by norm_num)
  · rw [err, xmov_end hd1, xmov_end hd1, div_self hd0, bsol_one]
    exact le_add_of_nonneg_left (by positivity)

end B301

#print axioms B301.avg_res_tendsto
#print axioms B301.avg_res2_tendsto
