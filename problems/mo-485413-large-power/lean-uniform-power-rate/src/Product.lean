/-
M4, step 4: the partial products of the random projections, their measurability, and the average
of one more step.
-/
import Mathlib
import QForm
import OneStep
import Average

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- Column `n` (zero for `n ≥ d`). -/
def colN (x : Fin d → Fin d → ℝ) (n : ℕ) : Fin d → ℝ := if h : n < d then x ⟨n, h⟩ else 0

/-- The product of the first `n` projections. -/
noncomputable def pp (x : Fin d → Fin d → ℝ) : ℕ → Mat
  | 0 => 1
  | n + 1 => (1 - vecMulVec (nv (colN x n)) (nv (colN x n))) * pp x n

lemma prod_rec (f : ℕ → Mat) (g : ℕ → Mat) (h0 : g 0 = 1) (h : ∀ n, g (n + 1) = f n * g n)
    (n : ℕ) : ((List.ofFn fun i : Fin n => f i).reverse).prod = g n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, h, ← ih]
    simp

lemma pp_eq (x : Fin d → Fin d → ℝ) : pp x d = projProduct (mat x) := by
  rw [← prod_rec (fun n => 1 - vecMulVec (nv (colN x n)) (nv (colN x n))) (pp x) rfl
    (fun n => rfl) d, projProduct]
  congr 3
  funext i
  have : colN x i = x i := by simp [colN]
  rw [this, nv_outer]
  congr 3
  simp [dotProduct, mat, sq]

lemma nv_zero : nv (0 : Fin d → ℝ) = 0 := by simp [nv]

lemma norm_proj_le (y : Fin d → ℝ) : ‖(1 : Mat) - vecMulVec (nv y) (nv y)‖ ≤ 1 := by
  refine norm_le_one_of_dot fun x => ?_
  have h1 : nv y ⬝ᵥ nv y ≤ 1 := by
    by_cases h : y = 0
    · subst h; simp [nv_zero]
    · exact (nv_dot h).le
  set v := nv y
  have e : ((1 : Mat) - vecMulVec v v) *ᵥ x = x - (v ⬝ᵥ x) • v := by
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec]
    ext i; simp [mul_comm]
  rw [e, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_comm x v]
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg (v ⬝ᵥ x), mul_nonneg (sq_nonneg (v ⬝ᵥ x)) (sub_nonneg.2 h1)]

lemma norm_pp_le (x : Fin d → Fin d → ℝ) (n : ℕ) : ‖pp x n‖ ≤ 1 := by
  induction n with
  | zero => exact norm_one_mat_le
  | succ n ih =>
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (norm_proj_le _) ih (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma colN_update (x : Fin d → Fin d → ℝ) (j : Fin d) (y : Fin d → ℝ) {n : ℕ} (h : n ≠ j) :
    colN (Function.update x j y) n = colN x n := by
  unfold colN
  split_ifs with h1
  · rw [Function.update_of_ne]
    intro h2; exact h (by rw [← h2])
  · rfl

lemma pp_update (x : Fin d → Fin d → ℝ) (j : Fin d) (y : Fin d → ℝ) {n : ℕ} (h : n ≤ j) :
    pp (Function.update x j y) n = pp x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pp, pp, ih (by omega), colN_update x j y (by omega)]

/-! ### Measurability -/

section Meas
variable {α : Type*} [MeasurableSpace α]

lemma ev_nv {v : α → Fin d → ℝ} (h : EV v) : EV fun a => nv (v a) := fun i =>
  (measurable_pi_apply i).comp (measurable_nv.comp (measurable_pi_iff.2 h))

lemma ev_col (n : ℕ) : EV fun x : Fin d → Fin d → ℝ => colN x n := fun i => by
  unfold colN
  split_ifs with h
  · fun_prop
  · exact measurable_const

lemma em_pp (n : ℕ) : EM fun x : Fin d → Fin d → ℝ => pp x n := by
  induction n with
  | zero => exact em_const _
  | succ n ih => exact ((em_const 1).sub ((ev_nv (ev_col n)).outer (ev_nv (ev_col n)))).mul ih

lemma em_res {A : α → Mat} (h : EM A) (t : ℝ) : EM fun a => res t (A a) := by
  have hc : Continuous fun B : Fin d → Fin d → ℝ => (1 : Mat) - t • (of B : Mat) :=
    continuous_matrix fun i j => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, of_apply, smul_eq_mul]; fun_prop
  intro i j
  have h1 : Measurable fun B : Fin d → Fin d → ℝ => ((1 : Mat) - t • (of B : Mat))⁻¹ i j := by
    simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem i j).measurable
  exact h1.comp (g := fun B : Fin d → Fin d → ℝ => ((1 : Mat) - t • (of B : Mat))⁻¹ i j)
    (f := fun a i j => A a i j) (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h i j)

lemma m_ntr {A : α → Mat} (h : EM A) : Measurable fun a => ntr (A a) := by
  simp only [ntr, trace, diag_apply]
  exact (Finset.measurable_fun_sum _ fun i _ => h i i).div_const _

lemma m_qf {A : α → Mat} {v : α → Fin d → ℝ} (h : EM A) (h' : EV v) :
    Measurable fun a => qf (A a) (v a) := h'.dot (h.mv h')

lemma m_dev {A : α → Mat} {v : α → Fin d → ℝ} (h : EM A) (h' : EV v) :
    Measurable fun a => |qf (A a) (v a) - ntr (A a)| := ((m_qf h h').sub (m_ntr h)).abs

lemma em_pow {A : α → Mat} (h : EM A) (n : ℕ) : EM fun a => A a ^ n := by
  induction n with
  | zero => simpa using em_const (1 : Mat)
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma m_devSum {A : α → Mat} {v : α → Fin d → ℝ} (h : EM A) (h' : EV v) (x y : ℝ) :
    Measurable fun a => devSum x y (A a) (v a) := by
  have hR := em_res h x
  have hS := em_res h.tr y
  have hR1 := hR.sub (em_const 1)
  have hS1 := hS.sub (em_const 1)
  exact (((((((m_dev hR h').add (m_dev hS h')).add (m_dev (hR1.mul hR) h')).add
    (m_dev ((hR1.mul hS).mul hR) h')).add (m_dev ((hS.mul hR).mul hS1) h')).add
    (m_dev (hR1.mul hS1) h')).add (m_dev (hS.mul hR) h'))

end Meas

lemma devSum_nonneg (x y : ℝ) (A : Mat) (v : Fin d → ℝ) : 0 ≤ devSum x y A v := by
  unfold devSum; positivity

/-- Average of the sum of the seven deviations for a fixed matrix. -/
lemma devSum_avg (hd : 0 < d) {A : Mat} (hA : ‖A‖ ≤ 1) {x y : ℝ} (hx : |x| ≤ 1 / 8)
    (hy : |y| ≤ 1 / 8) :
    ∫⁻ v, ENNReal.ofReal (devSum x y A (nv v)) ∂gv d ≤ ENNReal.ofReal (14 * Cq / √d) := by
  have hAt : ‖Aᵀ‖ ≤ 1 := by rwa [norm_transpose']
  obtain ⟨-, -, r1, r2⟩ := res_facts hA hx
  obtain ⟨-, -, s1, s2⟩ := res_facts hAt hy
  have hC : 0 ≤ Cq := by have := kap_nonneg; unfold Cq; linarith
  have q : ∀ M : Mat, ‖M‖ ≤ 2 → ∫⁻ v, ENNReal.ofReal |qf M (nv v) - ntr M| ∂gv d
      ≤ ENNReal.ofReal (Cq * 2 / √d) := fun M hM => quad_dev hd M hM
  have hid : EV fun v : Fin d → ℝ => nv v := ev_nv fun i => measurable_pi_apply i
  have m : ∀ M : Mat, Measurable fun v : Fin d → ℝ => ENNReal.ofReal |qf M (nv v) - ntr M| :=
    fun M => ENNReal.measurable_ofReal.comp (m_dev (em_const M) hid)
  have b2 : ∀ {M N : Mat} {a b : ℝ}, ‖M‖ ≤ a → ‖N‖ ≤ b → ‖M * N‖ ≤ a * b := fun h h' =>
    (norm_mul_le _ _).trans (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))
  set R := res x A
  set S := res y Aᵀ
  have k1 := q R (r1.trans (by norm_num))
  have k2 := q S (s1.trans (by norm_num))
  have k3 := q ((R - 1) * R) ((b2 r2 r1).trans (by norm_num))
  have k4 := q ((R - 1) * S * R) ((b2 (b2 r2 s1) r1).trans (by norm_num))
  have k5 := q (S * R * (S - 1)) ((b2 (b2 s1 r1) s2).trans (by norm_num))
  have k6 := q ((R - 1) * (S - 1)) ((b2 r2 s2).trans (by norm_num))
  have k7 := q (S * R) ((b2 s1 r1).trans (by norm_num))
  have e : ∀ v : Fin d → ℝ, ENNReal.ofReal (devSum x y A (nv v))
      = ENNReal.ofReal |qf R (nv v) - ntr R| + ENNReal.ofReal |qf S (nv v) - ntr S|
        + ENNReal.ofReal |qf ((R - 1) * R) (nv v) - ntr ((R - 1) * R)|
        + ENNReal.ofReal |qf ((R - 1) * S * R) (nv v) - ntr ((R - 1) * S * R)|
        + ENNReal.ofReal |qf (S * R * (S - 1)) (nv v) - ntr (S * R * (S - 1))|
        + ENNReal.ofReal |qf ((R - 1) * (S - 1)) (nv v) - ntr ((R - 1) * (S - 1))|
        + ENNReal.ofReal |qf (S * R) (nv v) - ntr (S * R)| := by
    intro v
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rfl
  simp only [e]
  rw [lintegral_add_right _ (m _), lintegral_add_right _ (m _), lintegral_add_right _ (m _),
    lintegral_add_right _ (m _), lintegral_add_right _ (m _), lintegral_add_right _ (m _)]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add k1 k2) k3) k4) k5)
    k6) k7).trans (le_of_eq ?_)
  have hp : 0 ≤ Cq * 2 / √d := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- The same, averaged over all columns: the next column is independent of the partial product. -/
lemma devSum_step {n : ℕ} (hn : n < d) {x y : ℝ} (hx : |x| ≤ 1 / 8) (hy : |y| ≤ 1 / 8) :
    ∫⁻ z, ENNReal.ofReal (devSum x y (pp z n) (nv (colN z n))) ∂colLaw d
      ≤ ENNReal.ofReal (14 * Cq / √d) := by
  have hm : Measurable fun z : Fin d → Fin d → ℝ =>
      ENNReal.ofReal (devSum x y (pp z n) (nv (colN z n))) :=
    ENNReal.measurable_ofReal.comp (m_devSum (em_pp n) (ev_nv (ev_col n)) x y)
  rw [lint_update (gv d) hm ⟨n, hn⟩]
  calc _ ≤ ∫⁻ _z : Fin d → Fin d → ℝ, ENNReal.ofReal (14 * Cq / √d) ∂colLaw d := by
        refine lintegral_mono fun z => ?_
        refine le_trans (le_of_eq ?_) (devSum_avg (by omega) (norm_pp_le z n) hx hy)
        refine lintegral_congr fun v => ?_
        rw [pp_update z ⟨n, hn⟩ v le_rfl]
        simp [colN, hn]
    _ = _ := by simp

/-- Almost surely no column vanishes. -/
lemma col_ne_zero {n : ℕ} (hn : n < d) : ∀ᵐ z ∂colLaw d, colN z n ≠ 0 := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  haveI : NullSingletonClass (gv d) :=
    Measure.pi_nullSingletonClass (⟨0, by omega⟩ : Fin d)
  have h := Measure.ae_eval_ne (μ := fun _ : Fin d => gv d) ⟨n, hn⟩ (0 : Fin d → ℝ)
  refine h.mono fun z hz => ?_
  simpa [colN, hn] using hz

end B301

#print axioms B301.devSum_step
#print axioms B301.pp_eq
