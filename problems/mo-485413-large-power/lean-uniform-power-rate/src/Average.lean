/-
Rotation invariance turns a truncated Gaussian average of `exp(l F)` into an average over the Haar
matrix `O`, where `F` is replaced by its derivative along the path of `Path.lean`.
-/
import Mathlib
import SkewMoment
import Shift

set_option autoImplicit false

namespace B301

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-! ### Entrywise measurable matrix functions -/

section EM
variable {α : Type*} [MeasurableSpace α] {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

def EM (M : α → Matrix m n ℝ) : Prop := ∀ i j, Measurable fun a => M a i j
def EV (v : α → m → ℝ) : Prop := ∀ i, Measurable fun a => v a i

omit [Fintype m] [Fintype n] in
lemma em_const (M : Matrix m n ℝ) : EM fun _ : α => M := fun _ _ => measurable_const
omit [Fintype m] [Fintype n] in
lemma EM.tr {M : α → Matrix m n ℝ} (h : EM M) : EM fun a => (M a)ᵀ := fun i j => h j i
omit [Fintype l] [Fintype n] in
lemma EM.mul {M : α → Matrix l m ℝ} {N : α → Matrix m n ℝ} (h : EM M) (h' : EM N) :
    EM fun a => M a * N a := fun i j => by
  simp only [mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ => (h i k).mul (h' k j)
omit [Fintype m] [Fintype n] in
lemma EM.add {M N : α → Matrix m n ℝ} (h : EM M) (h' : EM N) : EM fun a => M a + N a :=
  fun i j => (h i j).add (h' i j)
omit [Fintype m] [Fintype n] in
lemma EM.sub {M N : α → Matrix m n ℝ} (h : EM M) (h' : EM N) : EM fun a => M a - N a :=
  fun i j => (h i j).sub (h' i j)
omit [Fintype m] [Fintype n] in
lemma EM.had {M : α → Matrix m n ℝ} (s : Matrix m n ℝ) (h : EM M) : EM fun a => s ⊙ M a :=
  fun i j => (h i j).const_mul (s i j)
omit [Fintype l] in
lemma EM.mv {M : α → Matrix l m ℝ} {v : α → m → ℝ} (h : EM M) (h' : EV v) :
    EV fun a => M a *ᵥ v a := fun i => by
  simp only [mulVec, dotProduct]
  exact Finset.measurable_fun_sum _ fun k _ => (h i k).mul (h' k)
omit [Fintype m] [Fintype n] in
lemma EV.outer {u : α → m → ℝ} {v : α → n → ℝ} (h : EV u) (h' : EV v) :
    EM fun a => vecMulVec (u a) (v a) := fun i j => (h i).mul (h' j)
lemma EV.dot {u v : α → m → ℝ} (h : EV u) (h' : EV v) : Measurable fun a => u a ⬝ᵥ v a := by
  simp only [dotProduct]
  exact Finset.measurable_fun_sum _ fun k _ => (h k).mul (h' k)

lemma em_grad (σ : Mat) {W : α → Mat} {u v : α → Fin d → ℝ} (hW : EM W) (hu : EV u) (hv : EV v) :
    EM fun a => grad σ (W a) (u a) (v a) := by
  unfold grad
  exact (((((hW.had σ).mv hv).outer hu).add (((hW.had σ).tr.mv hu).outer hv)).add
    (((hu.outer hv).had σ).mul hW.tr)).sub (hW.tr.mul ((hu.outer hv).had σ))

lemma m_ip {g M : α → Mat} (h : EM g) (h' : EM M) : Measurable fun a => ip (g a) (M a) := by
  simp only [ip]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (h i j).mul (h' i j)
end EM

lemma em_jmat : EM fun O : Orth (d / 4) => jmat O := by
  have h : ∀ i j, Measurable fun O : Orth (d / 4) => (O : Matrix (Fin (d / 4)) (Fin (d / 4)) ℝ) i j :=
    fun i j => (Continuous.matrix_elem (A := fun O : Orth (d / 4) =>
      (O : Matrix (Fin (d / 4)) (Fin (d / 4)) ℝ)) continuous_subtype_val i j).measurable
  have hk : EM fun O : Orth (d / 4) => kmat O := by
    rintro (i | i) (j | j)
    · exact measurable_const
    · exact (h j i).neg
    · exact h i j
    · exact measurable_const
  exact ((em_const _).mul hk).mul (em_const _)

lemma em_rotP (J Q : Mat) : EM fun θ : ℝ => rotP J Q θ := fun i j => by
  simp only [rotP, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-! ### The action of rotations -/

lemma orth_dot {V : Mat} (hV : V * Vᵀ = 1) (u v : Fin d → ℝ) : (V *ᵥ u) ⬝ᵥ (V *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_mulVec, mul_eq_one_comm.1 hV, vecMul_one]

lemma exists_iso {V : Mat} (hV : V * Vᵀ = 1) :
    ∃ R : Eu d ≃ₗᵢ[ℝ] Eu d, ∀ z : Fin d → ℝ, (R (WithLp.toLp 2 z)).ofLp = V *ᵥ z := by
  let L : Eu d →ₗᵢ[ℝ] Eu d := ⟨Matrix.toEuclideanLin V, fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_dot, inner_dot]
    exact orth_dot hV _ _⟩
  exact ⟨L.toLinearIsometryEquiv rfl, fun z => rfl⟩

/-- `X ↦ X Vᵀ`. -/
def act (V : Mat) (x : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ := fun j => ∑ k, V j k • x k

lemma mat_act (V : Mat) (x : Fin d → Fin d → ℝ) : mat (act V x) = mat x * Vᵀ := by
  ext i j
  simp only [mat, act, of_apply, mul_apply, transpose_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

lemma act_law {V : Mat} (hV : V * Vᵀ = 1) : MeasurePreserving (act V) (colLaw d) (colLaw d) := by
  obtain ⟨R, hR⟩ := exists_iso (V := Vᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hV)
  convert rot_law (d := d) R using 1
  funext x j
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have := congrFun (hR (Pi.single j 1)) k
  simp only [mulVec_single_one, col_apply, transpose_apply] at this
  exact this.symm

lemma mv_law {V : Mat} (hV : V * Vᵀ = 1) : MeasurePreserving (fun z => V *ᵥ z) (gv d) (gv d) := by
  obtain ⟨R, hR⟩ := exists_iso hV
  convert gv_isometry R using 1
  funext z
  exact (hR z).symm

/-- `W = XᵀX/d`. -/
noncomputable def wmat (x : Fin d → Fin d → ℝ) : Mat := gram ((1 / √d : ℝ) • mat x)

lemma wmat_act (V : Mat) (x : Fin d → Fin d → ℝ) : wmat (act V x) = V * wmat x * Vᵀ := by
  rw [wmat, wmat, mat_act, gram, gram, ← Matrix.smul_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

lemma em_wmat : EM (wmat : (Fin d → Fin d → ℝ) → Mat) := fun i j => by
  simp only [wmat, gram_scaled, dotProduct]
  fun_prop

lemma goodX_act {V : Mat} (hV : V * Vᵀ = 1) {x : Fin d → Fin d → ℝ} (hx : x ∈ goodX d) :
    act V x ∈ goodX d := by
  have h1 : ‖Vᵀ‖ ≤ 1 := norm_le_one_of_dot fun z => le_of_eq
    (orth_dot (V := Vᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hV) z z)
  change ‖mat (act V x)‖ ^ 2 ≤ 5 * d
  refine le_trans ?_ hx
  rw [mat_act]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans ?_) 2
  exact mul_le_of_le_one_right (norm_nonneg _) h1

abbrev Trip (d : ℕ) := (Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)

noncomputable abbrev tLaw (d : ℕ) : Measure (Trip d) := (colLaw d).prod ((gv d).prod (gv d))

def actT (V : Mat) (p : Trip d) : Trip d := (act V p.1, V *ᵥ p.2.1, V *ᵥ p.2.2)

lemma actT_law {V : Mat} (hV : V * Vᵀ = 1) : MeasurePreserving (actT V) (tLaw d) (tLaw d) :=
  (act_law hV).prod ((mv_law hV).prod (mv_law hV))

section main
variable {Q : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {R : ℝ}

/-- The truncated domain. -/
def tDom (Q : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (R : ℝ) : Set (Trip d) :=
  {p | p.1 ∈ goodX d ∧ p.2.1 ∈ qball (Q p.1) R ∧ p.2.2 ∈ qball (Q p.1) R}


lemma ev1 (hQ : EM Q) : EV fun p : Trip d => Q p.1 *ᵥ p.2.1 :=
  EM.mv (fun i j => (hQ i j).comp measurable_fst) fun i => by fun_prop
lemma ev2 (hQ : EM Q) : EV fun p : Trip d => Q p.1 *ᵥ p.2.2 :=
  EM.mv (fun i j => (hQ i j).comp measurable_fst) fun i => by fun_prop
lemma emW : EM fun p : Trip d => wmat p.1 := fun i j => (em_wmat i j).comp measurable_fst

lemma measurableSet_dom (hQ : EM Q) : MeasurableSet (tDom Q R) :=
  (measurable_fst measurableSet_goodX).inter
    ((measurableSet_le ((ev1 hQ).dot (ev1 hQ)) measurable_const).inter
      (measurableSet_le ((ev2 hQ).dot (ev2 hQ)) measurable_const))

/-- `F(W,Qz,Qz')`. -/
noncomputable def bigF (Q : (Fin d → Fin d → ℝ) → Mat) (p : Trip d) : ℝ :=
  sForm (sig d) (wmat p.1) (Q p.1 *ᵥ p.2.1) (Q p.1 *ᵥ p.2.2)

noncomputable def bigG (Q : (Fin d → Fin d → ℝ) → Mat) (p : Trip d) : Mat :=
  grad (sig d) (wmat p.1) (Q p.1 *ᵥ p.2.1) (Q p.1 *ᵥ p.2.2)

lemma m_bigF (hQ : EM Q) : Measurable (bigF Q) := (ev1 hQ).dot ((emW.had _).mv (ev2 hQ))
lemma em_bigG (hQ : EM Q) : EM (bigG Q) := em_grad _ emW (ev1 hQ) (ev2 hQ)

lemma q_act (hQe : ∀ V : Mat, V * Vᵀ = 1 → ∀ x, Q (act V x) = V * Q x * Vᵀ) {V : Mat}
    (hV : V * Vᵀ = 1) (x : Fin d → Fin d → ℝ) (z : Fin d → ℝ) :
    Q (act V x) *ᵥ (V *ᵥ z) = V *ᵥ (Q x *ᵥ z) := by
  rw [hQe V hV, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, mul_eq_one_comm.1 hV,
    Matrix.mul_one]

lemma dom_act (hQe : ∀ V : Mat, V * Vᵀ = 1 → ∀ x, Q (act V x) = V * Q x * Vᵀ) {V : Mat}
    (hV : V * Vᵀ = 1) {p : Trip d} (hp : p ∈ tDom Q R) : actT V p ∈ tDom Q R := by
  refine ⟨goodX_act hV hp.1, ?_, ?_⟩
  · change (Q (act V p.1) *ᵥ (V *ᵥ p.2.1)) ⬝ᵥ (Q (act V p.1) *ᵥ (V *ᵥ p.2.1)) ≤ R
    rw [q_act hQe hV, orth_dot hV]; exact hp.2.1
  · change (Q (act V p.1) *ᵥ (V *ᵥ p.2.2)) ⬝ᵥ (Q (act V p.1) *ᵥ (V *ᵥ p.2.2)) ≤ R
    rw [q_act hQe hV, orth_dot hV]; exact hp.2.2

/-- For one `O`. -/
lemma avg_fixed (hQ : EM Q) (hQe : ∀ V : Mat, V * Vᵀ = 1 → ∀ x, Q (act V x) = V * Q x * Vᵀ)
    (l : ℝ) (O : Orth (d / 4)) :
    ∫⁻ p in tDom Q R, ex (l * bigF Q p) ∂tLaw d
      ≤ ∫⁻ p in tDom Q R, ex (-(l * Real.pi / 2) * ip (bigG Q p) (jmat O)) ∂tLaw d := by
  set c := -(l * Real.pi / 2) with hc
  set V : ℝ → Mat := rotP (jmat O) (qmat d) with hVdef
  have hV : ∀ θ, V θ * (V θ)ᵀ = 1 := rotP_orth (cstr O)
  set P : Trip d → ℝ → ℝ := fun p θ => pathG (sig d) (wmat p.1) (Q p.1 *ᵥ p.2.1)
    (Q p.1 *ᵥ p.2.2) (jmat O) (qmat d) θ with hP
  have hPG : ∀ p θ, P p θ = ip (bigG Q (actT (V θ) p)) (jmat O) := by
    intro p θ
    simp only [hP, pathG, bigG, actT, wmat_act, q_act hQe (hV θ)]
    rfl
  have hF : ∀ p, pathF (sig d) (wmat p.1) (Q p.1 *ᵥ p.2.1) (Q p.1 *ᵥ p.2.2) (jmat O) (qmat d) 0
      - pathF (sig d) (wmat p.1) (Q p.1 *ᵥ p.2.1) (Q p.1 *ᵥ p.2.2) (jmat O) (qmat d) Real.pi
        = 2 * bigF Q p := by
    intro p
    have h1 := sForm_odd (sig d) (wmat p.1) (Q p.1 *ᵥ p.2.1) (Q p.1 *ᵥ p.2.2) (rho d) sig_odd
      (1 - (2 : ℝ) • qmat d) cmat_mul_transpose
    simp only [pathF, rotP_zero, rotP_pi, h1, Matrix.one_mul, transpose_one, Matrix.mul_one,
      one_mulVec, bigF]
    ring
  have hPm : Measurable fun q : Trip d × ℝ => P q.1 q.2 := by
    have r : EM fun q : Trip d × ℝ => V q.2 := fun i j => (em_rotP _ _ i j).comp measurable_snd
    have w : EM fun q : Trip d × ℝ => wmat q.1.1 := fun i j => (emW i j).comp measurable_fst
    have a : EV fun q : Trip d × ℝ => Q q.1.1 *ᵥ q.1.2.1 := fun i => (ev1 hQ i).comp measurable_fst
    have b : EV fun q : Trip d × ℝ => Q q.1.1 *ᵥ q.1.2.2 := fun i => (ev2 hQ i).comp measurable_fst
    exact m_ip (em_grad _ ((r.mul w).mul r.tr) (r.mv a) (r.mv b)) (em_const _)
  have hPc : ∀ p, Continuous (P p) := by
    intro p
    have e : ∀ i j, Continuous fun θ => V θ i j := fun i j =>
      continuous_iff_continuousAt.2 fun θ => (hasDerivAt_rotP (cstr O) θ i j).continuousAt
    have eV : Continuous V := continuous_matrix e
    have hh : ∀ f : ℝ → Matrix (Fin d) (Fin d) ℝ, Continuous f →
        Continuous fun θ => sig d ⊙ f θ := fun f hf =>
      continuous_matrix fun i j => continuous_const.mul (hf.matrix_elem i j)
    have eW : Continuous fun θ => V θ * wmat p.1 * (V θ)ᵀ :=
      (eV.matrix_mul continuous_const).matrix_mul eV.matrix_transpose
    have ea : Continuous fun θ => V θ *ᵥ (Q p.1 *ᵥ p.2.1) := eV.matrix_mulVec continuous_const
    have eb : Continuous fun θ => V θ *ᵥ (Q p.1 *ᵥ p.2.2) := eV.matrix_mulVec continuous_const
    have eG : Continuous fun θ => grad (sig d) (V θ * wmat p.1 * (V θ)ᵀ)
        (V θ *ᵥ (Q p.1 *ᵥ p.2.1)) (V θ *ᵥ (Q p.1 *ᵥ p.2.2)) := by
      unfold grad
      exact (((((hh _ eW).matrix_mulVec eb).matrix_vecMulVec ea).add
        (((hh _ eW).matrix_transpose.matrix_mulVec ea).matrix_vecMulVec eb)).add
        ((hh _ (ea.matrix_vecMulVec eb)).matrix_mul eW.matrix_transpose)).sub
        (eW.matrix_transpose.matrix_mul (hh _ (ea.matrix_vecMulVec eb)))
    simp only [hP, pathG, ip]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (eG.matrix_elem i j).mul continuous_const
  have hpi : ENNReal.ofReal Real.pi ≠ 0 := by simpa using Real.pi_pos
  have key : (∫⁻ p in tDom Q R, ex (l * bigF Q p) ∂tLaw d) * ENNReal.ofReal Real.pi
      ≤ (∫⁻ p in tDom Q R, ex (c * ip (bigG Q p) (jmat O)) ∂tLaw d) * ENNReal.ofReal Real.pi := by
    calc _ = ∫⁻ p in tDom Q R, ex (l * bigF Q p) * ENNReal.ofReal Real.pi ∂tLaw d :=
          (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ p in tDom Q R, (∫⁻ θ in Set.Icc 0 Real.pi, ex (c * P p θ)) ∂tLaw d := by
          refine lintegral_mono fun p => ?_
          have := path_jensen (hasDerivAt_pathF (sig d) (wmat p.1) (Q p.1 *ᵥ p.2.1)
            (Q p.1 *ᵥ p.2.2) (cstr O)) (hPc p) l
          rw [hF, show l * (2 * bigF Q p) / 2 = l * bigF Q p by ring] at this
          exact this
      _ = ∫⁻ θ in Set.Icc 0 Real.pi, (∫⁻ p in tDom Q R, ex (c * P p θ) ∂tLaw d) :=
          lintegral_lintegral_swap (measurable_ex.comp (hPm.const_mul c)).aemeasurable
      _ ≤ ∫⁻ _ in Set.Icc 0 Real.pi, (∫⁻ p in tDom Q R, ex (c * ip (bigG Q p) (jmat O)) ∂tLaw d) := by
          refine lintegral_mono fun θ => ?_
          have hm : Measurable fun p => ex (c * ip (bigG Q p) (jmat O)) :=
            measurable_ex.comp ((m_ip (em_bigG hQ) (em_const _)).const_mul c)
          rw [← lintegral_indicator (measurableSet_dom hQ), ← lintegral_indicator
            (measurableSet_dom hQ), ← (actT_law (hV θ)).lintegral_comp
              (hm.indicator (measurableSet_dom hQ))]
          refine lintegral_mono fun p => ?_
          by_cases hp : p ∈ tDom Q R
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (dom_act hQe (hV θ) hp), hPG]
          · rw [Set.indicator_of_notMem hp]; exact zero_le
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  exact (ENNReal.mul_le_mul_iff_left hpi ENNReal.ofReal_ne_top).1 key

/-- **The averaged exponential.** -/
theorem avg_upper (hd : 88000 ≤ d) (hQ : EM Q)
    (hQe : ∀ V : Mat, V * Vᵀ = 1 → ∀ x, Q (act V x) = V * Q x * Vᵀ) (hR : 0 ≤ R) (l : ℝ) :
    ∫⁻ p in tDom Q R, ex (l * bigF Q p) ∂tLaw d
      ≤ ∫⁻ x in goodX d, 2 * ex (2600 * l ^ 2 * R ^ 2 / d * (‖sig d ⊙ wmat x‖ ^ 2 + 25))
          ∂colLaw d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c := -(l * Real.pi / 2) with hc
  have hm : Measurable fun q : Orth (d / 4) × Trip d => ex (c * ip (bigG Q q.2) (jmat q.1)) :=
    measurable_ex.comp ((m_ip (fun i j => (em_bigG hQ i j).comp measurable_snd)
      fun i j => (em_jmat i j).comp measurable_fst).const_mul c)
  have hmS : Measurable fun x : Fin d → Fin d → ℝ => ‖sig d ⊙ wmat x‖ := by
    refine (continuous_norm.comp (continuous_matrix fun i j => ?_)).measurable
    simp only [hadamard_apply, wmat, gram_scaled, dotProduct]
    fun_prop
  have hmf : Measurable fun x : Fin d → Fin d → ℝ =>
      2 * ex (2600 * l ^ 2 * R ^ 2 / d * (‖sig d ⊙ wmat x‖ ^ 2 + 25)) :=
    (measurable_ex.comp (((hmS.pow_const 2).add_const _).const_mul _)).const_mul _
  calc _ = ∫⁻ _ : Orth (d / 4), (∫⁻ p in tDom Q R, ex (l * bigF Q p) ∂tLaw d) ∂haarO (d / 4) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ O : Orth (d / 4), (∫⁻ p in tDom Q R, ex (c * ip (bigG Q p) (jmat O)) ∂tLaw d)
          ∂haarO (d / 4) := lintegral_mono fun O => avg_fixed hQ hQe l O
    _ = ∫⁻ p in tDom Q R, (∫⁻ O : Orth (d / 4), ex (c * ip (bigG Q p) (jmat O)) ∂haarO (d / 4))
          ∂tLaw d := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ p in tDom Q R, 2 * ex (2600 * l ^ 2 * R ^ 2 / d * (‖sig d ⊙ wmat p.1‖ ^ 2 + 25))
          ∂tLaw d := by
        refine setLIntegral_mono_ae' (measurableSet_dom hQ) (ae_of_all _ fun p hp => ?_)
        refine (lint_jmat hd _ c).trans (mul_le_mul_right (ex_mono ?_) _)
        have h1 := frobSq_grad_le (sig d) (wmat p.1) abs_sig_le (Q p.1 *ᵥ p.2.1) (Q p.1 *ᵥ p.2.2)
        have h2 : ‖wmat p.1‖ ^ 2 ≤ 25 := by
          have := gram_norm_le (by omega) hp.1
          calc _ ≤ (5 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
            _ = _ := by norm_num
        have h3 : (Q p.1 *ᵥ p.2.1) ⬝ᵥ (Q p.1 *ᵥ p.2.1) * ((Q p.1 *ᵥ p.2.2) ⬝ᵥ (Q p.1 *ᵥ p.2.2))
            ≤ R * R := mul_le_mul hp.2.1 hp.2.2 (dot_self_nonneg _) hR
        have h4 : frobSq (bigG Q p) ≤ 8 * (‖sig d ⊙ wmat p.1‖ ^ 2 + 25) * (R * R) := by
          refine h1.trans ?_
          have := mul_nonneg (dot_self_nonneg (Q p.1 *ᵥ p.2.1)) (dot_self_nonneg (Q p.1 *ᵥ p.2.2))
          gcongr
        have h5 : c ^ 2 ≤ 5 / 2 * l ^ 2 := by
          have h6 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
          rw [hc]; nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg l)]
        have h7 := frobSq_nonneg (bigG Q p)
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hd0.le
        calc 130 * c ^ 2 * frobSq (bigG Q p)
            ≤ 130 * (5 / 2 * l ^ 2) * (8 * (‖sig d ⊙ wmat p.1‖ ^ 2 + 25) * (R * R)) := by
              gcongr
          _ = _ := by ring
    _ ≤ ∫⁻ p in Prod.fst ⁻¹' goodX d,
          2 * ex (2600 * l ^ 2 * R ^ 2 / d * (‖sig d ⊙ wmat p.1‖ ^ 2 + 25)) ∂tLaw d :=
        lintegral_mono_set fun p hp => hp.1
    _ = _ := measurePreserving_fst.setLIntegral_comp_preimage measurableSet_goodX hmf

/-- The averaged exponential as a function of `X` alone. -/
theorem avg_fun (hd : 88000 ≤ d) (hQ : EM Q)
    (hQe : ∀ V : Mat, V * Vᵀ = 1 → ∀ x, Q (act V x) = V * Q x * Vᵀ) (hR : 0 ≤ R) (l : ℝ) :
    ∃ I : (Fin d → Fin d → ℝ) → ℝ≥0∞, Measurable I ∧
      (∀ x ∈ goodX d, I x = ∫⁻ z in qball (Q x) R, ∫⁻ z' in qball (Q x) R,
        ex (l * ((Q x *ᵥ z) ⬝ᵥ (sig d ⊙ wmat x) *ᵥ (Q x *ᵥ z'))) ∂gv d ∂gv d) ∧
      ∫⁻ x, I x ∂colLaw d ≤ ∫⁻ x in goodX d,
        2 * ex (2600 * l ^ 2 * R ^ 2 / d * (‖sig d ⊙ wmat x‖ ^ 2 + 25)) ∂colLaw d := by
  have hm : Measurable ((tDom Q R).indicator fun p => ex (l * bigF Q p)) :=
    (measurable_ex.comp ((m_bigF hQ).const_mul l)).indicator (measurableSet_dom hQ)
  refine ⟨fun x => ∫⁻ q, (tDom Q R).indicator (fun p => ex (l * bigF Q p)) (x, q)
    ∂((gv d).prod (gv d)), hm.lintegral_prod_right', fun x hx => ?_, ?_⟩
  · have hmx : Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
        (tDom Q R).indicator (fun p => ex (l * bigF Q p)) (x, q) := hm.comp measurable_prodMk_left
    change ∫⁻ q, (tDom Q R).indicator (fun p => ex (l * bigF Q p)) (x, q) ∂((gv d).prod (gv d)) = _
    rw [lintegral_prod _ hmx.aemeasurable,
      ← lintegral_indicator (measurableSet_qball _ _)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ qball (Q x) R
    · rw [Set.indicator_of_mem hz, ← lintegral_indicator (measurableSet_qball _ _)]
      refine lintegral_congr fun z' => ?_
      by_cases hz' : z' ∈ qball (Q x) R
      · rw [Set.indicator_of_mem hz', Set.indicator_of_mem (show (x, z, z') ∈ tDom Q R from
          ⟨hx, hz, hz'⟩)]
        rfl
      · rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem
          (show (x, z, z') ∉ tDom Q R from fun h => hz' h.2.2)]
    · rw [Set.indicator_of_notMem hz]
      refine (lintegral_congr fun z' => ?_).trans lintegral_zero
      exact Set.indicator_of_notMem (show (x, z, z') ∉ tDom Q R from fun h => hz h.2.1) _
  · refine le_trans (le_of_eq (lintegral_prod _ hm.aemeasurable).symm) ?_
    rw [lintegral_indicator (measurableSet_dom hQ)]
    exact avg_upper hd hQ hQe hR l

end main

end B301

#print axioms B301.avg_fun
