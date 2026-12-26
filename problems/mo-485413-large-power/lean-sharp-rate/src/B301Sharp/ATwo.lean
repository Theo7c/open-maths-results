/- Bridge C5 (replaces paper Lemma 5 (d)): for `i ≠ j` with `ℓ_i = ℓ_j`,
`|d E A'_ij² - v/3| ≤ 3000 (η + 1/(η d)) w²` for every `0 < η ≤ 1`, with
`v = tr Λ² / d - (tr Λ / d)²` (section 3 of C4-C5-PAPER-20261226.md). -/
import B301Sharp.AMoments

open MeasureTheory ProbabilityTheory Finset Matrix B301
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d : ℕ}

/-! ### The matrix `Φ_ab = s_ab (p_a q_b - p_b q_a) / 2` -/

noncomputable def phiA (p q : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => sg a b * (p a * q b - p b * q a) / 2

lemma phiA_apply (p q : Fin d → ℝ) (a b : Fin d) :
    phiA p q a b = sg a b * (p a * q b - p b * q a) / 2 := rfl

lemma phiA_comm (p q : Fin d → ℝ) (a b : Fin d) : phiA p q a b = phiA p q b a := by
  rw [phiA_apply, phiA_apply, sg_anti a b]
  ring

lemma phiA_swap (p q : Fin d → ℝ) (a b : Fin d) : phiA q p a b = -phiA p q a b := by
  rw [phiA_apply, phiA_apply]
  ring

lemma phiA_trace (p q : Fin d → ℝ) : (phiA p q).trace = 0 := by
  unfold Matrix.trace
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, phiA_apply]
  ring

lemma phiA_norm {p q : Fin d → ℝ} (hp : ∑ a, p a ^ 2 = 1) (hq : ∑ a, q a ^ 2 = 1)
    (h0 : ∑ a, p a * q a = 0) : ∑ a, ∑ b, phiA p q a b ^ 2 = 1 / 2 := by
  have h1 : ∀ a b, phiA p q a b ^ 2 = 1 / 4 * (p a ^ 2 * q b ^ 2) + 1 / 4 * (q a ^ 2 * p b ^ 2) -
      1 / 2 * (p a * q a * (p b * q b)) := by
    intro a b
    rw [phiA_apply, div_pow, mul_pow, sg_sq]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl]
      ring
    · rw [if_neg h]
      ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq, h0,
    mul_one, mul_zero, Finset.sum_const_zero]
  norm_num

lemma phiA_mul (p q : Fin d → ℝ) (a : Fin d) :
    ∑ b, phiA p q a b * p b = (p a * gr p q a - q a * ff p a) / 2 := by
  unfold gr ff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [phiA_apply]
  ring

lemma gr_sum_sq (p q : Fin d → ℝ) : ∑ a, p a ^ 2 * gr p q a = -∑ a, p a * ff p a * q a := by
  have h1 : ∑ a, p a ^ 2 * gr p q a = ∑ a, ∑ b, p a ^ 2 * (sg a b * (p b * q b)) :=
    Finset.sum_congr rfl fun a _ => by
      unfold gr
      rw [Finset.mul_sum]
  rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold ff
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sg_anti b a]
  ring

lemma gr_sum_mul (p q : Fin d → ℝ) : ∑ a, p a * q a * gr p q a = 0 := by
  have h1 : ∑ a, p a * q a * gr p q a = ∑ a, ∑ b, p a * q a * (sg a b * (p b * q b)) :=
    Finset.sum_congr rfl fun a _ => by
      unfold gr
      rw [Finset.mul_sum]
  rw [h1]
  refine anti_sum fun a b => ?_
  rw [sg_anti a b]
  ring

noncomputable def PA (i j : Fin d) (O : OGrp d) : Matrix (Fin d) (Fin d) ℝ :=
  phiA (rr O i) (rr O j)

lemma cont_PA (i j a b : Fin d) : Continuous fun O => PA i j O a b := by
  unfold PA
  simp only [phiA_apply]
  exact (continuous_const.mul (((cont_rr i a).mul (cont_rr j b)).sub
    ((cont_rr i b).mul (cont_rr j a)))).div_const 2

lemma PA_symm (i j : Fin d) (O : OGrp d) : (PA i j O)ᵀ = PA i j O := by
  ext a b
  rw [Matrix.transpose_apply]
  exact phiA_comm _ _ b a

lemma PA_dep (i j : Fin d) : DepOn ({i, j} : Finset (Fin d)) (PA i j) := by
  intro O O' h
  unfold PA
  rw [rr_dep h (by simp : i ∈ ({i, j} : Finset (Fin d))),
    rr_dep h (by simp : j ∈ ({i, j} : Finset (Fin d)))]

lemma cj_PA_comm (i j : Fin d) (O : OGrp d) (k m : Fin d) :
    cj (PA i j) O k m = cj (PA i j) O m k := by
  rw [cj_rr, cj_rr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : PA i j O b a = PA i j O a b := phiA_comm _ _ b a
  rw [h]
  ring

lemma cj_PA_swap (i j : Fin d) (O : OGrp d) (k m : Fin d) :
    cj (PA j i) O k m = -cj (PA i j) O k m := by
  rw [cj_rr, cj_rr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : PA j i O a b = -PA i j O a b := phiA_swap _ _ a b
  rw [h]
  ring

/-- A row against the row `i`. -/
lemma cj_PA_row (i j : Fin d) (O : OGrp d) (m : Fin d) : cj (PA i j) O m i =
    ∑ a, rr O m a * ((rr O i a * gr (rr O i) (rr O j) a - rr O j a * ff (rr O i) a) / 2) := by
  rw [cj_rr]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← phiA_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _

lemma cj_PA_ii (i j : Fin d) (O : OGrp d) :
    cj (PA i j) O i i = -∑ a, rr O i a * ff (rr O i) a * rr O j a := by
  rw [cj_PA_row]
  have h1 : ∀ a, rr O i a * ((rr O i a * gr (rr O i) (rr O j) a - rr O j a * ff (rr O i) a) / 2) =
      1 / 2 * (rr O i a ^ 2 * gr (rr O i) (rr O j) a) -
        1 / 2 * (rr O i a * ff (rr O i) a * rr O j a) := fun a => by ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, gr_sum_sq]
  ring

lemma cj_PA_ji (i j : Fin d) (O : OGrp d) :
    cj (PA i j) O j i = -(1 / 2) * ∑ a, ff (rr O i) a * rr O j a ^ 2 := by
  rw [cj_PA_row]
  have h1 : ∀ a, rr O j a * ((rr O i a * gr (rr O i) (rr O j) a - rr O j a * ff (rr O i) a) / 2) =
      1 / 2 * (rr O i a * rr O j a * gr (rr O i) (rr O j) a) -
        1 / 2 * (ff (rr O i) a * rr O j a ^ 2) := fun a => by ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, gr_sum_mul]
  ring

/-- Multiplication by `O` preserves the norm. -/
lemma row_norm (u : Fin d → ℝ) (O : OGrp d) :
    ∑ m, (∑ b, u b * rr O m b) ^ 2 = ∑ b, u b ^ 2 := by
  have h := sum_cj (fun _ => vecMulVec u u) O
  have h1 : ∀ m, cj (fun _ : OGrp d => vecMulVec u u) O m m = (∑ b, u b * rr O m b) ^ 2 :=
    fun m => cj_vv (fun _ => u) O m
  rw [Finset.sum_congr rfl fun m _ => h1 m] at h
  rw [h]
  exact trace_vv u

lemma row_PA (i j : Fin d) (O : OGrp d) : ∑ m, cj (PA i j) O i m ^ 2 =
    ∑ a, ((rr O i a * gr (rr O i) (rr O j) a - rr O j a * ff (rr O i) a) / 2) ^ 2 := by
  refine Eq.trans ?_ (row_norm
    (fun a => (rr O i a * gr (rr O i) (rr O j) a - rr O j a * ff (rr O i) a) / 2) O)
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cj_PA_comm, cj_PA_row]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-! ### The two exceptional rows removed -/

lemma sum_compl_two {i j : Fin d} (hij : i ≠ j) (f : Fin d → ℝ) :
    ∑ l ∈ ({i, j} : Finset (Fin d))ᶜ, f l = ∑ l, f l - f i - f j := by
  have h := Finset.sum_add_sum_compl ({i, j} : Finset (Fin d)) f
  rw [Finset.sum_pair hij] at h
  linarith

lemma block_split {i j : Fin d} (hij : i ≠ j) {N : Fin d → Fin d → ℝ} (hN : ∀ a b, N a b = N b a) :
    ∑ l ∈ ({i, j} : Finset (Fin d))ᶜ, ∑ m ∈ ({i, j} : Finset (Fin d))ᶜ, N l m ^ 2 =
      ∑ l, ∑ m, N l m ^ 2 - 2 * ∑ m, N i m ^ 2 - 2 * ∑ m, N j m ^ 2 +
        N i i ^ 2 + N j j ^ 2 + 2 * N j i ^ 2 := by
  have h1 : ∀ l, ∑ m ∈ ({i, j} : Finset (Fin d))ᶜ, N l m ^ 2 =
      ∑ m, N l m ^ 2 - N l i ^ 2 - N l j ^ 2 := fun l => sum_compl_two hij fun m => N l m ^ 2
  have h2 : ∀ k, ∑ l, N l k ^ 2 = ∑ m, N k m ^ 2 := fun k =>
    Finset.sum_congr rfl fun m _ => by rw [hN m k]
  rw [Finset.sum_congr rfl fun l _ => h1 l,
    sum_compl_two hij fun l => ∑ m, N l m ^ 2 - N l i ^ 2 - N l j ^ 2,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2 i, h2 j, hN i j]
  ring

/-- `Q_ij = ∑ f_a² q_a²`. -/
noncomputable def QQ (i j : Fin d) (O : OGrp d) : ℝ := ∑ a, ff (rr O i) a ^ 2 * rr O j a ^ 2

/-- `G_ij = ∑ p_a² r_a²`. -/
noncomputable def GG (i j : Fin d) (O : OGrp d) : ℝ :=
  ∑ a, (rr O i a * gr (rr O i) (rr O j) a) ^ 2

lemma cont_QQ (i j : Fin d) : Continuous (QQ i j) :=
  continuous_finsetSum _ fun a _ => ((cont_ff i a).pow 2).mul ((cont_rr j a).pow 2)

lemma cont_GG (i j : Fin d) : Continuous (GG i j) :=
  continuous_finsetSum _ fun a _ => ((cont_rr i a).mul (cont_gr i j a)).pow 2

lemma QQ_le (i j : Fin d) (O : OGrp d) : QQ i j O ≤ 1 := by
  unfold QQ
  rw [← rr_unit O j]
  exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_left (sq_nonneg _) (ff_sq_le (rr_unit O i) a)

lemma GG_nonneg (i j : Fin d) (O : OGrp d) : 0 ≤ GG i j O :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `4 |Φ p|²` is close to `Q_ij`. -/
lemma row_close (i j : Fin d) (O : OGrp d) {η : ℝ} (hη : 0 < η) :
    |4 * ∑ m, cj (PA i j) O i m ^ 2 - QQ i j O| ≤ η + (1 + 1 / η) * GG i j O := by
  have h1 : ∀ x y : ℝ, |(x - y) ^ 2 - y ^ 2| ≤ η * y ^ 2 + (1 + 1 / η) * x ^ 2 := by
    intro x y
    have hu : η * (1 / η) = 1 := mul_one_div_cancel hη.ne'
    have h2 : 0 ≤ 1 / η * (x - η * y) ^ 2 := by positivity
    have h3 : 0 ≤ 1 / η * (x + η * y) ^ 2 := by positivity
    have e2 : 1 / η * (x - η * y) ^ 2 = 1 / η * x ^ 2 - 2 * (x * y) + η * y ^ 2 := by
      linear_combination (-2 * (x * y) + η * y ^ 2) * hu
    have e3 : 1 / η * (x + η * y) ^ 2 = 1 / η * x ^ 2 + 2 * (x * y) + η * y ^ 2 := by
      linear_combination (2 * (x * y) + η * y ^ 2) * hu
    rw [e2] at h2
    rw [e3] at h3
    exact abs_le.2 ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
  have h4 : 4 * ∑ m, cj (PA i j) O i m ^ 2 - QQ i j O =
      ∑ a, ((rr O i a * gr (rr O i) (rr O j) a - rr O j a * ff (rr O i) a) ^ 2 -
        (rr O j a * ff (rr O i) a) ^ 2) := by
    unfold QQ
    rw [row_PA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h5 : ∑ a, (rr O j a * ff (rr O i) a) ^ 2 = QQ i j O := by
    unfold QQ
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h4]
  have h7 : ∑ a, |(rr O i a * gr (rr O i) (rr O j) a - rr O j a * ff (rr O i) a) ^ 2 -
      (rr O j a * ff (rr O i) a) ^ 2| ≤ ∑ a, (η * (rr O j a * ff (rr O i) a) ^ 2 +
        (1 + 1 / η) * (rr O i a * gr (rr O i) (rr O j) a) ^ 2) :=
    Finset.sum_le_sum fun a _ => h1 (rr O i a * gr (rr O i) (rr O j) a) (rr O j a * ff (rr O i) a)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (h7.trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h5]
  have h6 := mul_le_mul_of_nonneg_left (QQ_le i j O) hη.le
  unfold GG
  linarith

/-! ### Integrals -/

lemma int_add {f g : OGrp d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ O, (f O + g O) ∂haarO d = ∫ O, f O ∂haarO d + ∫ O, g O ∂haarO d :=
  integral_add (int_cont hf) (int_cont hg)

lemma int_mul (c : ℝ) (f : OGrp d → ℝ) : ∫ O, c * f O ∂haarO d = c * ∫ O, f O ∂haarO d :=
  integral_const_mul c f

lemma int_abs_le {f g : OGrp d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ O, |f O| ≤ g O) : |∫ O, f O ∂haarO d| ≤ ∫ O, g O ∂haarO d := by
  have h1 := integral_mono (int_cont hf) (int_cont hg) fun O => (abs_le.1 (h O)).2
  have h2 := integral_mono (int_cont hg.neg) (int_cont hf) fun O => (abs_le.1 (h O)).1
  have h3 : ∫ O, (-g) O ∂haarO d = -∫ O, g O ∂haarO d := integral_neg g
  exact abs_le.2 ⟨h3 ▸ h2, h1⟩

/-- `‖B‖²`. -/
noncomputable def BB (i j : Fin d) (O : OGrp d) : ℝ := ∑ l ∈ ({i, j} : Finset (Fin d))ᶜ,
  ∑ m ∈ ({i, j} : Finset (Fin d))ᶜ, cj (PA i j) O l m ^ 2

lemma cont_BB (i j : Fin d) : Continuous (BB i j) :=
  continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun m _ =>
    (continuous_cj (cont_PA i j) l m).pow 2

/-- The three small squares. -/
noncomputable def EE (i j : Fin d) (O : OGrp d) : ℝ :=
  (∑ a, rr O i a * ff (rr O i) a * rr O j a) ^ 2 +
    ((∑ a, rr O j a * ff (rr O j) a * rr O i a) ^ 2 +
      1 / 2 * (∑ a, ff (rr O i) a * rr O j a ^ 2) ^ 2)

lemma cont_lf (i j : Fin d) :
    Continuous fun O : OGrp d => (∑ a, rr O i a * ff (rr O i) a * rr O j a) ^ 2 :=
  (continuous_finsetSum _ fun a _ => ((cont_rr i a).mul (cont_ff i a)).mul (cont_rr j a)).pow 2

lemma cont_of (i j : Fin d) :
    Continuous fun O : OGrp d => (∑ a, ff (rr O i) a * rr O j a ^ 2) ^ 2 :=
  (continuous_finsetSum _ fun a _ => (cont_ff i a).mul ((cont_rr j a).pow 2)).pow 2

lemma cont_EE (i j : Fin d) : Continuous (EE i j) :=
  (cont_lf i j).add ((cont_lf j i).add (continuous_const.mul (cont_of i j)))

lemma BB_eq {i j : Fin d} (hij : i ≠ j) (O : OGrp d) : BB i j O = 1 / 2 -
    2 * ∑ m, cj (PA i j) O i m ^ 2 - 2 * ∑ m, cj (PA j i) O j m ^ 2 + EE i j O := by
  unfold BB
  rw [block_split hij (cj_PA_comm i j O), sum_sq_cj]
  have h1 : ∑ a, ∑ b, PA i j O a b ^ 2 = 1 / 2 :=
    phiA_norm (rr_unit O i) (rr_unit O j) (rr_ne O hij)
  have h2 : ∀ k m, cj (PA i j) O k m ^ 2 = cj (PA j i) O k m ^ 2 := fun k m => by
    rw [cj_PA_swap i j O k m, neg_sq]
  have h3 : ∑ m, cj (PA i j) O j m ^ 2 = ∑ m, cj (PA j i) O j m ^ 2 :=
    Finset.sum_congr rfl fun m _ => h2 j m
  rw [h1, h3, h2 j j, cj_PA_ii i j, cj_PA_ii j i, cj_PA_ji i j]
  unfold EE
  ring

lemma BB_close {i j : Fin d} (hij : i ≠ j) (O : OGrp d) {η : ℝ} (hη : 0 < η) :
    |BB i j O + (1 / 2 * QQ i j O + (1 / 2 * QQ j i O + -(1 / 2)))| ≤
      η + (1 / 2 * (1 + 1 / η) * GG i j O + (1 / 2 * (1 + 1 / η) * GG j i O + EE i j O)) := by
  have h1 := abs_le.1 (row_close i j O hη)
  have h2 := abs_le.1 (row_close j i O hη)
  have h3 : 0 ≤ EE i j O := by
    unfold EE
    positivity
  rw [BB_eq hij O]
  exact abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩

/-- **The mean of `‖B‖²` is close to `1/6`.** -/
theorem BB_mean (hd : 4 ≤ d) {i j : Fin d} (hij : i ≠ j) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    |∫ O, BB i j O ∂haarO d - 1 / 6| ≤ η + 9 / (η * (d - 1)) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have cQ := cont_QQ i j
  have cQ' := cont_QQ j i
  have cG := cont_GG i j
  have cG' := cont_GG j i
  have cE := cont_EE i j
  have cB := cont_BB i j
  have h := int_abs_le (f := fun O => BB i j O + (1 / 2 * QQ i j O + (1 / 2 * QQ j i O + -(1 / 2))))
    (g := fun O => η + (1 / 2 * (1 + 1 / η) * GG i j O + (1 / 2 * (1 + 1 / η) * GG j i O +
      EE i j O)))
    (cB.add ((continuous_const.mul cQ).add ((continuous_const.mul cQ').add continuous_const)))
    (continuous_const.add ((continuous_const.mul cG).add ((continuous_const.mul cG').add cE)))
    fun O => BB_close hij O hη
  have e1 : ∫ O, (BB i j O + (1 / 2 * QQ i j O + (1 / 2 * QQ j i O + -(1 / 2)))) ∂haarO d =
      ∫ O, BB i j O ∂haarO d + (1 / 2 * ∫ O, QQ i j O ∂haarO d +
        (1 / 2 * ∫ O, QQ j i O ∂haarO d + -(1 / 2))) := by
    rw [int_add (f := fun O => BB i j O)
        (g := fun O => 1 / 2 * QQ i j O + (1 / 2 * QQ j i O + -(1 / 2))) cB
        ((continuous_const.mul cQ).add ((continuous_const.mul cQ').add continuous_const)),
      int_add (f := fun O => 1 / 2 * QQ i j O) (g := fun O => 1 / 2 * QQ j i O + -(1 / 2))
        (continuous_const.mul cQ) ((continuous_const.mul cQ').add continuous_const),
      int_add (f := fun O => 1 / 2 * QQ j i O) (g := fun _ => -(1 / 2))
        (continuous_const.mul cQ') continuous_const, int_mul, int_mul, int_const]
  have e2 : ∫ O, (η + (1 / 2 * (1 + 1 / η) * GG i j O + (1 / 2 * (1 + 1 / η) * GG j i O +
      EE i j O))) ∂haarO d = η + (1 / 2 * (1 + 1 / η) * ∫ O, GG i j O ∂haarO d +
        (1 / 2 * (1 + 1 / η) * ∫ O, GG j i O ∂haarO d + ∫ O, EE i j O ∂haarO d)) := by
    rw [int_add (f := fun _ => η) (g := fun O => 1 / 2 * (1 + 1 / η) * GG i j O +
          (1 / 2 * (1 + 1 / η) * GG j i O + EE i j O)) continuous_const
        ((continuous_const.mul cG).add ((continuous_const.mul cG').add cE)),
      int_add (f := fun O => 1 / 2 * (1 + 1 / η) * GG i j O)
        (g := fun O => 1 / 2 * (1 + 1 / η) * GG j i O + EE i j O)
        (continuous_const.mul cG) ((continuous_const.mul cG').add cE),
      int_add (f := fun O => 1 / 2 * (1 + 1 / η) * GG j i O) (g := fun O => EE i j O)
        (continuous_const.mul cG') cE, int_mul, int_mul, int_const]
  have e3 : ∫ O, EE i j O ∂haarO d =
      ∫ O : OGrp d, (∑ a, rr O i a * ff (rr O i) a * rr O j a) ^ 2 ∂haarO d +
        (∫ O : OGrp d, (∑ a, rr O j a * ff (rr O j) a * rr O i a) ^ 2 ∂haarO d +
          1 / 2 * ∫ O : OGrp d, (∑ a, ff (rr O i) a * rr O j a ^ 2) ^ 2 ∂haarO d) := by
    unfold EE
    have k1 : Continuous fun O : OGrp d => 1 / 2 * (∑ a, ff (rr O i) a * rr O j a ^ 2) ^ 2 :=
      continuous_const.mul (cont_of i j)
    have k2 : Continuous fun O : OGrp d => (∑ a, rr O j a * ff (rr O j) a * rr O i a) ^ 2 +
        1 / 2 * (∑ a, ff (rr O i) a * rr O j a ^ 2) ^ 2 := (cont_lf j i).add k1
    rw [int_add (cont_lf i j) k2, int_add (cont_lf j i) k1, int_mul]
  have h' : |∫ O, BB i j O ∂haarO d + (1 / 2 * ∫ O, QQ i j O ∂haarO d +
      (1 / 2 * ∫ O, QQ j i O ∂haarO d + -(1 / 2)))| ≤ η + (1 / 2 * (1 + 1 / η) *
        ∫ O, GG i j O ∂haarO d + (1 / 2 * (1 + 1 / η) * ∫ O, GG j i O ∂haarO d +
          ∫ O, EE i j O ∂haarO d)) := by
    rw [← e1, ← e2]
    exact h
  have m1 : ((d : ℝ) - 1) * |∫ O, QQ i j O ∂haarO d - 1 / 3| ≤ 3 := M_bound hij.symm hd
  have m2 : ((d : ℝ) - 1) * |∫ O, QQ j i O ∂haarO d - 1 / 3| ≤ 3 := M_bound hij hd
  have g1 : ((d : ℝ) - 1) * ∫ O, GG i j O ∂haarO d ≤ 1 := lin_gr hij.symm
  have g2 : ((d : ℝ) - 1) * ∫ O, GG j i O ∂haarO d ≤ 1 := lin_gr hij
  have l1 := lin_ff hij.symm
  have l2 := lin_ff hij
  have o1 := off_bound hij.symm
  rw [e3] at h'
  set β := ∫ O, BB i j O ∂haarO d
  set M1 := ∫ O, QQ i j O ∂haarO d
  set M2 := ∫ O, QQ j i O ∂haarO d
  set G1 := ∫ O, GG i j O ∂haarO d
  set G2 := ∫ O, GG j i O ∂haarO d
  set L1 := ∫ O : OGrp d, (∑ a, rr O i a * ff (rr O i) a * rr O j a) ^ 2 ∂haarO d
  set L2 := ∫ O : OGrp d, (∑ a, rr O j a * ff (rr O j) a * rr O i a) ^ 2 ∂haarO d
  set L3 := ∫ O : OGrp d, (∑ a, ff (rr O i) a * rr O j a ^ 2) ^ 2 ∂haarO d
  set δ : ℝ := 1 / (d - 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have b : ∀ {x c : ℝ}, ((d : ℝ) - 1) * x ≤ c → x ≤ c * δ := by
    intro x c hx
    rw [hδ, mul_one_div, le_div_iff₀ hd1]
    linarith
  have m1' := abs_le.1 (b m1)
  have m2' := abs_le.1 (b m2)
  have g1' := b g1
  have g2' := b g2
  have l1' := b l1
  have l2' := b l2
  have o2 : ((d : ℝ) - 1) * L3 ≤ 4 := by
    have h1 : ((d : ℝ) + 1) * ((d - 1) * L3) ≤ (d + 1) * 4 := by
      refine le_trans (le_of_eq ?_) (o1.trans (by linarith))
      ring
    exact le_of_mul_le_mul_left h1 (by linarith)
  have o2' := b o2
  have hi : 1 ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    linarith
  have hk : 0 ≤ 1 / 2 * (1 + 1 / η) := by positivity
  have g1'' := mul_le_mul_of_nonneg_left g1' hk
  have g2'' := mul_le_mul_of_nonneg_left g2' hk
  have hδi : δ ≤ 1 / η * δ := by nlinarith [mul_nonneg (sub_nonneg.2 hi) hδ0.le]
  have e9 : 9 / (η * (d - 1)) = 9 * (1 / η * δ) := by
    rw [hδ, one_div, one_div, ← mul_inv, ← div_eq_mul_inv]
  rw [e9]
  have hB := abs_le.1 h'
  have e5 : 1 / 2 * (1 + 1 / η) * (1 * δ) = 1 / 2 * δ + 1 / 2 * (1 / η * δ) := by ring
  rw [e5] at g1'' g2''
  exact abs_le.2 ⟨by linarith [hB.1, m1'.1, m1'.2, m2'.1, m2'.2],
    by linarith [hB.2, m1'.1, m1'.2, m2'.1, m2'.2]⟩

/-! ### The trace over the other rows -/

noncomputable def TT (i j : Fin d) (O : OGrp d) : ℝ :=
  ∑ l ∈ ({i, j} : Finset (Fin d))ᶜ, cj (PA i j) O l l

lemma cont_TT (i j : Fin d) : Continuous (TT i j) :=
  continuous_finsetSum _ fun l _ => continuous_cj (cont_PA i j) l l

lemma sum_PA (i j : Fin d) (O : OGrp d) : ∑ k, cj (PA i j) O k k = 0 := by
  rw [sum_cj]
  exact phiA_trace _ _

lemma TT_eq {i j : Fin d} (hij : i ≠ j) (O : OGrp d) : TT i j O = yh i j O - yh j i O := by
  unfold TT
  rw [sum_compl_two hij fun l => cj (PA i j) O l l, sum_PA]
  have h1 : cj (PA i j) O j j = -cj (PA j i) O j j := by rw [cj_PA_swap i j O j j, neg_neg]
  rw [h1, cj_PA_ii i j, cj_PA_ii j i]
  unfold yh hh
  have h2 : ∀ p q : Fin d → ℝ, ∑ a, p a * (ff p a - ss a / d) * q a =
      ∑ a, p a * ff p a * q a - ∑ a, ss a / d * (p a * q a) := by
    intro p q
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ a, ss a / d * (rr O j a * rr O i a) = ∑ a, ss a / d * (rr O i a * rr O j a) :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [h2, h2, h3]
  ring

lemma TT_two (hd : 4 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    (d : ℝ) ^ 2 * ∫ O, TT i j O ^ 2 ∂haarO d ≤ 1936 := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have c1 : Continuous fun O => yh i j O ^ 2 := (cont_yh i j).pow 2
  have c2 : Continuous fun O => yh j i O ^ 2 := (cont_yh j i).pow 2
  have h1 : ∫ O, TT i j O ^ 2 ∂haarO d ≤ ∫ O, (2 * yh i j O ^ 2 + 2 * yh j i O ^ 2) ∂haarO d := by
    refine integral_mono (int_cont ((cont_TT i j).pow 2))
      (int_cont ((continuous_const.mul c1).add (continuous_const.mul c2))) fun O => ?_
    change TT i j O ^ 2 ≤ 2 * yh i j O ^ 2 + 2 * yh j i O ^ 2
    rw [TT_eq hij]
    nlinarith [sq_nonneg (yh i j O + yh j i O)]
  have k1 : Continuous fun O => 2 * yh i j O ^ 2 := continuous_const.mul c1
  have k2 : Continuous fun O => 2 * yh j i O ^ 2 := continuous_const.mul c2
  rw [int_add k1 k2, int_mul, int_mul] at h1
  have h2 := yh_two hij.symm
  have h3 := yh_two hij
  set Y1 := ∫ O, yh i j O ^ 2 ∂haarO d
  set Y2 := ∫ O, yh j i O ^ 2 ∂haarO d
  set τ := ∫ O, TT i j O ^ 2 ∂haarO d with hτ
  have hτ0 : 0 ≤ τ := integral_nonneg fun O => sq_nonneg _
  have h4 : (d : ℝ) * ((d - 1) * τ) ≤ 1452 := by
    have h5 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by linarith) (by linarith) : (0 : ℝ) ≤ d * (d - 1))
    nlinarith
  have h6 : (d : ℝ) * (d * τ) ≤ d * (4 / 3 * ((d - 1) * τ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hd4) hτ0]
  nlinarith

/-! ### `A'_ij` as a linear combination -/

lemma two_skewK {W : Matrix (Fin d) (Fin d) ℝ} (hW : ∀ a b, W b a = W a b) (a b : Fin d) :
    ((2 : ℝ) • skewK W) a b = sg a b * W a b := by
  have h : ((2 : ℝ) • skewK W) a b =
      2 * (2⁻¹ * ((if b ≤ a then W a b else 0) - if a ≤ b then W b a else 0)) := rfl
  rw [h, hW a b]
  unfold sg
  rcases lt_trichotomy a b with h1 | h1 | h1
  · rw [if_neg (not_le.2 h1), if_pos h1.le, if_neg (not_lt.2 h1.le), if_pos h1]
    ring
  · subst h1
    simp
  · rw [if_pos h1.le, if_neg (not_le.2 h1), if_pos h1]
    ring

theorem A_eq (O : OGrp d) (l : Fin d → ℝ) (i j : Fin d) :
    Apart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j = ∑ k, l k * cj (PA i j) O k k := by
  set W := (O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ with hW
  have hWa : ∀ a b, W a b = ∑ k, l k * (rr O k a * rr O k b) := fun a b => W_apply O l a b
  have hWs : ∀ a b, W b a = W a b := fun a b => by
    rw [hWa, hWa]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : Apart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ W i j =
      ∑ a, ∑ b, rr O i a * (sg a b * W a b) * rr O j b := by
    have h2 := cj_rr (fun _ => (2 : ℝ) • skewK W) O i j
    simp only [two_skewK hWs] at h2
    rw [← h2]
    unfold Apart cj
    rw [Matrix.transpose_transpose]
  have h3 : ∀ k, cj (PA i j) O k k =
      ∑ a, ∑ b, rr O i a * (sg a b * (rr O k a * rr O k b)) * rr O j b := by
    intro k
    set X := ∑ a, ∑ b, rr O i a * (sg a b * (rr O k a * rr O k b)) * rr O j b with hX
    have h4 : ∑ a, ∑ b, rr O i b * (sg b a * (rr O k b * rr O k a)) * rr O j a = X :=
      Finset.sum_comm
    have h5 : cj (PA i j) O k k = 1 / 2 * X +
        1 / 2 * ∑ a, ∑ b, rr O i b * (sg b a * (rr O k b * rr O k a)) * rr O j a := by
      rw [cj_rr, hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h6 : PA i j O a b = sg a b * (rr O i a * rr O j b - rr O i b * rr O j a) / 2 := rfl
      rw [h6, sg_anti a b]
      ring
    rw [h5, h4]
    ring
  have h7 : ∀ a b, rr O i a * (sg a b * W a b) * rr O j b =
      ∑ k, l k * (rr O i a * (sg a b * (rr O k a * rr O k b)) * rr O j b) := by
    intro a b
    rw [hWa, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h9 : ∀ a, ∑ b, ∑ k, l k * (rr O i a * (sg a b * (rr O k a * rr O k b)) * rr O j b) =
      ∑ k, ∑ b, l k * (rr O i a * (sg a b * (rr O k a * rr O k b)) * rr O j b) := fun a =>
    Finset.sum_comm
  rw [h1]
  simp only [h7, h3, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => h9 a]
  exact Finset.sum_comm

/-! ### The final estimate -/

/-- The arithmetic at the end. -/
lemma final_real {D n w V v β τ X η : ℝ} (hD : 4 ≤ D) (hn : n + 2 = D) (hη : 0 < η)
    (hη1 : η ≤ 1) (hX : (n + 2) * (n - 1) * n * X = V * (2 * n * β - 2 * τ)) (hV0 : 0 ≤ V)
    (hV : V ≤ n * w ^ 2) (hv1 : V ≤ D * v) (hv2 : D * v ≤ V + 2 * w ^ 2)
    (hβ : |β - 1 / 6| ≤ η + 9 / (η * (D - 1))) (hτ0 : 0 ≤ τ) (hτ : D ^ 2 * τ ≤ 1936) :
    |D * X - v / 3| ≤ (4 * η + 1020 * (1 / (η * D))) * w ^ 2 := by
  have hn2 : 2 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hD0 : 0 < D := by linarith
  have hw : 0 ≤ w ^ 2 := sq_nonneg w
  set g : ℝ := 1 / (η * D) with hg
  have hg1 : 1 / D ≤ g := by
    rw [hg]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hg0 : 0 < g := by positivity
  have h9 : 9 / (η * (D - 1)) ≤ 12 * g := by
    rw [hg, mul_one_div, div_le_div_iff₀ (mul_pos hη (by linarith)) (by positivity)]
    nlinarith [mul_nonneg hη.le (sub_nonneg.2 hD)]
  have hβ' : |β - 1 / 6| ≤ η + 12 * g := by linarith
  have hτ1 : τ ≤ 121 := by
    have h1 : 16 * τ ≤ D ^ 2 * τ := mul_le_mul_of_nonneg_right (by nlinarith) hτ0
    linarith
  -- divide by `n`
  have hnn := hn0.ne'
  obtain ⟨V', hV'⟩ : ∃ V', V = n * V' := ⟨V / n, by field_simp⟩
  have hV'0 : 0 ≤ V' := by
    rw [hV'] at hV0
    exact nonneg_of_mul_nonneg_right hV0 hn0
  have hV'1 : V' ≤ w ^ 2 := by
    rw [hV'] at hV
    exact le_of_mul_le_mul_left hV hn0
  have hX1 : (n - 1) * (D * X) = 2 * V * β - 2 * V' * τ := by
    have h1 : n * ((n - 1) * (D * X)) = n * (2 * V * β - 2 * V' * τ) := by
      rw [← hn]
      have h2 : n * (2 * V * β - 2 * V' * τ) = V * (2 * n * β - 2 * τ) := by
        rw [hV']
        ring
      rw [h2, ← hX]
      ring
    exact mul_left_cancel₀ hn0.ne' h1
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_right (hV0.trans hv1) hD0
  have hvw : v ≤ w ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hD0
    rw [← hn] at hv2 ⊢
    nlinarith
  have hkey : (n - 1) * (D * X - v / 3) =
      2 * V * (β - 1 / 6) - 2 * V' * τ - (D * v - V) / 3 + v := by
    rw [mul_sub, hX1, ← hn]
    ring
  have t1 : |2 * V * (β - 1 / 6)| ≤ 2 * (n * w ^ 2) * (η + 12 * g) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * V)]
    exact mul_le_mul (by linarith) hβ' (abs_nonneg _) (by positivity)
  have t2 : V' * τ ≤ w ^ 2 * 121 := mul_le_mul hV'1 hτ1 hτ0 hw
  have t3 : 0 ≤ V' * τ := mul_nonneg hV'0 hτ0
  have t1' := abs_le.1 t1
  have t4 : |(n - 1) * (D * X - v / 3)| ≤ 2 * (n * w ^ 2) * (η + 12 * g) + 243 * w ^ 2 := by
    rw [hkey]
    exact abs_le.2 ⟨by linarith [t1'.1], by linarith [t1'.2]⟩
  have t5 : 243 ≤ (n - 1) * (972 * g) := by
    have h1 : 243 ≤ (n - 1) * (972 * (1 / D)) := by
      have e : (n - 1) * (972 * (1 / D)) = 972 * (n - 1) / D := by ring
      rw [e, le_div_iff₀ hD0]
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have t6 : 243 * w ^ 2 ≤ (n - 1) * (972 * g) * w ^ 2 := mul_le_mul_of_nonneg_right t5 hw
  have t7 : 2 * (n * w ^ 2) * (η + 12 * g) ≤ (n - 1) * (4 * w ^ 2 * (η + 12 * g)) := by
    have h1 : 0 ≤ w ^ 2 * (η + 12 * g) := by positivity
    nlinarith [mul_nonneg h1 (sub_nonneg.2 hn2)]
  have t8 : (n - 1) * |D * X - v / 3| ≤ (n - 1) * ((4 * η + 1020 * g) * w ^ 2) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < n - 1)] at t4
    refine t4.trans ((add_le_add t7 t6).trans (le_of_eq ?_))
    ring
  exact le_of_mul_le_mul_left t8 (by linarith)

set_option maxHeartbeats 1000000 in
/-- **Bridge C5.** -/
theorem A_two (hd : 4 ≤ d) {l : Fin d → ℝ} {w : ℝ} (h0 : ∀ k, 0 ≤ l k) (hw : ∀ k, l k ≤ w)
    {i j : Fin d} (hij : i ≠ j) (hl : l i = l j) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    |(d : ℝ) * ∫ O : OGrp d, Apart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ
        ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
          ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j ^ 2 ∂haarO d -
        ((∑ k, l k ^ 2) / d - ((∑ k, l k) / d) ^ 2) / 3| ≤
      3000 * (η + 1 / (η * d)) * w ^ 2 := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdn := hd0.ne'
  set J : Finset (Fin d) := {i, j} with hJ
  have hcard : (Jᶜ.card : ℝ) + 2 = d := by
    have h := Finset.card_add_card_compl J
    rw [hJ, Finset.card_pair hij, Fintype.card_fin] at h
    have h2 : (2 : ℝ) + (({i, j} : Finset (Fin d))ᶜ).card = d := by exact_mod_cast h
    rw [hJ]
    linarith
  have hne : Jᶜ.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1
    (by linarith : (0 : ℝ) < Jᶜ.card))
  obtain ⟨m, hm0, hmw⟩ := exists_mean hne h0 hw
  have cx := continuous_cj (cont_PA i j)
  let F : OGrp d → ℝ := fun O => ∑ k ∈ Jᶜ, (l k - m) * cj (PA i j) O k k
  have cF : Continuous F := continuous_finsetSum _ fun k _ => continuous_const.mul (cx k k)
  set a : ℝ := l i - m with ha
  have ha2 : a ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmw i) 2
  -- the value of `A'_ij`
  have hA : ∀ O : OGrp d, Apart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
        ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j ^ 2 =
      F O ^ 2 + (-(2 * a) * (F O * TT i j O) + a ^ 2 * TT i j O ^ 2) := by
    intro O
    have h1 : TT i j O = -cj (PA i j) O i i - cj (PA i j) O j j := by
      unfold TT
      rw [sum_compl_two hij fun l => cj (PA i j) O l l, sum_PA]
      ring
    have h2 : Apart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ
        ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
          ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j = F O - a * TT i j O := by
      rw [A_eq, split_mean J (sum_PA i j O) l m, hJ, Finset.sum_pair hij, ← hl, h1]
      change F O + _ = _
      rw [ha]
      ring
    rw [h2]
    ring
  have hFT : ∫ O, F O * TT i j O ∂haarO d = 0 :=
    exch_cross (exch_cj (PA_dep i j)) (fun k => cx k k) hm0
  have c1 : Continuous fun O => F O ^ 2 := cF.pow 2
  have c2 : Continuous fun O => F O * TT i j O := cF.mul (cont_TT i j)
  have c3 : Continuous fun O => TT i j O ^ 2 := (cont_TT i j).pow 2
  have hE : ∫ O : OGrp d, Apart (O : Matrix (Fin d) (Fin d) ℝ)ᵀ
      ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.diagonal l *
        ((O : Matrix (Fin d) (Fin d) ℝ)ᵀ)ᵀ) i j ^ 2 ∂haarO d =
      ∫ O, F O ^ 2 ∂haarO d + a ^ 2 * ∫ O, TT i j O ^ 2 ∂haarO d := by
    simp only [hA]
    have k1 : Continuous fun O => -(2 * a) * (F O * TT i j O) := continuous_const.mul c2
    have k2 : Continuous fun O => a ^ 2 * TT i j O ^ 2 := continuous_const.mul c3
    have k3 : Continuous fun O => -(2 * a) * (F O * TT i j O) + a ^ 2 * TT i j O ^ 2 := k1.add k2
    rw [int_add c1 k3, int_add k1 k2, int_mul, int_mul, hFT]
    ring
  have hlin := lin_two (cont_PA i j) (PA_symm i j) (PA_dep i j) hne hm0
  have hB := BB_mean hd hij hη hη1
  have hT := TT_two hd hij
  have hτ0 : 0 ≤ ∫ O, TT i j O ^ 2 ∂haarO d := integral_nonneg fun O => sq_nonneg _
  rw [hE]
  -- the sums over the eigenvalues
  have hV0 : 0 ≤ ∑ k ∈ Jᶜ, (l k - m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV1 : ∑ k ∈ Jᶜ, (l k - m) ^ 2 ≤ Jᶜ.card * w ^ 2 := by
    have h2 : ∀ k ∈ Jᶜ, (l k - m) ^ 2 ≤ w ^ 2 := fun k _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmw k) 2
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have s1 : ∑ k ∈ Jᶜ, (l k - m) ^ 2 =
      ∑ k, l k ^ 2 - 2 * m * ∑ k, l k + d * m ^ 2 - 2 * a ^ 2 := by
    rw [hJ, sum_compl_two hij fun k => (l k - m) ^ 2]
    have h1 : ∀ k, (l k - m) ^ 2 = l k ^ 2 - 2 * m * l k + m ^ 2 := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hl,
      ha]
    ring
  have s2 : ∑ k, l k = d * m + 2 * a := by
    have h1 := hm0
    rw [hJ, sum_compl_two hij fun k => l k - m, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hl] at h1
    rw [ha]
    linarith
  set v : ℝ := (∑ k, l k ^ 2) / d - ((∑ k, l k) / d) ^ 2 with hv
  have hdv : (d : ℝ) * v = ∑ k ∈ Jᶜ, (l k - m) ^ 2 + (2 - 4 / d) * a ^ 2 := by
    rw [hv, s1, s2]
    field_simp <;> ring
  have h4d : 4 / (d : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hd0]
    linarith
  have h4d0 : 0 < 4 / (d : ℝ) := by positivity
  have hv1 : ∑ k ∈ Jᶜ, (l k - m) ^ 2 ≤ d * v := by
    rw [hdv]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - 4 / d) (sq_nonneg a)]
  have hv2 : d * v ≤ ∑ k ∈ Jᶜ, (l k - m) ^ 2 + 2 * w ^ 2 := by
    rw [hdv]
    nlinarith [mul_nonneg h4d0.le (sq_nonneg a)]
  have hfin := final_real hd4 hcard hη hη1 hlin hV0 hV1 hv1 hv2 hB hτ0 hT
  change |(d : ℝ) * ∫ O, F O ^ 2 ∂haarO d - v / 3| ≤ _ at hfin
  set X := ∫ O, F O ^ 2 ∂haarO d
  set τ := ∫ O, TT i j O ^ 2 ∂haarO d
  set g : ℝ := 1 / (η * d) with hg
  have hg0 : 0 < g := by positivity
  have hg1 : 1 / (d : ℝ) ≤ g := by
    rw [hg]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hdt : (d : ℝ) * τ ≤ 1936 * g := by
    have h1 : (d : ℝ) * τ ≤ 1936 * (1 / d) := by
      rw [mul_one_div, le_div_iff₀ hd0]
      refine le_trans (le_of_eq ?_) hT
      ring
    linarith
  have hdt0 : 0 ≤ (d : ℝ) * τ := mul_nonneg hd0.le hτ0
  have h5 : a ^ 2 * (d * τ) ≤ w ^ 2 * (1936 * g) := mul_le_mul ha2 hdt hdt0 (sq_nonneg w)
  have h6 : 0 ≤ a ^ 2 * (d * τ) := mul_nonneg (sq_nonneg a) hdt0
  have h7 := abs_le.1 hfin
  have e : (d : ℝ) * (X + a ^ 2 * τ) - v / 3 = (d * X - v / 3) + a ^ 2 * (d * τ) := by ring
  rw [e]
  have h8 : 0 ≤ η * w ^ 2 := by positivity
  have h9 : 0 ≤ g * w ^ 2 := by positivity
  exact abs_le.2 ⟨by nlinarith [h7.1], by nlinarith [h7.2]⟩

end B301Sharp

#print axioms B301Sharp.BB_mean
#print axioms B301Sharp.A_two
