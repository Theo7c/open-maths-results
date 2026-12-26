/- Bridge C5, part 1: the averages needed for the second moment of `A'_ij`
(section 3 of C4-C5-PAPER-20261226.md). -/
import B301Sharp.STwo

open MeasureTheory ProbabilityTheory Finset Matrix B301
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d : ℕ}

/-! ### The sign `sign (a - b)` -/

def sg (a b : Fin d) : ℝ := if b < a then 1 else if a < b then -1 else 0

lemma sg_anti (a b : Fin d) : sg b a = -sg a b := by
  unfold sg
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt.2 h.le]
  · subst h
    simp
  · simp [h, not_lt.2 h.le]

lemma sg_sq (a b : Fin d) : sg a b ^ 2 = if a = b then 0 else 1 := by
  unfold sg
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt.2 h.le, h.ne]
  · subst h
    simp
  · simp [h, h.ne']

lemma sg_sq_le (a b : Fin d) : sg a b ^ 2 ≤ 1 := by
  rw [sg_sq]
  split_ifs <;> norm_num

lemma abs_sg (a b : Fin d) : |sg a b| ≤ 1 := by
  have h := sg_sq_le a b
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

lemma anti_sum {F : Fin d → Fin d → ℝ} (h : ∀ a b, F b a = -F a b) : ∑ a, ∑ b, F a b = 0 := by
  have h1 : ∑ a, ∑ b, F b a = -∑ a, ∑ b, F a b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => h a b
  have h2 : ∑ a, ∑ b, F b a = ∑ a, ∑ b, F a b := Finset.sum_comm
  linarith

/-- Row sums of the sign matrix. -/
def ss (a : Fin d) : ℝ := ∑ b, sg a b

lemma sum_ss : ∑ a : Fin d, ss a = 0 := anti_sum sg_anti

lemma nat_sg (a n : ℕ) :
    ∑ b ∈ Finset.range n, (if b < a then (1 : ℝ) else if a < b then -1 else 0) =
      if n ≤ a then (n : ℝ) else 2 * a + 1 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_trichotomy n a with h | h | h
    · rw [if_pos h.le, if_pos h, if_pos (show n + 1 ≤ a from h)]
      push_cast
      ring
    · subst h
      rw [if_pos le_rfl, if_neg (lt_irrefl n), if_neg (lt_irrefl n),
        if_neg (show ¬ n + 1 ≤ n by omega)]
      push_cast
      ring
    · rw [if_neg (show ¬ n ≤ a by omega), if_neg (show ¬ n < a by omega), if_pos h,
        if_neg (show ¬ n + 1 ≤ a by omega)]
      push_cast
      ring

lemma ss_eq (a : Fin d) : ss a = 2 * ((a : ℕ) : ℝ) + 1 - d := by
  have h := nat_sg (a : ℕ) d
  rw [if_neg (show ¬ d ≤ (a : ℕ) from not_le.2 a.isLt), ← Fin.sum_univ_eq_sum_range
    (fun b : ℕ => if b < (a : ℕ) then (1 : ℝ) else if (a : ℕ) < b then -1 else 0) d] at h
  rw [← h]
  unfold ss sg
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.lt_def]

lemma nat_sq (n : ℕ) (t : ℝ) : ∑ a ∈ Finset.range n, (2 * (a : ℝ) + 1 - t) ^ 2 =
    n * (4 * (n : ℝ) ^ 2 - 1) / 3 - 2 * t * (n : ℝ) ^ 2 + n * t ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_ss_sq : ∑ a : Fin d, ss a ^ 2 = d * ((d : ℝ) ^ 2 - 1) / 3 := by
  have h := nat_sq d (d : ℝ)
  rw [← Fin.sum_univ_eq_sum_range (fun a : ℕ => (2 * (a : ℝ) + 1 - (d : ℝ)) ^ 2) d] at h
  have h1 : ∑ a : Fin d, ss a ^ 2 = ∑ a : Fin d, (2 * ((a : ℕ) : ℝ) + 1 - (d : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [ss_eq a]
  rw [h1, h]
  ring

lemma sum_sg_sq (a : Fin d) : ∑ b, sg a b ^ 2 = (d : ℝ) - 1 := by
  have h : ∀ b, sg a b ^ 2 = 1 - if a = b then (1 : ℝ) else 0 := by
    intro b
    rw [sg_sq]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ a), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

/-! ### Rows -/

/-- The row `i` of `O`. -/
abbrev rr (O : OGrp d) (i : Fin d) : Fin d → ℝ := (O : Matrix (Fin d) (Fin d) ℝ) i

lemma rr_unit (O : OGrp d) (i : Fin d) : ∑ a, rr O i a ^ 2 = 1 := row_unit O i

lemma rr_ne (O : OGrp d) {i j : Fin d} (h : i ≠ j) : ∑ a, rr O i a * rr O j a = 0 := by
  have h1 := row_dot O i j
  rw [if_neg h] at h1
  exact h1

lemma cont_rr (i a : Fin d) : Continuous fun O : OGrp d => rr O i a := continuous_entry i a

lemma rr_dep {O O' : OGrp d} {J : Finset (Fin d)} (h : ∀ i ∈ J, ∀ a,
    (O : Matrix (Fin d) (Fin d) ℝ) i a = (O' : Matrix (Fin d) (Fin d) ℝ) i a) {i : Fin d}
    (hi : i ∈ J) : rr O i = rr O' i := funext fun a => h i hi a

lemma cj_rr (Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ) (O : OGrp d) (k m : Fin d) :
    cj Φ O k m = ∑ a, ∑ b, rr O k a * Φ O a b * rr O m b := cj_apply Φ O k m

/-- `f_a = ∑_b s_ab p_b²`. -/
def ff (p : Fin d → ℝ) (a : Fin d) : ℝ := ∑ b, sg a b * p b ^ 2

/-- `r_a = ∑_b s_ab p_b q_b`. -/
def gr (p q : Fin d → ℝ) (a : Fin d) : ℝ := ∑ b, sg a b * (p b * q b)

lemma cont_ff (i a : Fin d) : Continuous fun O : OGrp d => ff (rr O i) a := by
  unfold ff
  exact continuous_finsetSum _ fun b _ => continuous_const.mul ((cont_rr i b).pow 2)

lemma cont_gr (i j a : Fin d) : Continuous fun O : OGrp d => gr (rr O i) (rr O j) a := by
  unfold gr
  exact continuous_finsetSum _ fun b _ => continuous_const.mul ((cont_rr i b).mul (cont_rr j b))

lemma abs_ff_le {p : Fin d → ℝ} (hp : ∑ a, p a ^ 2 = 1) (a : Fin d) : |ff p a| ≤ 1 := by
  unfold ff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← hp]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg (p b))]
  exact mul_le_of_le_one_left (sq_nonneg _) (abs_sg a b)

lemma ff_sq_le {p : Fin d → ℝ} (hp : ∑ a, p a ^ 2 = 1) (a : Fin d) : ff p a ^ 2 ≤ 1 := by
  have h := abs_le.1 (abs_ff_le hp a)
  nlinarith [h.1, h.2]

lemma sum_sq_ff (p : Fin d → ℝ) : ∑ a, ff p a * p a ^ 2 = 0 := by
  have h : ∀ a, ff p a * p a ^ 2 = ∑ b, sg a b * p b ^ 2 * p a ^ 2 := fun a => by
    unfold ff
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => h a]
  refine anti_sum fun a b => ?_
  rw [sg_anti a b]
  ring

lemma sum_ff (p : Fin d → ℝ) : ∑ a, ff p a = -∑ b, ss b * p b ^ 2 := by
  unfold ff ss
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sg_anti b a]
  ring

/-! ### Averages of quadratic forms -/

lemma int_const (c : ℝ) : ∫ _O : OGrp d, c ∂haarO d = c := by simp

lemma integral_one_le {f : OGrp d → ℝ} (hf : Continuous f) {c : ℝ} (h : ∀ O, f O ≤ c) :
    ∫ O, f O ∂haarO d ≤ c := by
  have h1 := integral_mono (int_cont hf) (integrable_const c) h
  have h2 : ∫ _O : OGrp d, c ∂haarO d = c := by simp
  exact h1.trans h2.le

lemma card_single (i : Fin d) : ((({i} : Finset (Fin d))ᶜ).card : ℝ) = d - 1 := by
  have h := Finset.card_add_card_compl ({i} : Finset (Fin d))
  rw [Finset.card_singleton, Fintype.card_fin] at h
  have h2 : (1 : ℝ) + (({i} : Finset (Fin d))ᶜ).card = d := by exact_mod_cast h
  linarith

lemma sum_compl_single (i : Fin d) (f : Fin d → ℝ) :
    ∑ l ∈ ({i} : Finset (Fin d))ᶜ, f l = ∑ l, f l - f i := by
  have h := Finset.sum_add_sum_compl ({i} : Finset (Fin d)) f
  rw [Finset.sum_singleton] at h
  linarith

/-- First moment in a second row, given one row. -/
lemma one_row {i j : Fin d} (hij : j ≠ i) {Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ}
    (hc : ∀ a b, Continuous fun O => Φ O a b) (hJ : DepOn {i} Φ) :
    ((d : ℝ) - 1) * ∫ O, cj Φ O j j ∂haarO d = ∫ O, ((Φ O).trace - cj Φ O i i) ∂haarO d := by
  have hj : j ∈ ({i} : Finset (Fin d))ᶜ := by
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact hij
  have h := exch_first (exch_cj hJ) (fun k => continuous_cj hc k k) hj
  rw [card_single] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun O => ?_)
  change ∑ l ∈ ({i} : Finset (Fin d))ᶜ, cj Φ O l l = _
  rw [sum_compl_single i fun l => cj Φ O l l, sum_cj]

lemma cj_vv (v : OGrp d → Fin d → ℝ) (O : OGrp d) (k : Fin d) :
    cj (fun O => vecMulVec (v O) (v O)) O k k = (∑ b, v O b * rr O k b) ^ 2 := by
  rw [cj_rr, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.vecMulVec_apply]
  ring

lemma trace_vv (v : Fin d → ℝ) : (vecMulVec v v).trace = ∑ b, v b ^ 2 := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, Matrix.vecMulVec_apply, sq]

/-- A linear form in a second row, with coefficients that depend on the first. -/
theorem linear_two {i j : Fin d} (hij : j ≠ i) {v : OGrp d → Fin d → ℝ}
    (hc : ∀ a, Continuous fun O => v O a) (hv : ∀ O O' : OGrp d, rr O i = rr O' i → v O = v O') :
    ((d : ℝ) - 1) * ∫ O, (∑ b, v O b * rr O j b) ^ 2 ∂haarO d ≤ ∫ O, ∑ b, v O b ^ 2 ∂haarO d := by
  have hcΦ : ∀ a b, Continuous fun O => (vecMulVec (v O) (v O)) a b := fun a b => by
    simp only [Matrix.vecMulVec_apply]
    exact (hc a).mul (hc b)
  have h := one_row hij (Φ := fun O => vecMulVec (v O) (v O)) hcΦ fun O O' h => by
    change vecMulVec (v O) (v O) = vecMulVec (v O') (v O')
    rw [hv O O' (rr_dep h (Finset.mem_singleton_self i))]
  simp only [cj_vv, trace_vv] at h
  rw [h]
  have c1 : Continuous fun O => ∑ b, v O b ^ 2 := continuous_finsetSum _ fun b _ => (hc b).pow 2
  have c2 : Continuous fun O => (∑ b, v O b * rr O i b) ^ 2 :=
    (continuous_finsetSum _ fun b _ => (hc b).mul (cont_rr i b)).pow 2
  exact integral_mono (int_cont (c1.sub c2)) (int_cont c1) fun O =>
    sub_le_self _ (sq_nonneg _)

lemma cj_dg (g : OGrp d → Fin d → ℝ) (O : OGrp d) (k : Fin d) :
    cj (fun O => Matrix.diagonal (g O)) O k k = ∑ a, g O a * rr O k a ^ 2 := by
  rw [cj_diag]
  exact Finset.sum_congr rfl fun a _ => by rw [sq]

/-- `E (∑ e_a q_a²)²` for fixed `e`. -/
lemma diag_const (e : Fin d → ℝ) (k : Fin d) :
    (d : ℝ) * (d + 2) * ∫ O : OGrp d, (∑ a, e a * rr O k a ^ 2) ^ 2 ∂haarO d =
      2 * ∑ a, e a ^ 2 + (∑ a, e a) ^ 2 := by
  have h := haar_quad_two (∅ : Finset (Fin d)) (Finset.notMem_empty k)
    (Φ := fun _ => Matrix.diagonal e) (fun _ _ => continuous_const)
    (fun _ => Matrix.diagonal_transpose e) (fun _ _ _ => rfl)
  have h1 : ∀ O : OGrp d, cj (fun _ => Matrix.diagonal e) O k k = ∑ a, e a * rr O k a ^ 2 :=
    fun O => cj_dg (fun _ => e) O k
  simp only [h1, Finset.compl_empty, sum_sq_cj, sum_cj, sum_sq_diag, Matrix.trace_diagonal,
    Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  exact int_const _

/-- `d (d + 2) E ∑ f_a² = 2 d (d - 1) + d (d² - 1) / 3`. -/
lemma ff_sum (i : Fin d) : (d : ℝ) * (d + 2) * ∫ O : OGrp d, ∑ a, ff (rr O i) a ^ 2 ∂haarO d =
    2 * d * (d - 1) + d * ((d : ℝ) ^ 2 - 1) / 3 := by
  have hi : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun O : OGrp d => ff (rr O i) a ^ 2) (haarO d) := fun a _ =>
    int_cont ((cont_ff i a).pow 2)
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  have h : ∀ a, (d : ℝ) * (d + 2) * ∫ O : OGrp d, ff (rr O i) a ^ 2 ∂haarO d =
      2 * ((d : ℝ) - 1) + ss a ^ 2 := by
    intro a
    have h1 := diag_const (sg a) i
    rw [sum_sg_sq] at h1
    exact h1
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, sum_ss_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `E (∑ f_a)² ≤ 2 d`. -/
lemma ff_tr (i : Fin d) : ∫ O : OGrp d, (∑ a, ff (rr O i) a) ^ 2 ∂haarO d ≤ 2 * d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 i.pos
  have h := diag_const ss i
  rw [sum_ss, sum_ss_sq] at h
  have e : ∀ O : OGrp d, (∑ a, ff (rr O i) a) ^ 2 = (∑ a, ss a * rr O i a ^ 2) ^ 2 := fun O => by
    rw [sum_ff, neg_sq]
  simp only [e]
  set X := ∫ O : OGrp d, (∑ a, ss a * rr O i a ^ 2) ^ 2 ∂haarO d
  have h1 : (d : ℝ) * (d + 2) * X ≤ d * (d + 2) * (2 * d) := by
    rw [h]
    nlinarith [mul_pos hd hd, mul_pos (mul_pos hd hd) hd]
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- `M = E ∑ q_a² f_a²` is close to `1/3`. -/
lemma M_bound {i j : Fin d} (hij : j ≠ i) (hd : 4 ≤ d) :
    ((d : ℝ) - 1) * |∫ O : OGrp d, ∑ a, ff (rr O i) a ^ 2 * rr O j a ^ 2 ∂haarO d - 1 / 3| ≤ 3 := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h := one_row hij (Φ := fun O => Matrix.diagonal fun a => ff (rr O i) a ^ 2)
    (continuous_diag fun a => (cont_ff i a).pow 2) fun O O' h => by
      change Matrix.diagonal (fun a => ff (rr O i) a ^ 2) =
        Matrix.diagonal fun a => ff (rr O' i) a ^ 2
      rw [rr_dep h (Finset.mem_singleton_self i)]
  have h1 : ∀ (O : OGrp d) (k : Fin d), cj (fun O => Matrix.diagonal fun a => ff (rr O i) a ^ 2)
      O k k = ∑ a, ff (rr O i) a ^ 2 * rr O k a ^ 2 := fun O k =>
    cj_dg (fun O a => ff (rr O i) a ^ 2) O k
  simp only [h1, Matrix.trace_diagonal] at h
  have c1 : Continuous fun O : OGrp d => ∑ a, ff (rr O i) a ^ 2 :=
    continuous_finsetSum _ fun a _ => (cont_ff i a).pow 2
  have c2 : Continuous fun O : OGrp d => ∑ a, ff (rr O i) a ^ 2 * rr O i a ^ 2 :=
    continuous_finsetSum _ fun a _ => ((cont_ff i a).pow 2).mul ((cont_rr i a).pow 2)
  rw [integral_sub (int_cont c1) (int_cont c2)] at h
  have hP0 : 0 ≤ ∫ O : OGrp d, ∑ a, ff (rr O i) a ^ 2 * rr O i a ^ 2 ∂haarO d :=
    integral_nonneg fun O => Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hP1 : ∫ O : OGrp d, ∑ a, ff (rr O i) a ^ 2 * rr O i a ^ 2 ∂haarO d ≤ 1 :=
    integral_one_le c2 fun O => by
      rw [← rr_unit O i]
      exact Finset.sum_le_sum fun a _ =>
        mul_le_of_le_one_left (sq_nonneg _) (ff_sq_le (rr_unit O i) a)
  have hS := ff_sum i
  set M := ∫ O : OGrp d, ∑ a, ff (rr O i) a ^ 2 * rr O j a ^ 2 ∂haarO d
  set P := ∫ O : OGrp d, ∑ a, ff (rr O i) a ^ 2 * rr O i a ^ 2 ∂haarO d
  set S := ∫ O : OGrp d, ∑ a, ff (rr O i) a ^ 2 ∂haarO d
  have hy : (d : ℝ) * ((d + 2) * (S - (d - 1) / 3)) = d * ((d - 1) * (5 / 3)) := by
    linear_combination hS
  have hy2 : ((d : ℝ) + 2) * (S - (d - 1) / 3) = (d - 1) * (5 / 3) :=
    mul_left_cancel₀ (ne_of_gt (by linarith : (0 : ℝ) < d)) hy
  have hy0 : 0 ≤ S - (d - 1) / 3 := by
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hy1 : S - (d - 1) / 3 ≤ 5 / 3 := by
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have e2 : ((d : ℝ) - 1) * |M - 1 / 3| = |((d : ℝ) - 1) * (M - 1 / 3)| := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < d - 1)]
  have e : ((d : ℝ) - 1) * (M - 1 / 3) = (S - (d - 1) / 3) - P := by
    linear_combination h
  rw [e2, e]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The off-diagonal entry `∑ f_a q_a²`. -/
lemma off_bound {i j : Fin d} (hij : j ≠ i) :
    ((d : ℝ) - 1) * (d + 1) * ∫ O : OGrp d, (∑ a, ff (rr O i) a * rr O j a ^ 2) ^ 2 ∂haarO d ≤
      4 * d := by
  let Φ : OGrp d → Matrix (Fin d) (Fin d) ℝ := fun O => Matrix.diagonal (ff (rr O i))
  have hc : ∀ a b, Continuous fun O => Φ O a b := continuous_diag fun a => cont_ff i a
  have hj : j ∉ ({i} : Finset (Fin d)) := by
    rw [Finset.mem_singleton]
    exact hij
  have h := haar_quad_two {i} hj hc (fun O => Matrix.diagonal_transpose _) fun O O' h => by
    change Matrix.diagonal (ff (rr O i)) = Matrix.diagonal (ff (rr O' i))
    rw [rr_dep h (Finset.mem_singleton_self i)]
  have h1 : ∀ (O : OGrp d) (k : Fin d), cj Φ O k k = ∑ a, ff (rr O i) a * rr O k a ^ 2 :=
    fun O k => cj_dg (fun O => ff (rr O i)) O k
  have h2 : ∀ O : OGrp d, ∑ l ∈ ({i} : Finset (Fin d))ᶜ, cj Φ O l l = ∑ a, ff (rr O i) a := by
    intro O
    rw [sum_compl_single i fun l => cj Φ O l l, sum_cj, h1, sum_sq_ff, sub_zero]
    exact Matrix.trace_diagonal _
  simp only [h2] at h
  have hN : ∀ O : OGrp d, ∑ l ∈ ({i} : Finset (Fin d))ᶜ, ∑ m ∈ ({i} : Finset (Fin d))ᶜ,
      cj Φ O l m ^ 2 ≤ d := by
    intro O
    refine (sum_sq_cj_le Φ O _).trans ?_
    have h3 : ∑ a, ∑ b, Φ O a b ^ 2 = ∑ a, ff (rr O i) a ^ 2 := sum_sq_diag _
    rw [h3]
    refine (Finset.sum_le_sum fun a _ => ff_sq_le (rr_unit O i) a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have c1 : Continuous fun O => ∑ l ∈ ({i} : Finset (Fin d))ᶜ, ∑ m ∈ ({i} : Finset (Fin d))ᶜ,
      cj Φ O l m ^ 2 := continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun m _ =>
    (continuous_cj hc l m).pow 2
  have c2 : Continuous fun O : OGrp d => (∑ a, ff (rr O i) a) ^ 2 :=
    (continuous_finsetSum _ fun a _ => cont_ff i a).pow 2
  have i1 : Integrable (fun O => 2 * ∑ l ∈ ({i} : Finset (Fin d))ᶜ,
      ∑ m ∈ ({i} : Finset (Fin d))ᶜ, cj Φ O l m ^ 2) (haarO d) := (int_cont c1).const_mul 2
  rw [integral_add i1 (int_cont c2), integral_const_mul, card_single] at h
  have h4 := integral_one_le c1 hN
  have h5 := ff_tr i
  simp only [h1] at h
  have e : ((d : ℝ) - 1) * (d - 1 + 2) = (d - 1) * (d + 1) := by ring
  rw [e] at h
  rw [h]
  linarith

/-! ### The centred coefficients -/

/-- `h_a = f_a - mean_b s_ab`. -/
noncomputable def hh (p : Fin d → ℝ) (a : Fin d) : ℝ := ff p a - ss a / d

lemma cont_hh (i a : Fin d) : Continuous fun O : OGrp d => hh (rr O i) a :=
  (cont_ff i a).sub continuous_const

/-- `E h_a⁴ ≤ 480 / d²`. -/
lemma hh_four (i a : Fin d) :
    (d : ℝ) ^ 2 * ∫ O : OGrp d, hh (rr O i) a ^ 4 ∂haarO d ≤ 480 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 i.pos
  have hdn := hd.ne'
  set s : ℝ := (√(d : ℝ))⁻¹ with hs
  have hs2 : s ^ 2 * d = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hd.le]
    exact inv_mul_cancel₀ hd.ne'
  set c : ℝ := ss a / d with hc
  have hcd : c * d = ss a := by
    rw [hc]
    field_simp
  let e : Fin d → ℝ := fun b => s * (sg a b - c)
  have hsum : ∑ b, e b = 0 := by
    change ∑ b, s * (sg a b - c) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm (d : ℝ) c, hcd]
    change s * (ss a - ss a) = 0
    rw [sub_self, mul_zero]
  have hsq : ∑ b, e b ^ 2 ≤ 1 := by
    have h1 : ∀ b, e b ^ 2 = s ^ 2 * (sg a b ^ 2 - 2 * c * sg a b + c ^ 2) := fun b => by
      change (s * (sg a b - c)) ^ 2 = _
      ring
    have h2 : ∑ b, sg a b = ss a := rfl
    rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sg_sq, h2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hcd]
    have h3 : s ^ 2 * ((d : ℝ) - 1 - 2 * c * (c * d) + d * c ^ 2) ≤ s ^ 2 * d :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hd.le (sq_nonneg c)]) (sq_nonneg s)
    rw [hs2] at h3
    exact h3
  have hv : ∀ O : OGrp d, ((O : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal e *
      (O : Matrix (Fin d) (Fin d) ℝ)ᵀ) i i = s * hh (rr O i) a := by
    intro O
    refine (cj_dg (fun _ => e) O i).trans ?_
    change ∑ b, e b * rr O i b ^ 2 = _
    have h1 : ∀ b, e b * rr O i b ^ 2 = s * (sg a b * rr O i b ^ 2) - s * c * rr O i b ^ 2 :=
      fun b => by
        change s * (sg a b - c) * _ = _
        ring
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, rr_unit]
    change s * ff (rr O i) a - s * c * 1 = s * (ff (rr O i) a - c)
    ring
  have h := haar_quad (∅ : Finset (Fin d)) (k := i) (t := 0) (Finset.notMem_empty i)
    (Φ := fun _ => Matrix.diagonal e) (fun _ _ => continuous_const)
    (fun _ => Matrix.diagonal_transpose e) (fun _ _ _ => rfl)
    (fun _ => by
      change ∑ a, ∑ b, (Matrix.diagonal e : Matrix (Fin d) (Fin d) ℝ) a b ^ 2 ≤ 1
      rw [sum_sq_diag]
      exact hsq)
    (fun O => by
      have h1 : ∑ l, cj (fun _ => Matrix.diagonal e) O l l = 0 := by
        rw [sum_cj]
        exact (Matrix.trace_diagonal e).trans hsum
      rw [Finset.compl_empty]
      change |∑ l, cj (fun _ => Matrix.diagonal e) O l l| ≤ 0
      rw [h1, abs_zero])
  simp only [hv, mul_pow, integral_const_mul, Finset.compl_empty, Finset.card_univ,
    Fintype.card_fin] at h
  set X := ∫ O : OGrp d, hh (rr O i) a ^ 4 ∂haarO d
  have e1 : (d : ℝ) ^ 4 * (s ^ 4 * X) = (d : ℝ) ^ 2 * X := by
    calc (d : ℝ) ^ 4 * (s ^ 4 * X) = (s ^ 2 * d) ^ 2 * ((d : ℝ) ^ 2 * X) := by ring
      _ = _ := by rw [hs2]; ring
  rw [e1] at h
  refine h.trans ?_
  norm_num

/-- `y_ij = ∑ p_a h_a q_a`. -/
noncomputable def yh (i j : Fin d) (O : OGrp d) : ℝ :=
  ∑ a, rr O i a * hh (rr O i) a * rr O j a

lemma cont_yh (i j : Fin d) : Continuous (yh i j) :=
  continuous_finsetSum _ fun a _ => ((cont_rr i a).mul (cont_hh i a)).mul (cont_rr j a)

/-- `E y_ij² ≤ 363 / (d (d - 1))`. -/
lemma yh_two {i j : Fin d} (hij : j ≠ i) :
    (d : ℝ) * (((d : ℝ) - 1) * ∫ O, yh i j O ^ 2 ∂haarO d) ≤ 363 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 i.pos
  have cv : ∀ a, Continuous fun O : OGrp d => rr O i a * hh (rr O i) a := fun a =>
    (cont_rr i a).mul (cont_hh i a)
  have h := linear_two hij (v := fun O a => rr O i a * hh (rr O i) a) cv fun O O' h => by
    change (fun a => rr O i a * hh (rr O i) a) = fun a => rr O' i a * hh (rr O' i) a
    rw [h]
  have i1 : Integrable (fun O : OGrp d => ∑ a, rr O i a ^ 4) (haarO d) :=
    int_cont (continuous_finsetSum _ fun a _ => (cont_rr i a).pow 4)
  have c2 : Continuous fun O : OGrp d => ∑ a, hh (rr O i) a ^ 4 :=
    continuous_finsetSum _ fun a _ => (cont_hh i a).pow 4
  have j1 : Integrable (fun O : OGrp d => 1 / 2 * ∑ a, rr O i a ^ 4) (haarO d) :=
    i1.const_mul _
  have j2 : Integrable (fun O : OGrp d => 1 / 2 * ∑ a, hh (rr O i) a ^ 4) (haarO d) :=
    (int_cont c2).const_mul _
  have h1 : ∫ O : OGrp d, ∑ a, (rr O i a * hh (rr O i) a) ^ 2 ∂haarO d ≤
      ∫ O : OGrp d, (1 / 2 * ∑ a, rr O i a ^ 4 + 1 / 2 * ∑ a, hh (rr O i) a ^ 4) ∂haarO d := by
    refine integral_mono (int_cont (continuous_finsetSum _ fun a _ => (cv a).pow 2))
      (j1.add j2) fun O => ?_
    change ∑ a, (rr O i a * hh (rr O i) a) ^ 2 ≤ 1 / 2 * _ + 1 / 2 * _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    nlinarith [sq_nonneg (rr O i a ^ 2 - hh (rr O i) a ^ 2)]
  rw [integral_add j1 j2, integral_const_mul,
    integral_const_mul] at h1
  have h2 : (d : ℝ) * ∫ O : OGrp d, ∑ a, rr O i a ^ 4 ∂haarO d ≤ 245 := four_one i.pos i
  have h3 : (d : ℝ) * ∫ O : OGrp d, ∑ a, hh (rr O i) a ^ 4 ∂haarO d ≤ 480 := by
    have hi : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun O : OGrp d => hh (rr O i) a ^ 4) (haarO d) := fun a _ =>
      int_cont ((cont_hh i a).pow 4)
    rw [integral_finsetSum _ hi]
    have h4 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin d))) => hh_four i a
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h4
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h4) hd
    ring
  have h5 := mul_le_mul_of_nonneg_left (h.trans h1) hd.le
  have e : ∀ O : OGrp d, (∑ b, rr O i b * hh (rr O i) b * rr O j b) ^ 2 = yh i j O ^ 2 :=
    fun O => rfl
  simp only [e] at h5
  rw [mul_add] at h5
  linarith

/-- `E (∑ p_a f_a q_a)² ≤ 1 / (d - 1)`. -/
lemma lin_ff {i j : Fin d} (hij : j ≠ i) : ((d : ℝ) - 1) *
    ∫ O : OGrp d, (∑ a, rr O i a * ff (rr O i) a * rr O j a) ^ 2 ∂haarO d ≤ 1 := by
  have cv : ∀ a, Continuous fun O : OGrp d => rr O i a * ff (rr O i) a := fun a =>
    (cont_rr i a).mul (cont_ff i a)
  have h := linear_two hij (v := fun O a => rr O i a * ff (rr O i) a) cv fun O O' h => by
    change (fun a => rr O i a * ff (rr O i) a) = fun a => rr O' i a * ff (rr O' i) a
    rw [h]
  refine h.trans (integral_one_le (continuous_finsetSum _ fun a _ => (cv a).pow 2) fun O => ?_)
  rw [← rr_unit O i]
  refine Finset.sum_le_sum fun a _ => ?_
  change (rr O i a * ff (rr O i) a) ^ 2 ≤ rr O i a ^ 2
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (ff_sq_le (rr_unit O i) a)

/-- `E ∑ p_a² r_a² ≤ 1 / (d - 1)`. -/
lemma lin_gr {i j : Fin d} (hij : j ≠ i) : ((d : ℝ) - 1) *
    ∫ O : OGrp d, ∑ a, (rr O i a * gr (rr O i) (rr O j) a) ^ 2 ∂haarO d ≤ 1 := by
  have hi : ∀ a ∈ (Finset.univ : Finset (Fin d)), Integrable
      (fun O : OGrp d => (rr O i a * gr (rr O i) (rr O j) a) ^ 2) (haarO d) := fun a _ =>
    int_cont (((cont_rr i a).mul (cont_gr i j a)).pow 2)
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  have cv : ∀ a b, Continuous fun O : OGrp d => rr O i a * (sg a b * rr O i b) := fun a b =>
    (cont_rr i a).mul (continuous_const.mul (cont_rr i b))
  have h : ∀ a, ((d : ℝ) - 1) * ∫ O : OGrp d, (rr O i a * gr (rr O i) (rr O j) a) ^ 2 ∂haarO d ≤
      ∫ O : OGrp d, ∑ b, (rr O i a * (sg a b * rr O i b)) ^ 2 ∂haarO d := by
    intro a
    have h1 := linear_two hij (v := fun O b => rr O i a * (sg a b * rr O i b)) (cv a)
      fun O O' h => by
        change (fun b => rr O i a * (sg a b * rr O i b)) =
          fun b => rr O' i a * (sg a b * rr O' i b)
        rw [h]
    have e : ∀ O : OGrp d, ∑ b, rr O i a * (sg a b * rr O i b) * rr O j b =
        rr O i a * gr (rr O i) (rr O j) a := fun O => by
      unfold gr
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [e] at h1
    exact h1
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  have cs : ∀ a, Continuous fun O : OGrp d => ∑ b, (rr O i a * (sg a b * rr O i b)) ^ 2 :=
    fun a => continuous_finsetSum _ fun b _ => (cv a b).pow 2
  rw [← integral_finsetSum _ fun a _ => int_cont (cs a)]
  refine integral_one_le (continuous_finsetSum _ fun a _ => cs a) fun O => ?_
  rw [← rr_unit O i]
  refine Finset.sum_le_sum fun a _ => ?_
  have h2 : ∑ b, (rr O i a * (sg a b * rr O i b)) ^ 2 ≤ ∑ b, rr O i a ^ 2 * rr O i b ^ 2 := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (sg_sq_le a b))
      (sq_nonneg _)
  rw [← Finset.mul_sum, rr_unit, mul_one] at h2
  exact h2

end B301Sharp

#print axioms B301Sharp.M_bound
#print axioms B301Sharp.off_bound
#print axioms B301Sharp.yh_two
#print axioms B301Sharp.lin_gr
