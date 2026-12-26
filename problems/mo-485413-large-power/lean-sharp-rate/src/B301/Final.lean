/- B3-01, final assembly: from the probability output to the registry statement. -/
import B301.Deterministic
import B301.ProbMoments

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace B301

open OMA.S_mo_485413_large_power

/-! ## 1. Bounds for `sesq W` from the eigenvalues -/

section Forms

variable {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}

lemma fin_sesq_norm (hW : W.PosDef) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ i, hW.isHermitian.eigenvalues i ≤ w) (u v : Fin d → ℂ) :
    ‖sesq W u v‖ ≤ w / 2 * (nsq u + nsq v) := by
  obtain ⟨P, -, hP, hWP⟩ := det_diagonalize hW.isHermitian
  have h1 := det_sesq_conj P (Matrix.diagonal hW.isHermitian.eigenvalues) u v
  rw [← hWP, det_sesq_diagonal] at h1
  have hu := det_nsq_co hP u
  have hv := det_nsq_co hP v
  rw [h1, ← hu, ← hv]
  refine (norm_sum_le _ _).trans ?_
  unfold nsq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hW.eigenvalues_pos i)]
  have ha := norm_nonneg (detCo P u i)
  have hb := norm_nonneg (detCo P v i)
  have h2 := mul_le_mul_of_nonneg_right (hw i) (mul_nonneg ha hb)
  have h3 := mul_nonneg hw0 (sq_nonneg (‖detCo P u i‖ - ‖detCo P v i‖))
  nlinarith only [h2, h3]

lemma fin_sesq_lower (hW : W.PosDef) {l : ℝ}
    (hl : ∀ i, l ≤ hW.isHermitian.eigenvalues i) (y : Fin d → ℂ) :
    l * nsq y ≤ (sesq W y y).re := by
  obtain ⟨P, -, hP, hWP⟩ := det_diagonalize hW.isHermitian
  have h1 := det_sesq_conj P (Matrix.diagonal hW.isHermitian.eigenvalues) y y
  rw [← hWP, det_sesq_diagonal_self] at h1
  have hy := det_nsq_co hP y
  rw [h1, Complex.ofReal_re, ← hy]
  unfold nsq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)

lemma fin_sesq_real (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) :
    sesq M (fun i => (c i : ℂ)) (fun i => (c i : ℂ)) = ((c ⬝ᵥ (M *ᵥ c) : ℝ) : ℂ) := by
  unfold sesq
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [det_cx_mulVec_ofReal]
  have h : star ((c i : ℝ) : ℂ) = ((c i : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [Pi.star_apply, h]

lemma fin_nsq_real (c : Fin d → ℝ) : nsq (fun i => (c i : ℂ)) = c ⬝ᵥ c := by
  unfold nsq
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

/-! ## 2. The strictly triangular part costs only a logarithm -/

/-- Strictly lower triangular part of `y* W y` over the index window `[a, a + n)`. -/
noncomputable def finTr (W : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℂ) (a n : ℕ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if a ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) ∧ (i : ℕ) < a + n
      then star (y i) * ((W i j : ℂ) * y j) else 0

/-- Restriction of `y` to the window `[a, a + n)`. -/
noncomputable def finRe (y : Fin d → ℂ) (a n : ℕ) : Fin d → ℂ :=
  fun i => if a ≤ (i : ℕ) ∧ (i : ℕ) < a + n then y i else 0

lemma finTr_split (y : Fin d → ℂ) (a n : ℕ) :
    finTr W y a (n + n) = finTr W y a n + finTr W y (a + n) n +
      sesq W (finRe y (a + n) n) (finRe y a n) := by
  rw [det_sesq_eq]
  unfold finTr finRe
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp

lemma finRe_nsq (y : Fin d → ℂ) (a n : ℕ) :
    nsq (finRe y a (n + n)) = nsq (finRe y a n) + nsq (finRe y (a + n) n) := by
  unfold nsq finRe
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp

lemma finTr_bound (hW : W.PosDef) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ i, hW.isHermitian.eigenvalues i ≤ w) (y : Fin d → ℂ) :
    ∀ p a : ℕ, ‖finTr W y a (2 ^ p)‖ ≤ p * (w / 2) * nsq (finRe y a (2 ^ p)) := by
  intro p
  induction p with
  | zero =>
    intro a
    have h : finTr W y a (2 ^ 0) = 0 := by
      unfold finTr
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      rw [pow_zero]
      omega
    rw [h, norm_zero]
    simp
  | succ p ih =>
    intro a
    have h2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
    rw [h2, finTr_split, finRe_nsq]
    have h3 := fin_sesq_norm hW hw0 hw (finRe y (a + 2 ^ p) (2 ^ p)) (finRe y a (2 ^ p))
    have h4 := ih a
    have h5 := ih (a + 2 ^ p)
    refine (norm_add₃_le).trans ((add_le_add (add_le_add h4 h5) h3).trans (le_of_eq ?_))
    push_cast
    ring

lemma fin_log_bound {d : ℕ} (hd : 0 < d) :
    ((Nat.log 2 d + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log d) := by
  have h1 : (2 : ℝ) ^ Nat.log 2 d ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have h2 : (Nat.log 2 d : ℝ) * Real.log 2 ≤ Real.log d := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : (Nat.log 2 d : ℝ) * (1 / 2) ≤ (Nat.log 2 d : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  push_cast
  linarith

lemma fin_low_split (y : Fin d → ℂ) (n : ℕ) (hn : d ≤ n) :
    sesq (low W) y y =
      finTr W y 0 n + ((∑ i, W i i * ‖y i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← det_sesq_diagonal_self, det_sesq_eq, det_sesq_eq]
  unfold finTr
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi := i.isLt
  rw [det_low_apply]
  rcases lt_trichotomy i j with h | h | h
  · have h' : (i : ℕ) < j := h
    rw [if_neg (not_le.2 h), if_neg (by omega), Matrix.diagonal_apply_ne _ h.ne]
    simp
  · subst h
    rw [if_pos le_rfl, if_neg (by omega), Matrix.diagonal_apply_eq, zero_add]
  · have h' : (j : ℕ) < i := h
    rw [if_pos h.le, if_pos (by omega), Matrix.diagonal_apply_ne _ h.ne']
    simp

/-- `|y* K y| ≤ (1 + log d) w |y|²`. -/
lemma fin_skew_bound (hd : 0 < d) (hW : W.PosDef) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ i, hW.isHermitian.eigenvalues i ≤ w) (y : Fin d → ℂ) :
    ‖sesq (skewK W) y y‖ ≤ (1 + Real.log d) * w * nsq y := by
  set p := Nat.log 2 d + 1 with hp
  have hdp : d ≤ 2 ^ p := (Nat.lt_pow_succ_log_self (by norm_num) d).le
  have hT := finTr_bound hW hw0 hw y p 0
  have hre : finRe y 0 (2 ^ p) = y := by
    funext i
    have hi := i.isLt
    unfold finRe
    rw [if_pos (by omega)]
  rw [hre] at hT
  have hK : sesq (skewK W) y y =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * (finTr W y 0 (2 ^ p) - star (finTr W y 0 (2 ^ p))) := by
    have hstar : ∀ t : ℝ, star ((t : ℝ) : ℂ) = ((t : ℝ) : ℂ) := fun t => Complex.conj_ofReal t
    unfold skewK
    rw [det_sesq_smul_mat, det_sesq_sub_mat, ← det_sesq_star, fin_low_split y (2 ^ p) hdp,
      star_add, hstar]
    ring
  have hlog := fin_log_bound hd
  rw [← hp] at hlog
  rw [hK, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h1 := norm_sub_le (finTr W y 0 (2 ^ p)) (star (finTr W y 0 (2 ^ p)))
  rw [norm_star] at h1
  have h2 : (p : ℝ) * (w / 2) * nsq y ≤ 2 * (1 + Real.log d) * (w / 2) * nsq y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (by linarith)) (det_nsq_nonneg y)
  linarith

end Forms

/-! ## 3. The matrix `W = M / d` of a column family -/

/-- `W = XᵀX / d`. -/
noncomputable def finW {d : ℕ} (x : Cols d) : Matrix (Fin d) (Fin d) ℝ := (d : ℝ)⁻¹ • gramM x

lemma finW_posDef {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x) :
    (finW x).PosDef :=
  (Matrix.posDef_gram_of_linearIndependent hx).smul (inv_pos.mpr (Nat.cast_pos.mpr hd))

/-- Quadratic form of `W`. -/
lemma finW_quad {d : ℕ} (hd : 0 < d) (x : Cols d) (c : Fin d → ℝ) :
    ‖∑ j, c j • x j‖ ^ 2 = d * (c ⬝ᵥ (finW x *ᵥ c)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [pg_norm_comb_sq]
  unfold finW
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ hd']

lemma fin_le_lamMax {d : ℕ} (x : Cols d) {c : E d} (hc : ‖c‖ = 1) :
    ‖∑ j, c j • x j‖ ^ 2 ≤ lamMax x := by
  have hcont : Continuous fun c : E d => ‖∑ j, c j • x j‖ ^ 2 := by fun_prop
  exact le_csSup ((isCompact_sphere (0 : E d) 1).image hcont).bddAbove
    ⟨c, mem_sphere_zero_iff_norm.mpr hc, rfl⟩

section Eigen

variable {d : ℕ} {x : Cols d}

/-- Unit eigenvectors of `W`. -/
lemma fin_eigen (hW : (finW x).PosDef) (i : Fin d) :
    ‖hW.isHermitian.eigenvectorBasis i‖ = 1 ∧
      finW x *ᵥ (fun j => hW.isHermitian.eigenvectorBasis i j) =
        hW.isHermitian.eigenvalues i • fun j => hW.isHermitian.eigenvectorBasis i j :=
  ⟨hW.isHermitian.eigenvectorBasis.orthonormal.1 i,
    hW.isHermitian.mulVec_eigenvectorBasis i⟩

lemma fin_dot_eq_inner (a b : E d) : (fun j => a j) ⬝ᵥ (fun j => b j) = ⟪a, b⟫ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma fin_eigen_quad (hd : 0 < d) (hW : (finW x).PosDef) (i : Fin d) :
    ‖∑ j, hW.isHermitian.eigenvectorBasis i j • x j‖ ^ 2 =
      d * hW.isHermitian.eigenvalues i := by
  obtain ⟨h1, h2⟩ := fin_eigen hW i
  have h := finW_quad hd x (fun j => hW.isHermitian.eigenvectorBasis i j)
  rw [h2, dotProduct_smul, smul_eq_mul, fin_dot_eq_inner, real_inner_self_eq_norm_sq, h1] at h
  rw [h]
  ring

lemma fin_eig_le (hd : 0 < d) (hW : (finW x).PosDef) (i : Fin d) :
    hW.isHermitian.eigenvalues i ≤ lamMax x / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hd', mul_comm, ← fin_eigen_quad hd hW i]
  exact fin_le_lamMax x (fin_eigen hW i).1

lemma fin_le_eig (hd : 0 < d) (hW : (finW x).PosDef) (i : Fin d) :
    lamMin x / d ≤ hW.isHermitian.eigenvalues i := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hd', mul_comm, ← fin_eigen_quad hd hW i]
  have h := pg_lamMin_le x (hW.isHermitian.eigenvectorBasis i)
  rwa [(fin_eigen hW i).1, one_pow, mul_one] at h

/-- The smallest eigenvalue of `W` is `lamMin / d`. -/
lemma fin_exists_min (hd : 0 < d) (hW : (finW x).PosDef) :
    ∃ i₀, hW.isHermitian.eigenvalues i₀ = lamMin x / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min hW.isHermitian.eigenvalues
  refine ⟨i₀, le_antisymm ?_ (fin_le_eig hd hW i₀)⟩
  rw [le_div_iff₀ hd']
  haveI : Nontrivial (E d) := by
    haveI := Fin.pos_iff_nonempty.mp hd
    infer_instance
  refine le_csInf (((NormedSpace.sphere_nonempty (x := (0 : E d))).mpr zero_le_one).image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  have hc1 : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  have h := fin_sesq_lower hW hi₀ (fun i => ((c i : ℝ) : ℂ))
  rw [fin_sesq_real, Complex.ofReal_re, fin_nsq_real, fin_dot_eq_inner,
    real_inner_self_eq_norm_sq, hc1] at h
  have h2 := finW_quad hd x (fun j => c j)
  change _ ≤ ‖∑ j, c j • x j‖ ^ 2
  rw [h2]
  nlinarith only [h, hd']

/-- `⟨x_k, Σ c_j x_j⟩ = d (W c)_k`. -/
lemma fin_inner_comb (hd : 0 < d) (c : Fin d → ℝ) (k : Fin d) :
    ⟪x k, ∑ j, c j • x j⟫ = d * (finW x *ᵥ c) k := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold finW
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hd', inner_sum]
  exact Finset.sum_congr rfl fun j _ => (real_inner_smul_right _ _ _).trans (mul_comm _ _)

/-- `lamMin |u|² ≤ Σ ⟨x_j, u⟩²`: the smallest eigenvalue of `X Xᵀ` is that of `Xᵀ X`. -/
lemma fin_dual_lower (hx : LinearIndependent ℝ x) (u : E d) :
    lamMin x * ‖u‖ ^ 2 ≤ ∑ j, ⟪x j, u⟫ ^ 2 := by
  have hspan : Submodule.span ℝ (Set.range x) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by simp)
  have hu : u ∈ Submodule.span ℝ (Set.range x) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have h1 : ‖u‖ ^ 2 = ∑ j, c j * ⟪x j, u⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← hc]
    rw [sum_inner, hc]
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun j => ⟪x j, u⟫)
  rw [← h1] at h2
  have h3 := pg_lam_quad x c
  rw [← pg_norm_comb_sq, hc] at h3
  have h4 : c ⬝ᵥ c = ∑ j, c j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [h4] at h3
  have h5 : 0 ≤ ∑ j, ⟪x j, u⟫ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 := pg_lamMin_nonneg x
  rcases (sq_nonneg ‖u‖).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact h5
  · refine le_of_mul_le_mul_right ?_ h0
    calc lamMin x * ‖u‖ ^ 2 * ‖u‖ ^ 2 = lamMin x * (‖u‖ ^ 2) ^ 2 := by ring
      _ ≤ lamMin x * ((∑ j, c j ^ 2) * ∑ j, ⟪x j, u⟫ ^ 2) := mul_le_mul_of_nonneg_left h2 h6
      _ = (lamMin x * ∑ j, c j ^ 2) * ∑ j, ⟪x j, u⟫ ^ 2 := by ring
      _ ≤ ‖u‖ ^ 2 * ∑ j, ⟪x j, u⟫ ^ 2 := mul_le_mul_of_nonneg_right h3 h5
      _ = _ := mul_comm _ _

/-- The ambient gap condition gives the eigenvalue gap of `W`. -/
lemma fin_gap (hd : 0 < d) (hx : LinearIndependent ℝ x) (hW : (finW x).PosDef) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hg : GapAmb δ x) {i₀ i : Fin d}
    (h₀ : hW.isHermitian.eigenvalues i₀ = lamMin x / d) (hi : i ≠ i₀) :
    lamMin x / d ≤ (1 - δ) * hW.isHermitian.eigenvalues i := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨w, u, hwu⟩ := hg
  set b := hW.isHermitian.eigenvectorBasis with hb
  set ev := hW.isHermitian.eigenvalues with hev
  have hevi : 0 < ev i := hW.eigenvalues_pos i
  have hev0 : 0 < ev i₀ := hW.eigenvalues_pos i₀
  have hle : ev i₀ ≤ ev i := by rw [h₀]; exact fin_le_eig hd hW i
  let z (k : Fin d) : E d := ∑ j, b k j • x j
  obtain ⟨α, β, hne, hort⟩ : ∃ α β : ℝ, 0 < α ^ 2 + β ^ 2 ∧
      α * ⟪(w : E d), z i⟫ + β * ⟪(w : E d), z i₀⟫ = 0 := by
    by_cases h : ⟪(w : E d), z i⟫ = 0
    · exact ⟨1, 0, by norm_num, by rw [h]; ring⟩
    · exact ⟨⟪(w : E d), z i₀⟫, -⟪(w : E d), z i⟫, by
        have h2 : 0 < ⟪(w : E d), z i⟫ ^ 2 := by positivity
        have h3 := sq_nonneg ⟪(w : E d), z i₀⟫
        rw [neg_sq]
        linarith, by ring⟩
  let c : Fin d → ℝ := fun j => α * b i j + β * b i₀ j
  let y : E d := ∑ j, c j • x j
  have hy : y = α • z i + β • z i₀ := by
    simp only [y, z, c, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [add_smul, mul_smul, mul_smul]
  have hwy : ⟪(w : E d), y⟫ = 0 := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact hort
  have hWc : finW x *ᵥ c = fun j => α * (ev i * b i j) + β * (ev i₀ * b i₀ j) := by
    have hc : c = α • (fun j => b i j) + β • (fun j => b i₀ j) := rfl
    rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      (fin_eigen hW i).2, (fin_eigen hW i₀).2]
    rfl
  have h11 : ∑ j, b i j * b i j = 1 := by
    have h := fin_dot_eq_inner (b i) (b i)
    rw [real_inner_self_eq_norm_sq, (fin_eigen hW i).1, one_pow] at h
    exact h
  have h00 : ∑ j, b i₀ j * b i₀ j = 1 := by
    have h := fin_dot_eq_inner (b i₀) (b i₀)
    rw [real_inner_self_eq_norm_sq, (fin_eigen hW i₀).1, one_pow] at h
    exact h
  have h10 : ∑ j, b i j * b i₀ j = 0 := by
    have h := fin_dot_eq_inner (b i) (b i₀)
    rw [b.orthonormal.2 hi] at h
    exact h
  have hcomb (p q r s : ℝ) :
      ∑ j, (p * b i j + q * b i₀ j) * (r * b i j + s * b i₀ j) = p * r + q * s := by
    calc _ = p * r * (∑ j, b i j * b i j) + (p * s + q * r) * (∑ j, b i j * b i₀ j) +
          q * s * ∑ j, b i₀ j * b i₀ j := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [h11, h00, h10]; ring
  have hny : ‖y‖ ^ 2 = d * (α ^ 2 * ev i + β ^ 2 * ev i₀) := by
    rw [show ‖y‖ ^ 2 = _ from finW_quad hd x c, hWc]
    congr 1
    calc _ = ∑ j, (α * b i j + β * b i₀ j) * (α * ev i * b i j + β * ev i₀ * b i₀ j) :=
          Finset.sum_congr rfl fun j _ => by simp only [c]; ring
      _ = _ := by rw [hcomb]; ring
  have hqy : ∑ j, ⟪x j, y⟫ ^ 2 = d ^ 2 * (α ^ 2 * ev i ^ 2 + β ^ 2 * ev i₀ ^ 2) := by
    calc _ = ∑ j, (d : ℝ) ^ 2 * ((α * ev i * b i j + β * ev i₀ * b i₀ j) *
            (α * ev i * b i j + β * ev i₀ * b i₀ j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show ⟪x j, y⟫ = _ from fin_inner_comb hd c j, hWc]
          ring
      _ = _ := by rw [← Finset.mul_sum, hcomb]; ring
  have hmain := hwu y
  rw [hwy, zero_smul, sub_zero, hny, hqy] at hmain
  have hu1 : ‖(u : E d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hq := fin_dual_lower hx (u : E d)
  rw [hu1, one_pow, mul_one] at hq
  set A := α ^ 2 * ev i + β ^ 2 * ev i₀ with hA
  have hApos : 0 < A := by
    rcases (sq_nonneg α).eq_or_lt with ha | ha
    · have hβ : 0 < β ^ 2 := by linarith
      have := mul_pos hβ hev0
      have := mul_nonneg (sq_nonneg α) hevi.le
      linarith
    · have := mul_pos ha hevi
      have := mul_nonneg (sq_nonneg β) hev0.le
      linarith
  have hB : α ^ 2 * ev i ^ 2 + β ^ 2 * ev i₀ ^ 2 ≤ ev i * A := by
    have := mul_nonneg (mul_nonneg (sq_nonneg β) hev0.le) (sub_nonneg.2 hle)
    rw [hA]
    linarith
  have hdA : 0 < (d : ℝ) * A := mul_pos hd' hApos
  have h1δ : 0 ≤ 1 - δ := by linarith
  have hfin : lamMin x * (d * A) ≤ ((1 - δ) * ev i * d) * (d * A) :=
    calc lamMin x * (d * A) ≤ (∑ j, ⟪x j, (u : E d)⟫ ^ 2) * (d * A) :=
          mul_le_mul_of_nonneg_right hq hdA.le
      _ ≤ (1 - δ) * (d ^ 2 * (α ^ 2 * ev i ^ 2 + β ^ 2 * ev i₀ ^ 2)) := hmain
      _ ≤ (1 - δ) * (d ^ 2 * (ev i * A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) h1δ
      _ = _ := by ring
  rw [div_le_iff₀ hd']
  exact le_of_mul_le_mul_right hfin hdA

end Eigen

/-! ## 4. The error term -/

lemma fin_sum3 {d : ℕ} (f : Fin d → Fin d → Fin d → ℝ) :
    ∑ e, ∑ c, ∑ b, f b c e = ∑ b, ∑ c, ∑ e, f b c e := by
  rw [Finset.sum_comm]
  calc _ = ∑ c, ∑ b, ∑ e, f b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma finW_apply {d : ℕ} (x : Cols d) (a b : Fin d) : finW x a b = ⟪x a, x b⟫ / d := by
  rw [div_eq_inv_mul]
  rfl

lemma finW_inv {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x) :
    (finW x)⁻¹ = (d : ℝ) • invM x := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  apply Matrix.inv_eq_right_inv
  unfold finW
  rw [Matrix.smul_mul, Matrix.mul_smul, pg_gram_mul_inv hx, smul_smul, inv_mul_cancel₀ hd',
    one_smul]

lemma fin_skew_apply {d : ℕ} (x : Cols d) (a b : Fin d) :
    skewK (finW x) a b = (2 : ℝ)⁻¹ * (sg a b * Uoff x a b) := by
  have h : skewK (finW x) a b = (2 : ℝ)⁻¹ * (low (finW x) a b - low (finW x) b a) := rfl
  rw [h, det_low_apply, det_low_apply, finW_apply, finW_apply, real_inner_comm (x a) (x b)]
  unfold sg Uoff
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [if_neg (not_le.2 hab), if_pos hab.le, if_neg hab.not_gt, if_pos hab, if_neg hab.ne]
    ring
  · subst hab
    simp
  · rw [if_pos hab.le, if_neg (not_le.2 hab), if_pos hab, if_neg hab.ne']
    ring

lemma fin_eta {d : ℕ} (hd : 0 < d) {x : Cols d} (hx : LinearIndependent ℝ x) :
    4 * (lamMin x / d) ^ 2 *
      ((finW x)⁻¹ * skewK (finW x) * (finW x)⁻¹ * (skewK (finW x))ᵀ).trace = etaSq x := by
  unfold etaSq
  rw [finW_inv hd hx]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, fin_skew_apply]
  rw [mul_comm (4 : ℝ), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← fin_sum3]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ## 5. Good columns give the dominant real eigenvalue -/

theorem pencilDom_of_good {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {x : Cols d} (hx : LinearIndependent ℝ x) (hgap : GapAmb δ x)
    (hdiag : ∀ j, |‖x j‖ ^ 2 / d - 1| ≤ (δ / 20) ^ 2) (he : etaSq x ≤ (δ / 20) ^ 2)
    (hk : (1 + Real.log d) ^ 2 * (lamMax x / d) ^ 2 * etaSq x ≤ (δ / 20) ^ 2)
    (hm : (lamMin x / d) * (lamMax x / d) ≤ (δ / 20) ^ 2) : PencilDom (finW x) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hW := finW_posDef hd hx
  obtain ⟨i₀, hi₀⟩ := fin_exists_min hd hW
  set l := lamMin x / d with hl
  set w := lamMax x / d with hw
  set r := (δ / 20) ^ 2 with hr
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r ≤ δ / 800 := by rw [hr]; nlinarith only [hδ, hδ1]
  have hlpos : 0 < l := by rw [← hi₀]; exact hW.eigenvalues_pos i₀
  have hwle : ∀ i, hW.isHermitian.eigenvalues i ≤ w := fin_eig_le hd hW
  have hw0 : 0 ≤ w := (hW.eigenvalues_pos i₀).le.trans (hwle i₀)
  have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hWii : ∀ i, |finW x i i - 1| ≤ r := fun i => by
    rw [finW_apply, real_inner_self_eq_norm_sq]
    exact hdiag i
  have hlow : ∀ i, 1 - r ≤ finW x i i := fun i => by linarith [(abs_le.1 (hWii i)).1]
  have hnormW : ∀ y, (sesq (finW x) y y).re ≤ w * nsq y := fun y => by
    have h := (Complex.re_le_norm _).trans (fin_sesq_norm hW hw0 hwle y y)
    linarith
  have hmw : 1 - r ≤ w := by
    have h := hnormW (fun i => (((Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : Fin d → ℝ) i : ℝ) : ℂ))
    rw [fin_sesq_real, Complex.ofReal_re, fin_nsq_real] at h
    simp only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Pi.single_eq_same,
      mul_one] at h
    exact (hlow ⟨0, hd⟩).trans h
  have hηsq : etaSq x ≤ √(etaSq x) ^ 2 := by
    rcases le_total 0 (etaSq x) with h | h
    · rw [Real.sq_sqrt h]
    · exact h.trans (sq_nonneg _)
  have hη : √(etaSq x) ≤ δ / 20 := Real.sqrt_le_iff.mpr ⟨by positivity, he⟩
  have hkη : (1 + Real.log d) * w * √(etaSq x) ≤ δ / 20 := by
    have h20 : 0 ≤ δ / 20 := by positivity
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ h20)
    rcases le_total 0 (etaSq x) with h | h
    · rw [mul_pow, mul_pow, Real.sq_sqrt h]
      exact hk
    · rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero]
      simpa using hr0
  have hcrit : CritData (finW x) l δ r √(etaSq x) ((1 + Real.log d) * w) w (1 - r) :=
    { posDef := hW
      δ_pos := hδ
      δ_lt := by linarith
      ρ_nonneg := hr0
      η_nonneg := Real.sqrt_nonneg _
      k_nonneg := mul_nonneg (by linarith) hw0
      m_pos := by linarith
      m_le_w := hmw
      gap := ⟨i₀, hi₀, fun i hi => fin_gap hd hx hW (by linarith) hgap hi₀ hi⟩
      diag_near := hWii
      diag_low := hlow
      normW := hnormW
      normK := fin_skew_bound hd hW hw0 hwle
      normE := normE_of_trace hW hlpos (Real.sqrt_nonneg _)
        ((fin_eta hd hx).le.trans hηsq) }
  refine criterion hcrit (by linarith) ?_
  have hmpos : 0 < 1 - r := by linarith
  have hkη0 : 0 ≤ (1 + Real.log d) * w * √(etaSq x) :=
    mul_nonneg (mul_nonneg (by linarith) hw0) (Real.sqrt_nonneg _)
  have h1 : 2 * ((1 + Real.log d) * w) / (1 - r) * √(etaSq x) ≤ δ / 5 := by
    have h : 2 * ((1 + Real.log d) * w) / (1 - r) * √(etaSq x) =
        2 * ((1 + Real.log d) * w * √(etaSq x)) / (1 - r) := by ring
    rw [h, div_le_iff₀ hmpos]
    nlinarith only [hkη, hr1, hδ, hδ1]
  have h2 : l * w / (1 - r) ≤ 2 * r := by
    rw [div_le_iff₀ hmpos]
    nlinarith only [hm, hr0, hr1, hδ1]
  linarith

/-! ## 6. The registry statement -/

lemma fin_hasDirections {d : ℕ} (e : UnitSphere d) {x : Cols d} (hx : ∀ j, x j ≠ 0) :
    HasDirections (fun i j => x i j) (fun i => ‖x i‖) (fun j => dir e (x j)) := by
  refine ⟨fun i => norm_pos_iff.mpr (hx i), fun i => ?_⟩
  funext j
  have h : ((dir e (x i) : UnitSphere d) : E d) = ‖x i‖⁻¹ • x i := by
    unfold dir
    rw [dif_neg (hx i)]
  change x i j = ‖x i‖ * ((dir e (x i) : UnitSphere d) : E d) j
  rw [h, PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (hx i))]

lemma fin_wish {d : ℕ} (x : Cols d) : wish (fun i j => x i j) = finW x := by
  ext a b
  have h : wish (fun i j => x i j) a b = (d : ℝ)⁻¹ * ((fun j => x a j) ⬝ᵥ fun j => x b j) := rfl
  rw [h, finW_apply, fin_dot_eq_inner, div_eq_inv_mul]

theorem fin_limsup_le {d : ℕ} (hd : 0 < d) (G : Set (Cols d))
    (hG : ∀ x ∈ G, LinearIndependent ℝ x ∧ PencilDom (finW x)) :
    limsup (fun s => failProb d s) atTop ≤ gaussCols d Gᶜ := by
  haveI : Nontrivial (E d) := by
    haveI := Fin.pos_iff_nonempty.mp hd
    infer_instance
  obtain ⟨e, he⟩ := (NormedSpace.sphere_nonempty (x := (0 : E d))).mpr zero_le_one
  let e' : UnitSphere d := ⟨e, he⟩
  have hmeas : Measurable fun (x : Cols d) (j : Fin d) => dir e' (x j) :=
    measurable_pi_lambda _ fun j => (measurable_dir e').comp (measurable_pi_apply j)
  have heq : (fun s => failProb d s) = fun s => gaussCols d
      ((fun (x : Cols d) (j : Fin d) => dir e' (x j)) ⁻¹' {v : Fin d → UnitSphere d |
        Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}) := by
    funext s
    exact law_apply e' (measurableSet_fail d s)
  rw [heq]
  refine limsup_measure_le_compl (gaussCols d) _ (fun s => hmeas (measurableSet_fail d s)) G ?_
  intro x hxG
  obtain ⟨hLI, hP⟩ := hG x hxG
  have hdir := fin_hasDirections e' (fun j => hLI.ne_zero j)
  have hdom := domReal_of_pencilDom _ _ _ hdir (by rw [fin_wish]; exact hP)
  filter_upwards [eventually_sq_le_trace _ hdom] with s hs
  exact not_lt.2 hs

/-- The registry statement `OMA.S_mo_485413_large_power.main`, word for word. -/
theorem main_proved :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨ε', hε', hle⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    obtain ⟨q, hq0, hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    refine ⟨q, by exact_mod_cast hq0, ?_⟩
    rw [ENNReal.ofReal_coe_nnreal]
    exact hq.le
  obtain ⟨δ, hδ, hδ1, hout⟩ := probability_output ε' hε'
  obtain ⟨d₀, hd₀⟩ := hout ((δ / 20) ^ 2) (by positivity)
  refine ⟨max d₀ 1, fun d hd => ?_⟩
  have hdpos : 0 < d := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hd)
  refine le_trans ?_ ((hd₀ d ((le_max_left _ _).trans hd)).trans hle)
  exact fin_limsup_le hdpos {x | LinearIndependent ℝ x ∧ GapAmb δ x ∧
        (∀ j, |‖x j‖ ^ 2 / d - 1| ≤ (δ / 20) ^ 2) ∧ etaSq x ≤ (δ / 20) ^ 2 ∧
        (1 + Real.log d) ^ 2 * (lamMax x / d) ^ 2 * etaSq x ≤ (δ / 20) ^ 2 ∧
        (lamMin x / d) * (lamMax x / d) ≤ (δ / 20) ^ 2}
    fun x hx => ⟨hx.1, pencilDom_of_good hdpos hδ hδ1 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
      hx.2.2.2.2.1 hx.2.2.2.2.2⟩

end B301
