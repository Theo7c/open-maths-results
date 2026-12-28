import SKETCH.Defs

/-! Conjecture 7.1(c) is false over `ℂ`: `n = r = 2`, `l = 1`, `q = 0`. -/

open Matrix MeasureTheory
open scoped ComplexOrder ENNReal ComplexConjugate

namespace SKETCH

theorem nuclear_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    nuclearNorm M = √(frobSq M + 2 * ‖M.det‖) := by
  have hH := isHermitian_conjTranspose_mul_self M
  have hnn := (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  have h1 : hH.eigenvalues 0 + hH.eigenvalues 1 = frobSq M := by
    have h := hH.trace_eq_sum_eigenvalues
    have h' : (Mᴴ * M).trace = ((frobSq M : ℝ) : ℂ) := by
      simp only [trace, diag, mul_apply, conjTranspose_apply, frobSq, Fin.sum_univ_two,
        RCLike.star_def, Complex.conj_mul']
      push_cast; ring
    rw [h', Fin.sum_univ_two] at h
    apply Complex.ofReal_injective
    push_cast
    exact h.symm
  have h2 : hH.eigenvalues 0 * hH.eigenvalues 1 = ‖M.det‖ ^ 2 := by
    have h := hH.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, Fin.prod_univ_two, RCLike.star_def, Complex.conj_mul'] at h
    apply Complex.ofReal_injective
    push_cast
    exact h.symm
  have h0 := hnn 0
  have h0' := hnn 1
  rw [nuclearNorm, Fin.sum_univ_two, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by
    rw [← h1]; positivity) (by positivity)]
  have h3 : √(hH.eigenvalues 0) * √(hH.eigenvalues 1) = ‖M.det‖ := by
    rw [← Real.sqrt_mul h0, h2, Real.sqrt_sq (norm_nonneg _)]
  nlinarith [Real.mul_self_sqrt h0, Real.mul_self_sqrt h0']

/-- The four sketch vectors. -/
def omg : Fin 4 → Matrix (Fin 2) (Fin 1) ℂ :=
  ![!![1; 0], !![0; 1], !![1; 1], !![1; -1]]

/-- Nyström approximation plus `1/100` of its trace on the complement of the sketch vector. -/
noncomputable def algC (w y : Matrix (Fin 2) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    (y i 0 * conj (y j 0) + (1 / 100) * (y 0 0 * conj (y 0 0) + y 1 0 * conj (y 1 0)) *
      ((if i = j then 1 else 0) - w i 0 * conj (w j 0) /
        (w 0 0 * conj (w 0 0) + w 1 0 * conj (w 1 0)))) /
      (conj (w 0 0) * y 0 0 + conj (w 1 0) * y 1 0)

theorem algC_meas : Measurable (fun x : Matrix (Fin 2) (Fin 1) ℂ × Matrix (Fin 2) (Fin 1) ℂ =>
    algC x.1 x.2) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have h1 : ∀ i j, Measurable fun x : Matrix (Fin 2) (Fin 1) ℂ × Matrix (Fin 2) (Fin 1) ℂ =>
      x.1 i j := fun i j => measurable_fst.eval_matrix
  have h2 : ∀ i j, Measurable fun x : Matrix (Fin 2) (Fin 1) ℂ × Matrix (Fin 2) (Fin 1) ℂ =>
      x.2 i j := fun i j => measurable_snd.eval_matrix
  have hc : Measurable (fun z : ℂ => conj z) := Complex.continuous_conj.measurable
  have h1' := fun i j => hc.comp (h1 i j)
  have h2' := fun i j => hc.comp (h2 i j)
  simp only [Function.comp_def] at h1' h2'
  simp only [algC, of_apply]
  exact (((h2 i 0).mul (h2' j 0)).add (((measurable_const.mul
    (((h2 0 0).mul (h2' 0 0)).add ((h2 1 0).mul (h2' 1 0))))).mul
    (measurable_const.sub (((h1 i 0).mul (h1' j 0)).div
      (((h1 0 0).mul (h1' 0 0)).add ((h1 1 0).mul (h1' 1 0))))))).div
    (((h1' 0 0).mul (h2 0 0)).add ((h1' 1 0).mul (h2 1 0)))

/-- The scalar error for each sketch vector. -/
noncomputable def sg (T D h : ℝ) : ℝ := D / h - (1 / 100) * (T - D / h)

theorem sg_sum {a c x D : ℝ} (ha : 0 < a) (hc : 0 < c) (hD : 0 < D) (hx : x ^ 2 ≤ a * c - D) :
    |sg (a + c) D a| + |sg (a + c) D c| + |sg (a + c) D ((a + c) / 2 + x)| +
      |sg (a + c) D ((a + c) / 2 - x)| ≤ 1.98 * (a + c) := by
  have hT : 0 < a + c := by positivity
  have hx1 : x ^ 2 < ((a + c) / 2) ^ 2 := by nlinarith [sq_nonneg (a - c)]
  have hx2 := abs_lt_of_sq_lt_sq hx1 (by positivity)
  rw [abs_lt] at hx2
  have p1 : 0 < (a + c) / 2 + x := by linarith
  have p2 : 0 < (a + c) / 2 - x := by linarith
  have b0 : D / a ≤ c := by rw [div_le_iff₀ ha]; nlinarith [sq_nonneg x]
  have b1 : D / c ≤ a := by rw [div_le_iff₀ hc]; nlinarith [sq_nonneg x]
  have b2 : D / ((a + c) / 2 + x) ≤ (a + c) / 2 - x := by
    rw [div_le_iff₀ p1]; nlinarith [sq_nonneg (a - c)]
  have b3 : D / ((a + c) / 2 - x) ≤ (a + c) / 2 + x := by
    rw [div_le_iff₀ p2]; nlinarith [sq_nonneg (a - c)]
  have key : ∀ h, 0 < h → h ≤ a + c → D / (a + c) ≤ D / h := fun h h1 h2 =>
    div_le_div_of_nonneg_left hD.le h1 h2
  have c0 := key a ha (by linarith)
  have c1 := key c hc (by linarith)
  have c2 := key _ p1 (by linarith)
  have c3 := key _ p2 (by linarith)
  have cD : 0 < D / (a + c) := by positivity
  unfold sg
  by_cases hs : (1 / 101) * (a + c) ≤ D / (a + c)
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · push Not at hs
    have hab : ∀ s : ℝ, 0 < s → |s - 1 / 100 * (a + c - s)| ≤ 1.01 * s + 0.01 * (a + c) := by
      intro s hs; rw [abs_le]; constructor <;> linarith
    have e0 := hab _ (cD.trans_le c0)
    have e1 := hab _ (cD.trans_le c1)
    have e2 := hab _ (cD.trans_le c2)
    have e3 := hab _ (cD.trans_le c3)
    have hs' : D < (1 / 101) * (a + c) ^ 2 := by
      rw [div_lt_iff₀ hT] at hs; linarith
    by_cases hac : a * c ≤ (a + c) ^ 2 / 8
    · have : D / ((a + c) / 2 + x) + D / ((a + c) / 2 - x) ≤ (8 / 101) * (a + c) := by
        rw [div_add_div _ _ p1.ne' p2.ne', div_le_iff₀ (by positivity)]
        have : (a + c) ^ 2 / 8 ≤ ((a + c) / 2 + x) * ((a + c) / 2 - x) := by nlinarith
        nlinarith
      linarith
    · push Not at hac
      have : D / a + D / c ≤ (8 / 101) * (a + c) := by
        rw [div_add_div _ _ ha.ne' hc.ne', div_le_iff₀ (by positivity)]
        nlinarith
      linarith

theorem nuc_scale (s : ℝ) (u : ℂ) (hu : u * conj u = 1) :
    nuclearNorm (Matrix.of ![![(s : ℂ) / 2, (s : ℂ) / 2 * u], ![(s : ℂ) / 2 * conj u, (s : ℂ) / 2]])
      = |s| := by
  have hn : ‖u‖ = 1 := by
    have : ((‖u‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← hu, Complex.mul_conj']; push_cast; rfl
    have : ‖u‖ ^ 2 = 1 := by exact_mod_cast this
    nlinarith [norm_nonneg u]
  rw [nuclear_two]
  have hd : (Matrix.of ![![(s : ℂ) / 2, (s : ℂ) / 2 * u],
      ![(s : ℂ) / 2 * conj u, (s : ℂ) / 2]]).det = 0 := by
    rw [det_fin_two]; simp only [of_apply, cons_val_zero, cons_val_one]
    linear_combination (-(s : ℂ) ^ 2 / 4) * hu
  rw [hd, ← Real.sqrt_sq_eq_abs]
  congr 1
  simp [frobSq, Fin.sum_univ_two, hn, div_pow]
  ring

theorem nuc_diag0 (s : ℝ) : nuclearNorm (Matrix.of ![![(0 : ℂ), 0], ![0, (s : ℂ)]]) = |s| := by
  rw [nuclear_two, ← Real.sqrt_sq_eq_abs]; congr 1; simp [frobSq, Fin.sum_univ_two, det_fin_two]

theorem nuc_diag1 (s : ℝ) : nuclearNorm (Matrix.of ![![(s : ℂ), 0], ![0, (0 : ℂ)]]) = |s| := by
  rw [nuclear_two, ← Real.sqrt_sq_eq_abs]; congr 1; simp [frobSq, Fin.sum_univ_two, det_fin_two]

/-- The Hermitian matrix with entries `a, b, conj b, c`. -/
def Hm (a c : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(a : ℂ), b], ![conj b, (c : ℂ)]]

section
variable {a c : ℝ} {b : ℂ}

theorem err0 (ha : 0 < a) : nuclearNorm (Hm a c b - algC (omg 0) (Hm a c b * omg 0)) =
    |sg (a + c) (a * c - ‖b‖ ^ 2) a| := by
  rw [← nuc_diag0]
  congr 1
  have h : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb : ((‖b‖ : ℝ) : ℂ) ^ 2 = b * conj b := (Complex.mul_conj' b).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hm, algC, omg, mul_apply, Fin.sum_univ_two, sg, hb] <;> field_simp <;> ring

theorem err1 (hc : 0 < c) : nuclearNorm (Hm a c b - algC (omg 1) (Hm a c b * omg 1)) =
    |sg (a + c) (a * c - ‖b‖ ^ 2) c| := by
  rw [← nuc_diag1]
  congr 1
  have h : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hb : ((‖b‖ : ℝ) : ℂ) ^ 2 = b * conj b := (Complex.mul_conj' b).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hm, algC, omg, mul_apply, Fin.sum_univ_two, sg, hb] <;> field_simp <;> ring

theorem err2 (hp : 0 < (a + c) / 2 + b.re) :
    nuclearNorm (Hm a c b - algC (omg 2) (Hm a c b * omg 2)) =
    |sg (a + c) (a * c - ‖b‖ ^ 2) ((a + c) / 2 + b.re)| := by
  rw [← nuc_scale _ (-1) (by simp)]
  congr 1
  have hb : ((‖b‖ : ℝ) : ℂ) ^ 2 = b * conj b := (Complex.mul_conj' b).symm
  have hx : ((b.re : ℝ) : ℂ) = (b + conj b) / 2 := Complex.re_eq_add_conj b
  have h : (a : ℂ) + c + b + conj b ≠ 0 := by
    have : (((a + c) / 2 + b.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    intro h0; apply this; push_cast; rw [hx]; linear_combination h0 / 2
  have e1 : ((a : ℂ) + c) / 2 + (b + conj b) / 2 = (a + c + b + conj b) / 2 := by ring
  have e2 : (a : ℂ) + b + (conj b + c) = a + c + b + conj b := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hm, algC, omg, mul_apply, Fin.sum_univ_two, sg, hb, hx, e1, e2] <;> field_simp <;> ring

theorem err3 (hp : 0 < (a + c) / 2 - b.re) :
    nuclearNorm (Hm a c b - algC (omg 3) (Hm a c b * omg 3)) =
    |sg (a + c) (a * c - ‖b‖ ^ 2) ((a + c) / 2 - b.re)| := by
  rw [← nuc_scale _ 1 (by simp)]
  congr 1
  have hb : ((‖b‖ : ℝ) : ℂ) ^ 2 = b * conj b := (Complex.mul_conj' b).symm
  have hx : ((b.re : ℝ) : ℂ) = (b + conj b) / 2 := Complex.re_eq_add_conj b
  have h : (a : ℂ) + c - b - conj b ≠ 0 := by
    have : (((a + c) / 2 - b.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    intro h0; apply this; push_cast; rw [hx]; linear_combination h0 / 2
  have e1 : ((a : ℂ) + c) / 2 - (b + conj b) / 2 = (a + c - b - conj b) / 2 := by ring
  have e2 : (a : ℂ) + -b + (-conj b + c) = a + c - b - conj b := by ring
  have e3 : (a : ℂ) + -b + (c + -conj b) = a + c - b - conj b := by ring
  have e4 : (a : ℂ) + -b + -(conj b + -c) = a + c - b - conj b := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hm, algC, omg, mul_apply, Fin.sum_univ_two, sg, hb, hx, e1, e3] <;>
    field_simp <;> ring
end

theorem nuc_Hm {a c : ℝ} {b : ℂ} (ha : 0 < a) (hc : 0 < c) (hD : 0 < a * c - ‖b‖ ^ 2) :
    nuclearNorm (Hm a c b) = a + c := by
  have hd : (Hm a c b).det = ((a * c - ‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Hm, det_fin_two]; push_cast; rw [← Complex.mul_conj']; simp
  rw [nuclear_two, hd, Complex.norm_real, Real.norm_of_nonneg hD.le,
    ← Real.sqrt_sq (by positivity : 0 ≤ a + c)]
  congr 1
  simp [frobSq, Hm, Fin.sum_univ_two]
  ring

theorem rank_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    ext i j
    have := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    simpa using this
  · rintro rfl; simp

theorem omg_rank (i : Fin 4) : (omg i).rank = 1 := by
  have h1 : (omg i).rank ≤ 1 := by simpa using (omg i).rank_le_width
  have h2 : (omg i).rank ≠ 0 := by
    rw [Ne, rank_zero_iff]
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 0
    fin_cases i <;> simp [omg] at h0 h1
  omega

theorem tailNuc_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : tailNuc 0 H = nuclearNorm H := by
  have : Unique {B : Matrix (Fin n) (Fin n) ℂ // B.rank ≤ 0} :=
    ⟨⟨⟨0, by simp⟩⟩, fun B => Subtype.ext ((rank_zero_iff _).1 (Nat.le_zero.1 B.2))⟩
  rw [tailNuc, ciInf_unique]
  have h : (default : {B : Matrix (Fin n) (Fin n) ℂ // B.rank ≤ 0}).1 = 0 :=
    (rank_zero_iff _).1 (Nat.le_zero.1 (default : {B : Matrix (Fin n) (Fin n) ℂ // B.rank ≤ 0}).2)
  rw [h, sub_zero]

/-- Conjecture 7.1(c) is false as stated. -/
theorem not_nystromOptimal : ¬ NystromOptimal.{0} ℂ := by
  intro hN
  have hP : IsProbabilityMeasure ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 4))) := ⟨by
    rw [Measure.smul_apply, Measure.count_apply_finite _ Set.finite_univ]
    simp [ENNReal.inv_mul_cancel]⟩
  have h := hN 2 1 2 0 (by simp [alpha_complex]) (by norm_num) le_rfl (Fin 4)
    ((4 : ℝ≥0∞)⁻¹ • Measure.count)
  have h := h omg (measurable_of_finite _) (ae_of_all _ omg_rank) algC algC_meas
  have hle : (⨆ (H : Matrix (Fin 2) (Fin 2) ℂ) (_ : H.PosSemidef) (_ : H.rank = 2),
      (∫⁻ θ, ENNReal.ofReal (nuclearNorm (H - algC (omg θ) (H * omg θ)))
        ∂((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 4)))) /
        ENNReal.ofReal (tailNuc 0 H)) ≤ ENNReal.ofReal 0.495 := by
    refine iSup_le fun H => iSup_le fun hH => iSup_le fun hr => ?_
    have hdet : H.det ≠ 0 := by
      intro h0
      obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
      have h1 := H.mulVecLin.finrank_range_add_finrank_ker
      have h2 : Module.finrank ℂ H.mulVecLin.range = 2 := hr
      have h3 : H.mulVecLin.ker = ⊥ := by
        rw [← Submodule.finrank_eq_zero]; simp at h1; omega
      have h4 : v ∈ H.mulVecLin.ker := hv0
      rw [h3] at h4
      exact hv h4
    have hpd : H.PosDef := hH.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet.isUnit)
    obtain ⟨a, c, b, ha, hc, hD, rfl⟩ : ∃ (a c : ℝ) (b : ℂ), 0 < a ∧ 0 < c ∧
        0 < a * c - ‖b‖ ^ 2 ∧ H = Hm a c b := by
      have h0 := hpd.diag_pos (i := 0)
      have h1 := hpd.diag_pos (i := 1)
      have hd := hpd.det_pos
      have e : H = Hm (H 0 0).re (H 1 1).re (H 0 1) := by
        have g := fun i j => hpd.isHermitian.apply i j
        ext i j
        fin_cases i <;> fin_cases j
        · simpa [Hm] using (Complex.conj_eq_iff_re.1 (g 0 0)).symm
        · simp [Hm]
        · simpa [Hm] using (g 1 0).symm
        · simpa [Hm] using (Complex.conj_eq_iff_re.1 (g 1 1)).symm
      refine ⟨(H 0 0).re, (H 1 1).re, H 0 1, (Complex.pos_iff.1 h0).1, (Complex.pos_iff.1 h1).1,
        ?_, e⟩
      have hd' : H.det = (((H 0 0).re * (H 1 1).re - ‖H 0 1‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [e]
        rw [Hm, det_fin_two]; push_cast; rw [← Complex.mul_conj']; simp
      rw [hd'] at hd
      exact_mod_cast hd
    have hx : b.re ^ 2 ≤ a * c - (a * c - ‖b‖ ^ 2) := by
      have := Complex.abs_re_le_norm b
      rw [← sq_abs]; nlinarith [abs_nonneg b.re]
    have hx1 : b.re ^ 2 < ((a + c) / 2) ^ 2 := by nlinarith [sq_nonneg (a - c)]
    have hx2 := abs_lt_of_sq_lt_sq hx1 (by positivity)
    rw [abs_lt] at hx2
    have hs := sg_sum ha hc hD hx
    rw [tailNuc_zero, nuc_Hm ha hc hD, lintegral_smul_measure, lintegral_count, tsum_fintype,
      Fin.sum_univ_four, err0 ha, err1 hc, err2 (by linarith), err3 (by linarith)]
    have hT : 0 < a + c := by positivity
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num), smul_eq_mul,
      show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 := h.trans hle
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  norm_num [alpha_complex] at h2

end SKETCH
