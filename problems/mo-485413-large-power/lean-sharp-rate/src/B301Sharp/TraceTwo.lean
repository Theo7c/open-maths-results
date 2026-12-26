/- Bridge C6: `tr W² / d` is close to 2 for `W = GᵀG / d` (section 5 of
C-SUFFICES-F3-F4-20261226.md). `tr (GᵀG)² = ∑_{a,b} ⟨g_a, g_b⟩²` over the rows; the terms `a = b` are
handled by the chi-square tail, the terms `a ≠ b` by a variance computation in which pairs without a
common row are independent. -/
import B301Sharp.NormTail
import B301Sharp.HaarTwo

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d : ℕ}

/-! ### A linear form in independent Gaussians -/

lemma g_sq_int (l : Fin d) : Integrable (fun g : Fin d → ℝ => g l ^ 2) (gaussN d) :=
  integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun z : ℝ => z ^ 2)
    (integrable_g01_pow 2)

lemma g_sq (l : Fin d) : ∫ g : Fin d → ℝ, g l ^ 2 ∂gaussN d = 1 :=
  (integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun z : ℝ => z ^ 2)
    (integrable_g01_pow 2).aestronglyMeasurable).trans g01_two

lemma g_one (l : Fin d) : ∫ g : Fin d → ℝ, g l ∂gaussN d = 0 :=
  (integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun z : ℝ => z)
    measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal

lemma g_cross_int (i j : Fin d) : Integrable (fun g : Fin d → ℝ => g i * g j) (gaussN d) := by
  have h1 : Integrable (fun g : Fin d → ℝ => g i ^ 2 + g j ^ 2) (gaussN d) :=
    (g_sq_int i).add (g_sq_int j)
  have hm : Measurable fun g : Fin d → ℝ => g i * g j := by fun_prop
  refine h1.mono' hm.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  change ‖g i * g j‖ ≤ g i ^ 2 + g j ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (g i + g j), sq_nonneg (g i - g j), sq_nonneg (g i),
    sq_nonneg (g j)]

lemma g_cross (i j : Fin d) :
    ∫ g : Fin d → ℝ, g i * g j ∂gaussN d = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, ← g_sq i]
    exact integral_congr_ae (ae_of_all _ fun g => (sq (g i)).symm)
  · rw [if_neg h]
    have h1 : iIndepFun (fun (k : Fin d) (g : Fin d → ℝ) => g k) (gaussN d) :=
      iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 1) (X := fun _ => (id : ℝ → ℝ))
        fun _ => aemeasurable_id
    have h2 : ∫ g : Fin d → ℝ, g i * g j ∂gaussN d =
        (∫ g : Fin d → ℝ, g i ∂gaussN d) * ∫ g : Fin d → ℝ, g j ∂gaussN d :=
      (h1.indepFun h).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable
    rw [h2, g_one, zero_mul]

lemma lin_expand (c g : Fin d → ℝ) :
    (∑ i, c i * g i) ^ 2 = ∑ i, ∑ j, c i * c j * (g i * g j) := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma lin_sq (c : Fin d → ℝ) :
    ∫⁻ g : Fin d → ℝ, ENNReal.ofReal ((∑ i, c i * g i) ^ 2) ∂gaussN d =
      ENNReal.ofReal (∑ i, c i ^ 2) := by
  have hi : ∀ i j : Fin d,
      Integrable (fun g : Fin d → ℝ => c i * c j * (g i * g j)) (gaussN d) :=
    fun i j => (g_cross_int i j).const_mul _
  have hI : Integrable (fun g : Fin d → ℝ => (∑ i, c i * g i) ^ 2) (gaussN d) := by
    simp only [lin_expand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun g => sq_nonneg _)]
  refine congrArg ENNReal.ofReal ?_
  simp only [lin_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  have h1 : ∀ j, ∫ g : Fin d → ℝ, c i * c j * (g i * g j) ∂gaussN d =
      if i = j then c i * c j else 0 := by
    intro j
    rw [integral_const_mul, g_cross, mul_ite, mul_one, mul_zero]
  simp only [h1]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i), sq]

lemma lin_four' (c : Fin d → ℝ) :
    ∫⁻ g : Fin d → ℝ, ENNReal.ofReal ((∑ i, c i * g i) ^ 4) ∂gaussN d =
      ENNReal.ofReal (3 * (∑ i, c i ^ 2) ^ 2) := by
  have hB : (vecMulVec c c)ᵀ = vecMulVec c c := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply]
    exact mul_comm _ _
  have h1 := quad_two hB
  have h2 : ∀ g : Fin d → ℝ, (g ⬝ᵥ vecMulVec c c *ᵥ g) ^ 2 = (∑ i, c i * g i) ^ 4 := by
    intro g
    have e1 : g ⬝ᵥ vecMulVec c c *ᵥ g = (∑ i, c i * g i) ^ 2 := by
      rw [lin_expand]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    ring
  simp only [h2] at h1
  rw [h1]
  refine congrArg ENNReal.ofReal ?_
  have h3 : ∑ i, ∑ j, vecMulVec c c i j ^ 2 = (∑ i, c i ^ 2) ^ 2 := by
    rw [sq (∑ i, c i ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.vecMulVec_apply, mul_pow]
  have h4 : (vecMulVec c c).trace = ∑ i, c i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun i _ => (sq (c i)).symm
  rw [h3, h4]
  ring

/-! ### Two rows -/

/-- The law of the Gaussian matrix. -/
noncomputable abbrev gMat (d : ℕ) : Measure (Fin d → Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussN d

/-- Inner product of two rows. -/
def ip (G : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ := ∑ i, G a i * G b i

lemma measurable_ip (a b : Fin d) : Measurable fun G : Fin d → Fin d → ℝ => ip G a b := by
  unfold ip
  fun_prop

lemma rows_indep : iIndepFun (fun (a : Fin d) (G : Fin d → Fin d → ℝ) => G a) (gMat d) :=
  iIndepFun_pi (μ := fun _ : Fin d => gaussN d) (X := fun _ => (id : (Fin d → ℝ) → Fin d → ℝ))
    fun _ => aemeasurable_id

lemma row_law (a : Fin d) : (gMat d).map (fun G => G a) = gaussN d :=
  (measurePreserving_eval (fun _ : Fin d => gaussN d) a).map_eq

lemma pair_lint {a b : Fin d} (hab : a ≠ b) {f : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) => f q.1 q.2) :
    ∫⁻ G, f (G a) (G b) ∂gMat d = ∫⁻ x, ∫⁻ y, f x y ∂gaussN d ∂gaussN d := by
  have ha : Measurable fun G : Fin d → Fin d → ℝ => G a := measurable_pi_apply a
  have hb : Measurable fun G : Fin d → Fin d → ℝ => G b := measurable_pi_apply b
  have h1 : (gMat d).map (fun G => (G a, G b)) = (gaussN d).prod (gaussN d) := by
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).1
      (rows_indep.indepFun hab)
    rw [row_law, row_law] at h2
    exact h2
  have h3 := lintegral_map (μ := gMat d) hf (ha.prodMk hb)
  rw [h1, lintegral_prod _ hf.aemeasurable] at h3
  exact h3.symm

lemma ip_sq_lint {a b : Fin d} (hab : a ≠ b) :
    ∫⁻ G, ENNReal.ofReal (ip G a b ^ 2) ∂gMat d = ENNReal.ofReal d := by
  refine (pair_lint hab (f := fun x y => ENNReal.ofReal ((∑ i, x i * y i) ^ 2))
    (by fun_prop)).trans ?_
  simp only [lin_sq]
  have hI : Integrable (fun x : Fin d → ℝ => ∑ i, x i ^ 2) (gaussN d) :=
    integrable_finsetSum _ fun i _ => g_sq_int i
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    integral_finsetSum _ fun i _ => g_sq_int i]
  simp only [g_sq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma ip_four_lint {a b : Fin d} (hab : a ≠ b) :
    ∫⁻ G, ENNReal.ofReal (ip G a b ^ 4) ∂gMat d = ENNReal.ofReal (3 * ((d : ℝ) * (d + 2))) := by
  refine (pair_lint hab (f := fun x y => ENNReal.ofReal ((∑ i, x i * y i) ^ 4))
    (by fun_prop)).trans ?_
  simp only [lin_four']
  have h1 : ∀ x : Fin d → ℝ, ENNReal.ofReal (3 * (∑ i, x i ^ 2) ^ 2) =
      ENNReal.ofReal 3 * ENNReal.ofReal ((∑ i, x i ^ 2) ^ 2) := fun x =>
    ENNReal.ofReal_mul (by norm_num)
  simp only [h1]
  have h2 := gauss_norm_two (Finset.univ : Finset (Fin d))
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, ← ENNReal.ofReal_mul (by norm_num)]

/-- From a finite Lebesgue integral to an integrable function with that value. -/
lemma of_lint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c) :
    Integrable f μ ∧ ∫ x, f x ∂μ = c := by
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all _ h0)).1 (by rw [h]; exact ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable, h,
    ENNReal.toReal_ofReal hc]

/-! ### The centred off-diagonal terms -/

/-- `⟨g_a, g_b⟩² - d` for `a ≠ b`, and `0` for `a = b`. -/
noncomputable def xx (p : Fin d × Fin d) (G : Fin d → Fin d → ℝ) : ℝ :=
  if p.1 = p.2 then 0 else ip G p.1 p.2 ^ 2 - d

lemma measurable_xx (p : Fin d × Fin d) : Measurable (xx p) := by
  by_cases h : p.1 = p.2
  · have e : xx p = fun _ : Fin d → Fin d → ℝ => (0 : ℝ) := funext fun G => if_pos h
    rw [e]
    exact measurable_const
  · have e : xx p = fun G : Fin d → Fin d → ℝ => ip G p.1 p.2 ^ 2 - (d : ℝ) :=
      funext fun G => if_neg h
    rw [e]
    exact ((measurable_ip p.1 p.2).pow_const 2).sub measurable_const

lemma xx_facts (p : Fin d × Fin d) :
    Integrable (xx p) (gMat d) ∧ ∫ G, xx p G ∂gMat d = 0 ∧
      Integrable (fun G => xx p G ^ 2) (gMat d) ∧ ∫ G, xx p G ^ 2 ∂gMat d ≤ 8 * (d : ℝ) ^ 2 := by
  by_cases h : p.1 = p.2
  · have h1 : xx p = fun _ : Fin d → Fin d → ℝ => (0 : ℝ) := by
      funext G
      exact if_pos h
    rw [h1]
    refine ⟨integrable_const _, by simp, ?_, ?_⟩
    · exact integrable_const ((0 : ℝ) ^ 2)
    · have h2 : ∫ _G : Fin d → Fin d → ℝ, (0 : ℝ) ^ 2 ∂gMat d = 0 := by simp
      have h3 : (0 : ℝ) ≤ 8 * (d : ℝ) ^ 2 := by positivity
      exact h2.le.trans h3
  · have h1 : ∀ G, xx p G = ip G p.1 p.2 ^ 2 - d := fun G => if_neg h
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hd1 : (1 : ℝ) ≤ d := by
      have : 0 < d := p.1.pos
      exact_mod_cast this
    obtain ⟨i2, v2⟩ := of_lint ((measurable_ip p.1 p.2).pow_const 2) (fun G => sq_nonneg _)
      hd0 (ip_sq_lint h)
    obtain ⟨i4, v4⟩ := of_lint ((measurable_ip p.1 p.2).pow_const 4)
      (fun G => by positivity) (by positivity) (ip_four_lint h)
    have hc : Integrable (fun _ : Fin d → Fin d → ℝ => (d : ℝ)) (gMat d) := integrable_const _
    have vc : ∀ c : ℝ, ∫ _G : Fin d → Fin d → ℝ, c ∂gMat d = c := fun c => by simp
    have i1 : Integrable (xx p) (gMat d) := by
      have e : xx p = fun G => ip G p.1 p.2 ^ 2 - d := funext h1
      rw [e]
      exact i2.sub hc
    have v1 : ∫ G, xx p G ∂gMat d = 0 := by
      simp only [h1]
      rw [integral_sub i2 hc, v2, vc, sub_self]
    have e2 : ∀ G, xx p G ^ 2 = ip G p.1 p.2 ^ 4 - (2 * d * ip G p.1 p.2 ^ 2 - (d : ℝ) ^ 2) := by
      intro G
      rw [h1 G]
      ring
    have i5 : Integrable (fun G => 2 * (d : ℝ) * ip G p.1 p.2 ^ 2) (gMat d) := i2.const_mul _
    have i6 : Integrable (fun _ : Fin d → Fin d → ℝ => (d : ℝ) ^ 2) (gMat d) := integrable_const _
    have i7 : Integrable (fun G => 2 * (d : ℝ) * ip G p.1 p.2 ^ 2 - (d : ℝ) ^ 2) (gMat d) :=
      i5.sub i6
    refine ⟨i1, v1, ?_, ?_⟩
    · simp only [e2]
      exact i4.sub i7
    · simp only [e2]
      rw [integral_sub i4 i7, integral_sub i5 i6, integral_const_mul, v2, v4, vc]
      nlinarith [mul_nonneg hd0 (sub_nonneg.2 hd1)]

lemma xx_mul_int (p q : Fin d × Fin d) :
    Integrable (fun G => xx p G * xx q G) (gMat d) := by
  have h1 : Integrable (fun G => xx p G ^ 2 + xx q G ^ 2) (gMat d) :=
    (xx_facts p).2.2.1.add (xx_facts q).2.2.1
  refine h1.mono' ((measurable_xx p).mul (measurable_xx q)).aestronglyMeasurable
    (ae_of_all _ fun G => ?_)
  change ‖xx p G * xx q G‖ ≤ xx p G ^ 2 + xx q G ^ 2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (xx p G + xx q G), sq_nonneg (xx p G - xx q G),
    sq_nonneg (xx p G), sq_nonneg (xx q G)]

/-- Number of coincidences between two pairs of rows. -/
def cnt (p q : Fin d × Fin d) : ℝ :=
  (if q.1 = p.1 then 1 else 0) + (if q.1 = p.2 then 1 else 0) +
    ((if q.2 = p.1 then 1 else 0) + (if q.2 = p.2 then 1 else 0))

lemma xx_cov (p q : Fin d × Fin d) :
    ∫ G, xx p G * xx q G ∂gMat d ≤ cnt p q * (8 * (d : ℝ) ^ 2) := by
  have hd0 : 0 ≤ 8 * (d : ℝ) ^ 2 := by positivity
  have hn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := by
    intro P _
    split_ifs <;> norm_num
  by_cases h : q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hI := rows_indep.indepFun_prodMk_prodMk (fun a => measurable_pi_apply a)
      p.1 p.2 q.1 q.2 h1.symm h3.symm h2.symm h4.symm
    let φ : Fin d × Fin d → (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun r z =>
      if r.1 = r.2 then 0 else (∑ i, z.1 i * z.2 i) ^ 2 - d
    have hφ : ∀ r, Measurable (φ r) := by
      intro r
      by_cases hr : r.1 = r.2
      · have e : φ r = fun _ => (0 : ℝ) := funext fun z => if_pos hr
        rw [e]
        exact measurable_const
      · have e : φ r = fun z : (Fin d → ℝ) × (Fin d → ℝ) =>
            (∑ i, z.1 i * z.2 i) ^ 2 - (d : ℝ) := funext fun z => if_neg hr
        rw [e]
        fun_prop
    have hJ0 := hI.comp (hφ p) (hφ q)
    have hJ : IndepFun (xx p) (xx q) (gMat d) := hJ0
    have h5 : ∫ G, xx p G * xx q G ∂gMat d = (∫ G, xx p G ∂gMat d) * ∫ G, xx q G ∂gMat d :=
      hJ.integral_fun_mul_eq_mul_integral (measurable_xx p).aestronglyMeasurable
        (measurable_xx q).aestronglyMeasurable
    rw [h5, (xx_facts p).2.1, zero_mul]
    refine mul_nonneg ?_ hd0
    unfold cnt
    exact add_nonneg (add_nonneg (hn _) (hn _)) (add_nonneg (hn _) (hn _))
  · have hc : 1 ≤ cnt p q := by
      have n1 := hn (q.1 = p.1)
      have n2 := hn (q.1 = p.2)
      have n3 := hn (q.2 = p.1)
      have n4 := hn (q.2 = p.2)
      unfold cnt
      by_cases g1 : q.1 = p.1
      · rw [if_pos g1]
        linarith
      by_cases g2 : q.1 = p.2
      · rw [if_pos g2]
        linarith
      by_cases g3 : q.2 = p.1
      · rw [if_pos g3]
        linarith
      by_cases g4 : q.2 = p.2
      · rw [if_pos g4]
        linarith
      exact absurd ⟨g1, g2, g3, g4⟩ h
    obtain ⟨-, -, i1, v1⟩ := xx_facts p
    obtain ⟨-, -, i2, v2⟩ := xx_facts q
    have h6 : ∫ G, xx p G * xx q G ∂gMat d ≤
        ∫ G, (1 / 2 * xx p G ^ 2 + 1 / 2 * xx q G ^ 2) ∂gMat d := by
      have i3 : Integrable (fun G => 1 / 2 * xx p G ^ 2 + 1 / 2 * xx q G ^ 2) (gMat d) :=
        (i1.const_mul _).add (i2.const_mul _)
      refine integral_mono (xx_mul_int p q) i3 fun G => ?_
      change xx p G * xx q G ≤ 1 / 2 * xx p G ^ 2 + 1 / 2 * xx q G ^ 2
      nlinarith [sq_nonneg (xx p G - xx q G)]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul] at h6
    have h7 := mul_le_mul_of_nonneg_right hc hd0
    linarith

lemma sum_cnt (p : Fin d × Fin d) : ∑ q, cnt p q = 4 * (d : ℝ) := by
  have h1 : ∀ a : Fin d, ∑ c : Fin d, (if c = a then (1 : ℝ) else 0) = 1 := fun a => by simp
  have h2 : ∀ r : ℝ, ∑ _c : Fin d, r = d * r := fun r => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold cnt
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, h1, h2]
  have h3 : ∀ a : Fin d, ∑ x : Fin d, ∑ _y : Fin d, (if x = a then (1 : ℝ) else 0) = d := fun a => by
    rw [Finset.sum_comm]
    simp
  rw [h3, h3]
  ring

/-- **Variance of the off-diagonal part.** -/
lemma off_var : Integrable (fun G => (∑ p, xx p G) ^ 2) (gMat d) ∧
    ∫ G, (∑ p, xx p G) ^ 2 ∂gMat d ≤ 32 * (d : ℝ) ^ 5 := by
  have e : ∀ G : Fin d → Fin d → ℝ, (∑ p, xx p G) ^ 2 = ∑ p, ∑ q, xx p G * xx q G := by
    intro G
    rw [sq, Finset.sum_mul_sum]
  simp only [e]
  refine ⟨integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => xx_mul_int p q, ?_⟩
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => xx_mul_int p q]
  have h1 : ∀ p : Fin d × Fin d, ∫ G, ∑ q, xx p G * xx q G ∂gMat d ≤
      4 * (d : ℝ) * (8 * (d : ℝ) ^ 2) := by
    intro p
    rw [integral_finsetSum _ fun q _ => xx_mul_int p q, ← sum_cnt p, Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ => xx_cov p q
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Chebyshev for the off-diagonal part. -/
lemma off_tail (hd : 0 < d) {u : ℝ} (hu : 0 < u) :
    gMat d {G | u * (d : ℝ) ^ 3 ≤ |∑ p, xx p G|} ≤ ENNReal.ofReal (32 / (d * u ^ 2)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hI, hv⟩ := off_var (d := d)
  have h0 : 0 ≤ᵐ[gMat d] fun G => (∑ p, xx p G) ^ 2 := ae_of_all _ fun G => sq_nonneg _
  have h1 := mul_meas_ge_le_integral_of_nonneg h0 hI
    ((u * (d : ℝ) ^ 3) ^ 2)
  have hset : {G : Fin d → Fin d → ℝ | u * (d : ℝ) ^ 3 ≤ |∑ p, xx p G|} ⊆
      {G | (u * (d : ℝ) ^ 3) ^ 2 ≤ (∑ p, xx p G) ^ 2} := by
    intro G hG
    change (u * (d : ℝ) ^ 3) ^ 2 ≤ (∑ p, xx p G) ^ 2
    rw [← sq_abs (∑ p, xx p G)]
    exact pow_le_pow_left₀ (by positivity) hG 2
  have h2 : (gMat d).real {G | (u * (d : ℝ) ^ 3) ^ 2 ≤ (∑ p, xx p G) ^ 2} ≤
      32 / (d * u ^ 2) := by
    have h3 : 0 < (u * (d : ℝ) ^ 3) ^ 2 := by positivity
    have h4 : 32 / (d * u ^ 2) = 32 * (d : ℝ) ^ 5 / (u * (d : ℝ) ^ 3) ^ 2 := by
      rw [div_eq_div_iff (by positivity) h3.ne']
      ring
    rw [h4, le_div_iff₀ h3, mul_comm]
    exact h1.trans hv
  refine (measure_mono hset).trans ?_
  rw [← ofReal_measureReal (μ := gMat d) (measure_ne_top (gMat d) _)]
  exact ENNReal.ofReal_le_ofReal h2

/-! ### The diagonal terms, and the result -/

/-- The chi-square tail for all rows. -/
lemma row_tail (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    gMat d {G | ∃ a, u ≤ |ip G a a / d - 1|} ≤
      ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
  have hset : {G : Fin d → Fin d → ℝ | ∃ a, u ≤ |ip G a a / d - 1|} =
      rowsE ⁻¹' {x : B301.Cols d | ∃ j, u ≤ |‖x j‖ ^ 2 / d - 1|} := by
    ext G
    have h1 : ∀ a, ‖rowsE G a‖ ^ 2 = ip G a a := by
      intro a
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => sq (G a i)
    change (∃ a, u ≤ |ip G a a / d - 1|) ↔ ∃ a, u ≤ |‖rowsE G a‖ ^ 2 / d - 1|
    simp only [h1]
  rw [hset]
  refine (Measure.le_map_apply measurable_rowsE.aemeasurable _).trans ?_
  rw [map_rowsE]
  exact B301.diag_union hd hu hu1

lemma trace_sq (G : Fin d → Fin d → ℝ) :
    (gramS G * gramS G).trace = ∑ a, ∑ b, ip G a b ^ 2 := by
  have h1 : (gramS G * gramS G).trace =
      ∑ i, ∑ j, ∑ a, ∑ b, G a i * G a j * (G b i * G b j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gramS_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ a b, ip G a b ^ 2 = ∑ i, ∑ j, G a i * G a j * (G b i * G b j) := by
    intro a b
    rw [sq]
    unfold ip
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  simp only [h2]
  calc ∑ i, ∑ j, ∑ a, ∑ b, G a i * G a j * (G b i * G b j)
      = ∑ i, ∑ a, ∑ j, ∑ b, G a i * G a j * (G b i * G b j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, G a i * G a j * (G b i * G b j) := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, G a i * G a j * (G b i * G b j) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, G a i * G a j * (G b i * G b j) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- `tr (GᵀG)²` in terms of the centred off-diagonal sum and the row lengths. -/
lemma trace_split (G : Fin d → Fin d → ℝ) :
    ∑ a, ∑ b, ip G a b ^ 2 = ∑ p, xx p G + (d : ℝ) * (d * d - d) + ∑ a, ip G a a ^ 2 := by
  have h1 : ∀ a b, ip G a b ^ 2 =
      xx (a, b) G + ((d : ℝ) + if a = b then ip G a a ^ 2 - d else 0) := by
    intro a b
    have e : xx (a, b) G = if a = b then 0 else ip G a b ^ 2 - (d : ℝ) := rfl
    rw [e]
    by_cases h : a = b
    · rw [if_pos h, if_pos h]
      subst h
      ring
    · rw [if_neg h, if_neg h]
      ring
  have h2 : ∀ a, ∑ b, ((d : ℝ) + if a = b then ip G a a ^ 2 - d else 0) =
      (d * d - d) + ip G a a ^ 2 := by
    intro a
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
    ring
  have h3 : ∀ a, ∑ b, ip G a b ^ 2 = ∑ b, xx (a, b) G + ((d * d - d) + ip G a a ^ 2) :=
    fun a => (Finset.sum_congr rfl fun b _ => h1 a b).trans
      (by rw [Finset.sum_add_distrib, h2 a])
  have h4 : ∑ a, ∑ b, ip G a b ^ 2 =
      ∑ a, (∑ b, xx (a, b) G + ((d * d - d) + ip G a a ^ 2)) :=
    Finset.sum_congr rfl fun a _ => h3 a
  rw [h4, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Bridge C6.** For `W = GᵀG / d`, `|tr W² / d - 2| < 4 u + 1/d` up to probability
`32 / (d u²) + 2 d e^{-d u²/8}`. -/
theorem trace_two (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (Measure.pi fun _ : Fin d => gaussN d)
        {G | 4 * u + 1 / d ≤ |(gramS G * gramS G).trace / (d : ℝ) ^ 3 - 2|} ≤
      ENNReal.ofReal (32 / (d * u ^ 2)) +
        ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn : (d : ℝ) ≠ 0 := hd'.ne'
  have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
  have hsub : {G : Fin d → Fin d → ℝ |
        4 * u + 1 / d ≤ |(gramS G * gramS G).trace / (d : ℝ) ^ 3 - 2|} ⊆
      {G | u * (d : ℝ) ^ 3 ≤ |∑ p, xx p G|} ∪ {G | ∃ a, u ≤ |ip G a a / d - 1|} := by
    intro G hG
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hG' : 4 * u + 1 / d ≤ |(gramS G * gramS G).trace / (d : ℝ) ^ 3 - 2| := hG
    let y : Fin d → ℝ := fun a => (ip G a a / d) ^ 2 - 1
    have hy : ∀ a, |y a| ≤ 3 * u := by
      intro a
      have h3 := h2 a
      have h4 : y a = (ip G a a / d - 1) * ((ip G a a / d - 1) + 2) := by
        change (ip G a a / d) ^ 2 - 1 = _
        ring
      have h5 : |(ip G a a / d - 1) + 2| ≤ 3 :=
        (abs_add_le _ _).trans (by rw [abs_two]; linarith)
      rw [h4, abs_mul]
      calc |ip G a a / d - 1| * |ip G a a / d - 1 + 2| ≤ u * 3 :=
            mul_le_mul h3.le h5 (abs_nonneg _) hu.le
        _ = 3 * u := mul_comm _ _
    have h6 : (gramS G * gramS G).trace / (d : ℝ) ^ 3 - 2 =
        (∑ p, xx p G) / (d : ℝ) ^ 3 + (∑ a, y a) / d - 1 / d := by
      have h7 : ∑ a, y a = (∑ a, ip G a a ^ 2) / (d : ℝ) ^ 2 - d := by
        change ∑ a, ((ip G a a / d) ^ 2 - 1) = _
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_div]
        simp only [div_pow]
      rw [trace_sq, trace_split, h7]
      field_simp
      ring
    have h8 : |(∑ p, xx p G) / (d : ℝ) ^ 3| < u := by
      rw [abs_div, abs_of_pos hd3, div_lt_iff₀ hd3]
      exact h1
    have h9 : |(∑ a, y a) / d| ≤ 3 * u := by
      rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun a _ => hy a).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h10 : 0 < 1 / (d : ℝ) := by positivity
    rw [h6] at hG'
    have h11 : |(∑ p, xx p G) / (d : ℝ) ^ 3 + (∑ a, y a) / d - 1 / d| < 4 * u + 1 / d := by
      obtain ⟨a1, a2⟩ := abs_lt.1 h8
      obtain ⟨b1, b2⟩ := abs_le.1 h9
      rw [abs_lt]
      constructor <;> linarith
    exact absurd hG' (not_le.2 h11)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (off_tail hd hu) (row_tail hd hu hu1)))

end B301Sharp

#print axioms B301Sharp.trace_two
