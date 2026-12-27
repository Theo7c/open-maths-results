/- PORT to Lean 4.34.1 of `B301Sharp/ChaosFour.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge C3, part 1: the fourth moment of a Gaussian quadratic form.
`E (gᵀ B g)^4 ≤ 8 (60 + t^4)` for symmetric `B` with `∑ B_ij² ≤ 1` and `|tr B| ≤ t`. -/
import B301.ProbLaw
import B301Sharp.HaarStep
import B301Sharp.GapCriterion

open MeasureTheory ProbabilityTheory Finset Matrix B301
open scoped ENNReal NNReal BigOperators

namespace B301Sharp

/-! ### Copied from `B301/ProbResolvent.lean` and `B301/Deterministic.lean` of the same package -/

lemma integrable_gaussian_iff {f : ℝ → ℝ} :
    Integrable f γ ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) volume := by
  rw [pl_gamma_eq,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, smul_eq_mul]

lemma hasDerivAt_gaussianPDFReal (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  rw [gaussianPDFReal_def]
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    have h0 := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
    refine HasDerivAt.congr_deriv (f := fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) h0 ?_
    simp only [NNReal.coe_one, id]
    norm_num
    ring
  refine HasDerivAt.congr_deriv (h.exp.const_mul (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹) ?_
  simp only
  ring

/-- One-variable Gaussian integration by parts. -/
lemma gaussian_ibp {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hxf : Integrable (fun x => x * f x) γ) (hf' : Integrable f' γ) (hfi : Integrable f γ) :
    ∫ x, x * f x ∂γ = ∫ x, f' x ∂γ := by
  have h1 := integrable_gaussian_iff.mp hxf
  have h2 := integrable_gaussian_iff.mp hf'
  have h3 := integrable_gaussian_iff.mp hfi
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := f') (v := gaussianPDFReal 0 1)
    (v' := fun x => -(x * gaussianPDFReal 0 1 x))
    (fun x _ => hf x) (fun x _ => hasDerivAt_gaussianPDFReal x)
    (by refine h1.neg.congr (ae_of_all _ fun x => ?_); simp; ring)
    (by refine h2.congr (ae_of_all _ fun x => ?_); simp; ring)
    (by refine h3.congr (ae_of_all _ fun x => ?_); simp; ring)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * f x)
      = -∫ x, f x * -(x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]; congr 1; ext x; ring
  rw [e1, key, neg_neg]
  congr 1; ext x; ring

lemma det_diagonalize {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHermitian) :
    ∃ P : Matrix (Fin d) (Fin d) ℝ, Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
      W = P * Matrix.diagonal hW.eigenvalues * Pᵀ := by
  have hs : star (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) =
      (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  refine ⟨(hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ), ?_, ?_, ?_⟩
  · rw [← hs]
    exact Unitary.coe_star_mul_self hW.eigenvectorUnitary
  · rw [← hs]
    exact Unitary.coe_mul_star_self hW.eigenvectorUnitary
  · have h := hW.spectral_theorem
    have hid : (RCLike.ofReal ∘ hW.eigenvalues : Fin d → ℝ) = hW.eigenvalues := by
      funext i
      simp
    calc W = Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues)) := h
      _ = (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
          Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) *
          star (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) :=
        Unitary.conjStarAlgAut_apply _ _
      _ = _ := by rw [hs, hid]

/-! ### Moments of one Gaussian -/

/-- The standard Gaussian measure on the line. -/
noncomputable abbrev g01 : Measure ℝ := gaussianReal 0 1

lemma integrable_g01_pow (n : ℕ) : Integrable (fun z : ℝ => z ^ n) g01 := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) n (by simp)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).mp ?_
  refine h.congr (ae_of_all _ fun z => ?_)
  simp [norm_pow]

lemma g01_rec (n : ℕ) : ∫ z, z ^ (n + 2) ∂g01 = ((n : ℝ) + 1) * ∫ z, z ^ n ∂g01 := by
  have h := gaussian_ibp (f := fun z : ℝ => z ^ (n + 1)) (f' := fun z => ((n : ℝ) + 1) * z ^ n)
    (fun x => by simpa using hasDerivAt_pow (n + 1) x)
    ((integrable_g01_pow (n + 2)).congr (ae_of_all _ fun z => by ring))
    ((integrable_g01_pow n).const_mul _) (integrable_g01_pow (n + 1))
  have h4 : ∫ z, z ^ (n + 2) ∂g01 = ∫ z, z * z ^ (n + 1) ∂g01 := by
    congr 1
    funext z
    ring
  rw [h4, ← integral_const_mul]
  exact h

lemma g01_two : ∫ z, z ^ 2 ∂g01 = 1 := by
  have h := g01_rec 0
  have h0 : ∫ z : ℝ, z ^ 0 ∂g01 = 1 := by simp
  rw [h0] at h
  simpa using h

lemma g01_four : ∫ z, z ^ 4 ∂g01 = 3 := by
  have h := g01_rec 2
  rw [g01_two] at h
  norm_num at h
  exact h

lemma g01_six : ∫ z, z ^ 6 ∂g01 = 15 := by
  have h := g01_rec 4
  rw [g01_four] at h
  norm_num at h
  exact h

lemma g01_eight : ∫ z, z ^ 8 ∂g01 = 105 := by
  have h := g01_rec 6
  rw [g01_six] at h
  norm_num at h
  exact h

/-! ### The centred square -/

lemma integrable_csq (c : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ => (c * (z ^ 2 - 1)) ^ k) g01 := by
  have h1 : (fun z : ℝ => (c * (z ^ 2 - 1)) ^ k) = fun z : ℝ =>
      ∑ m ∈ range (k + 1), (c ^ k * (-1) ^ (k - m) * (k.choose m : ℝ)) * z ^ (2 * m) := by
    funext z
    rw [mul_pow, sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_mul]
    ring
  rw [h1]
  exact integrable_finsetSum _ fun m _ => (integrable_g01_pow (2 * m)).const_mul _

lemma csq_one (c : ℝ) : ∫ z, c * (z ^ 2 - 1) ∂g01 = 0 := by
  rw [integral_const_mul, integral_sub (integrable_g01_pow 2) (integrable_const _), g01_two]
  simp

lemma csq_two (c : ℝ) : ∫ z, (c * (z ^ 2 - 1)) ^ 2 ∂g01 = 2 * c ^ 2 := by
  have i4 := integrable_g01_pow 4
  have i2 := (integrable_g01_pow 2).const_mul 2
  have h1 : (fun z : ℝ => (c * (z ^ 2 - 1)) ^ 2) =
      fun z : ℝ => c ^ 2 * (z ^ 4 - 2 * z ^ 2 + 1) := by
    funext z
    ring
  have h2 : ∫ z : ℝ, (z ^ 4 - 2 * z ^ 2 + 1) ∂g01 = 2 := by
    have j1 : Integrable (fun z : ℝ => z ^ 4 - 2 * z ^ 2) g01 := i4.sub i2
    rw [integral_add j1 (integrable_const _), integral_sub i4 i2, integral_const_mul,
      g01_four, g01_two]
    norm_num
  rw [h1, integral_const_mul, h2]
  ring

lemma csq_four (c : ℝ) : ∫ z, (c * (z ^ 2 - 1)) ^ 4 ∂g01 = 60 * c ^ 4 := by
  have i8 := integrable_g01_pow 8
  have i6 := (integrable_g01_pow 6).const_mul 4
  have i4 := (integrable_g01_pow 4).const_mul 6
  have i2 := (integrable_g01_pow 2).const_mul 4
  have h1 : (fun z : ℝ => (c * (z ^ 2 - 1)) ^ 4) =
      fun z : ℝ => c ^ 4 * (z ^ 8 - 4 * z ^ 6 + 6 * z ^ 4 - 4 * z ^ 2 + 1) := by
    funext z
    ring
  have h2 : ∫ z : ℝ, (z ^ 8 - 4 * z ^ 6 + 6 * z ^ 4 - 4 * z ^ 2 + 1) ∂g01 = 60 := by
    have j1 : Integrable (fun z : ℝ => z ^ 8 - 4 * z ^ 6) g01 := i8.sub i6
    have j2 : Integrable (fun z : ℝ => z ^ 8 - 4 * z ^ 6 + 6 * z ^ 4) g01 := j1.add i4
    have j3 : Integrable (fun z : ℝ => z ^ 8 - 4 * z ^ 6 + 6 * z ^ 4 - 4 * z ^ 2) g01 := j2.sub i2
    rw [integral_add j3 (integrable_const _), integral_sub j2 i2, integral_add j1 i4,
      integral_sub i8 i6,
      integral_const_mul, integral_const_mul, integral_const_mul, g01_eight, g01_six, g01_four,
      g01_two]
    norm_num
  rw [h1, integral_const_mul, h2]
  ring

/-! ### Powers of a sum of two independent variables -/

section prod

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a : α → ℝ} {b : β → ℝ}

lemma integrable_add_pow (ha : ∀ k, Integrable (fun x => a x ^ k) μ)
    (hb : ∀ k, Integrable (fun y => b y ^ k) ν) (k : ℕ) :
    Integrable (fun p : α × β => (a p.1 + b p.2) ^ k) (μ.prod ν) := by
  simp only [add_pow]
  exact integrable_finsetSum _ fun m _ => ((ha m).mul_prod (hb (k - m))).mul_const _

lemma integral_add_pow (ha : ∀ k, Integrable (fun x => a x ^ k) μ)
    (hb : ∀ k, Integrable (fun y => b y ^ k) ν) (k : ℕ) :
    ∫ p : α × β, (a p.1 + b p.2) ^ k ∂(μ.prod ν) =
      ∑ m ∈ range (k + 1), (∫ x, a x ^ m ∂μ) * (∫ y, b y ^ (k - m) ∂ν) * (k.choose m : ℝ) := by
  simp only [add_pow]
  rw [integral_finsetSum _ fun m _ => ((ha m).mul_prod (hb (k - m))).mul_const _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_mul_const]
  exact congrArg (· * (k.choose m : ℝ))
    (integral_prod_mul (fun x => a x ^ m) (fun y => b y ^ (k - m)))

/-- First, second and fourth moment for centred `a`, `b`. -/
lemma moments_add (ha : ∀ k, Integrable (fun x => a x ^ k) μ)
    (hb : ∀ k, Integrable (fun y => b y ^ k) ν) (ha1 : ∫ x, a x ∂μ = 0) (hb1 : ∫ y, b y ∂ν = 0) :
    (∫ p : α × β, (a p.1 + b p.2) ∂(μ.prod ν) = 0) ∧
    (∫ p : α × β, (a p.1 + b p.2) ^ 2 ∂(μ.prod ν) = ∫ x, a x ^ 2 ∂μ + ∫ y, b y ^ 2 ∂ν) ∧
    (∫ p : α × β, (a p.1 + b p.2) ^ 4 ∂(μ.prod ν) =
      ∫ x, a x ^ 4 ∂μ + 6 * (∫ x, a x ^ 2 ∂μ) * (∫ y, b y ^ 2 ∂ν) + ∫ y, b y ^ 4 ∂ν) := by
  have a0 : ∫ x, a x ^ 0 ∂μ = 1 := by simp
  have b0 : ∫ y, b y ^ 0 ∂ν = 1 := by simp
  have a1 : ∫ x, a x ^ 1 ∂μ = 0 := by simpa only [pow_one] using ha1
  have b1 : ∫ y, b y ^ 1 ∂ν = 0 := by simpa only [pow_one] using hb1
  have c3 : Nat.choose 4 2 = 6 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := integral_add_pow ha hb 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    rw [show 1 - 0 = 1 from rfl, show 1 - 1 = 0 from rfl, a0, a1, b0, b1] at h
    simpa using h
  · have h := integral_add_pow ha hb 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at h
    rw [show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, a0, a1, b0, b1,
      Nat.choose_zero_right, Nat.choose_self] at h
    rw [h]
    push_cast
    ring
  · have h := integral_add_pow ha hb 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
    rw [show 4 - 0 = 4 from rfl, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
      show 4 - 3 = 1 from rfl, show 4 - 4 = 0 from rfl, a0, a1, b0, b1, c3,
      Nat.choose_zero_right, Nat.choose_self] at h
    rw [h]
    push_cast
    ring

end prod

/-! ### The centred chaos -/

/-- `∑ ν_l (g_l² - 1)`. -/
def chaos {n : ℕ} (ν g : Fin n → ℝ) : ℝ := ∑ l, ν l * (g l ^ 2 - 1)

lemma chaos_succ {n : ℕ} (ν g : Fin (n + 1) → ℝ) :
    chaos ν g = ν 0 * (g 0 ^ 2 - 1) + chaos (fun i => ν i.succ) (fun i => g i.succ) :=
  Fin.sum_univ_succ _

lemma chaos_mp (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      (gaussN (n + 1)) (g01.prod (gaussN n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0

lemma chaos_comp {n : ℕ} (ν : Fin (n + 1) → ℝ) (g : Fin (n + 1) → ℝ) :
    chaos ν g = (fun p : ℝ × (Fin n → ℝ) => ν 0 * (p.1 ^ 2 - 1) + chaos (fun i => ν i.succ) p.2)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 g) := by
  rw [chaos_succ]
  rfl

theorem integrable_chaos : ∀ {n : ℕ} (ν : Fin n → ℝ) (k : ℕ),
    Integrable (fun g => chaos ν g ^ k) (gaussN n)
  | 0, ν, k => by
    have h : (fun g : Fin 0 → ℝ => chaos ν g ^ k) = fun _ => (0 : ℝ) ^ k := by
      funext g
      simp [chaos]
    rw [h]
    exact integrable_const _
  | n + 1, ν, k => by
    have h1 := integrable_add_pow (μ := g01) (ν := gaussN n)
      (a := fun z : ℝ => ν 0 * (z ^ 2 - 1)) (b := fun g => chaos (fun i => ν i.succ) g)
      (fun k => integrable_csq (ν 0) k) (fun k => integrable_chaos (fun i => ν i.succ) k) k
    have h2 := ((chaos_mp n).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h1
    refine h2.congr (ae_of_all _ fun g => ?_)
    change _ = chaos ν g ^ k
    rw [chaos_comp]
    rfl

theorem chaos_moments : ∀ {n : ℕ} (ν : Fin n → ℝ),
    (∫ g, chaos ν g ∂gaussN n = 0) ∧
    (∫ g, chaos ν g ^ 2 ∂gaussN n = 2 * ∑ l, ν l ^ 2) ∧
    (∫ g, chaos ν g ^ 4 ∂gaussN n = 12 * (∑ l, ν l ^ 2) ^ 2 + 48 * ∑ l, ν l ^ 4)
  | 0, ν => by
    have h : ∀ g : Fin 0 → ℝ, chaos ν g = 0 := fun g => by simp [chaos]
    simp [h]
  | n + 1, ν => by
    obtain ⟨i1, i2, i4⟩ := chaos_moments fun i : Fin n => ν i.succ
    have hb1 : ∫ g, chaos (fun i => ν i.succ) g ∂gaussN n = 0 := i1
    obtain ⟨m1, m2, m4⟩ := moments_add (μ := g01) (ν := gaussN n)
      (a := fun z : ℝ => ν 0 * (z ^ 2 - 1)) (b := fun g => chaos (fun i => ν i.succ) g)
      (fun k => integrable_csq (ν 0) k) (fun k => integrable_chaos (fun i => ν i.succ) k)
      (csq_one (ν 0)) hb1
    have key : ∀ F : ℝ → ℝ, ∫ g, F (chaos ν g) ∂gaussN (n + 1) =
        ∫ p : ℝ × (Fin n → ℝ), F (ν 0 * (p.1 ^ 2 - 1) + chaos (fun i => ν i.succ) p.2)
          ∂(g01.prod (gaussN n)) := by
      intro F
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun g => ?_)) ((chaos_mp n).integral_comp'
        (fun p : ℝ × (Fin n → ℝ) => F (ν 0 * (p.1 ^ 2 - 1) + chaos (fun i => ν i.succ) p.2)))
      exact congrArg F (chaos_comp ν g)
    refine ⟨?_, ?_, ?_⟩
    · exact (key fun x => x).trans m1
    · refine ((key fun x => x ^ 2).trans m2).trans ?_
      rw [csq_two, i2, Fin.sum_univ_succ]
      ring
    · refine ((key fun x => x ^ 4).trans m4).trans ?_
      rw [csq_two, csq_four, i2, i4, Fin.sum_univ_succ, Fin.sum_univ_succ (fun l => ν l ^ 4)]
      ring

/-- Fourth moment of the centred chaos. -/
lemma chaos_four_le {n : ℕ} (ν : Fin n → ℝ) (h : ∑ l, ν l ^ 2 ≤ 1) :
    ∫ g, chaos ν g ^ 4 ∂gaussN n ≤ 60 := by
  rw [(chaos_moments ν).2.2]
  have h0 : 0 ≤ ∑ l, ν l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ l, ν l ^ 4 ≤ ∑ l, ν l ^ 2 := by
    refine Finset.sum_le_sum fun l _ => ?_
    have h2 : ν l ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun l => ν l ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)).trans h
    nlinarith [sq_nonneg (ν l)]
  have h3 : (∑ l, ν l ^ 2) ^ 2 ≤ 1 := pow_le_one₀ h0 h
  linarith

/-! ### Quadratic forms -/

lemma add_pow_four_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

/-- `∑ e_l h_l²` in the eigenbasis. -/
lemma diag_four {n : ℕ} (e : Fin n → ℝ) {t : ℝ} (h2 : ∑ l, e l ^ 2 ≤ 1) (ht : |∑ l, e l| ≤ t) :
    ∫⁻ h, ENNReal.ofReal ((∑ l, e l * h l ^ 2) ^ 4) ∂gaussN n ≤
      ENNReal.ofReal (8 * (60 + t ^ 4)) := by
  have hT : (∑ l, e l) ^ 4 ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 4
    rwa [Even.pow_abs (by decide)] at h
  have hI : Integrable (fun h => 8 * (chaos e h ^ 4 + t ^ 4)) (gaussN n) :=
    ((integrable_chaos e 4).add (integrable_const _)).const_mul _
  have hp : ∀ h : Fin n → ℝ, (∑ l, e l * h l ^ 2) ^ 4 ≤ 8 * (chaos e h ^ 4 + t ^ 4) := by
    intro h
    have e1 : ∑ l, e l * h l ^ 2 = chaos e h + ∑ l, e l := by
      unfold chaos
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1]
    have h3 := add_pow_four_le (chaos e h) (∑ l, e l)
    linarith
  calc ∫⁻ h, ENNReal.ofReal ((∑ l, e l * h l ^ 2) ^ 4) ∂gaussN n
      ≤ ∫⁻ h, ENNReal.ofReal (8 * (chaos e h ^ 4 + t ^ 4)) ∂gaussN n :=
        lintegral_mono fun h => ENNReal.ofReal_le_ofReal (hp h)
    _ = ENNReal.ofReal (∫ h, 8 * (chaos e h ^ 4 + t ^ 4) ∂gaussN n) :=
        (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun h => by positivity)).symm
    _ ≤ ENNReal.ofReal (8 * (60 + t ^ 4)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 := chaos_four_le e h2
        have h5 : ∫ _h : Fin n → ℝ, t ^ 4 ∂gaussN n = t ^ 4 := by simp
        rw [integral_const_mul, integral_add (integrable_chaos e 4) (integrable_const _), h5]
        linarith

/-- **Fourth moment of a Gaussian quadratic form.** -/
theorem quad_four {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ = B) {t : ℝ}
    (h2 : ∑ i, ∑ j, B i j ^ 2 ≤ 1) (ht : |B.trace| ≤ t) :
    ∫⁻ g, ENNReal.ofReal ((g ⬝ᵥ B *ᵥ g) ^ 4) ∂gaussN n ≤ ENNReal.ofReal (8 * (60 + t ^ 4)) := by
  have hH : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB
  obtain ⟨P, hP, hP', hBP⟩ := det_diagonalize hH
  set e := hH.eigenvalues with he
  have hd : Pᵀ * B * P = Matrix.diagonal e := by
    have h1 : Pᵀ * (P * Matrix.diagonal e * Pᵀ) * P =
        (Pᵀ * P) * Matrix.diagonal e * (Pᵀ * P) := by
      simp only [Matrix.mul_assoc]
    calc Pᵀ * B * P = Pᵀ * (P * Matrix.diagonal e * Pᵀ) * P := by rw [← hBP]
      _ = Matrix.diagonal e := by rw [h1, hP, Matrix.one_mul, Matrix.mul_one]
  have hs : ∑ l, e l ^ 2 ≤ 1 := by
    have h1 := sum_sq_conj hP' B
    rw [hd] at h1
    have h3 : ∑ i, ∑ j, (Matrix.diagonal e : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 =
        ∑ l, e l ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq]
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
        norm_num
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [← h3, h1]
    exact h2
  have htr : ∑ l, e l = B.trace := by
    have h1 : (Pᵀ * B * P).trace = B.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP', Matrix.one_mul]
    rw [← h1, hd, Matrix.trace_diagonal]
  have hq : ∀ g : Fin n → ℝ, g ⬝ᵥ B *ᵥ g = ∑ l, e l * (Pᵀ *ᵥ g) l ^ 2 := by
    intro g
    have h1 : B *ᵥ g = P *ᵥ (Matrix.diagonal e *ᵥ (Pᵀ *ᵥ g)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hBP]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    unfold dotProduct
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_diagonal]
    ring
  have hU : (Pᵀ)ᵀ * Pᵀ = 1 := by rw [Matrix.transpose_transpose, hP']
  have hm : Measurable fun h : Fin n → ℝ => ENNReal.ofReal ((∑ l, e l * h l ^ 2) ^ 4) := by
    fun_prop
  have h1 := lintegral_rot hU hm
  calc ∫⁻ g, ENNReal.ofReal ((g ⬝ᵥ B *ᵥ g) ^ 4) ∂gaussN n
      = ∫⁻ g, ENNReal.ofReal ((∑ l, e l * (Pᵀ *ᵥ g) l ^ 2) ^ 4) ∂gaussN n :=
        lintegral_congr fun g => by rw [hq g]
    _ = ∫⁻ h, ENNReal.ofReal ((∑ l, e l * h l ^ 2) ^ 4) ∂gaussN n := h1
    _ ≤ _ := diag_four e hs (by rw [htr]; exact ht)

end B301Sharp

#print axioms B301Sharp.quad_four
