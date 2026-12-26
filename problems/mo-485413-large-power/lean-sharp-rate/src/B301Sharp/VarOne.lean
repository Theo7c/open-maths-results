/- Bridge C6 in the form used by F4 ("ṽ → 1", section 4 of C-SUFFICES-F3-F4-20261226.md).
`ṽ` is `v = tr W² / d - (tr W / d)²` with the smallest eigenvalue of `W` replaced by the second
smallest. On the event that all eigenvalues of `W = GᵀG / d` are at most 36, `E |ṽ - 1| → 0`.
Everything under the integral is a function of `b = (μ₂, …, μ_d) = tl (eigG _ G)`. -/
import B301Sharp.TraceTwo
import B301Sharp.GapLaw

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {d m : ℕ}

/-! ### The quantities -/

/-- `v` of a list of eigenvalues, written exactly as in `A_two`. -/
noncomputable def varL (l : Fin d → ℝ) : ℝ := (∑ k, l k ^ 2) / d - ((∑ k, l k) / d) ^ 2

/-- The eigenvalues of `W` with the smallest replaced by the second smallest, from the unscaled
`b = (μ₂, μ₃, …)`. -/
noncomputable def lTil (b : Fin (m + 1) → ℝ) : Fin (m + 1 + 1) → ℝ :=
  fun j => (Fin.cons (b 0) b : Fin (m + 1 + 1) → ℝ) j / ((m + 1 + 1 : ℕ) : ℝ)

/-- The integrand: `|ṽ - 1|` where all eigenvalues of `W` are at most 36, and 0 elsewhere. -/
noncomputable def varErr (b : Fin (m + 1) → ℝ) : ℝ≥0∞ :=
  {b : Fin (m + 1) → ℝ | ∀ j, b j ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)}.indicator
    (fun b => ENNReal.ofReal |varL (lTil b) - 1|) b

/-- `lTil` is the `Function.update` used in `X0`, `Atilde` and `etilde`. -/
lemma lTil_tl (μ : Fin (m + 1 + 1) → ℝ) :
    lTil (tl μ) = Function.update (fun j => μ j / ((m + 1 + 1 : ℕ) : ℝ)) 0
      (μ (Fin.succ 0) / ((m + 1 + 1 : ℕ) : ℝ)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    rfl

lemma varL_lTil (b : Fin (m + 1) → ℝ) :
    varL (lTil b) = (b 0 ^ 2 + ∑ j, b j ^ 2) / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 + 1 : ℕ) : ℝ) -
      ((b 0 + ∑ j, b j) / ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) ^ 2 := by
  have e1 : ∑ k, lTil b k = (b 0 + ∑ j, b j) / ((m + 1 + 1 : ℕ) : ℝ) := by
    change ∑ k, (Fin.cons (b 0) b : Fin (m + 1 + 1) → ℝ) k / ((m + 1 + 1 : ℕ) : ℝ) = _
    rw [← Finset.sum_div, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have e2 : ∑ k, lTil b k ^ 2 = (b 0 ^ 2 + ∑ j, b j ^ 2) / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    have h : ∀ k, lTil b k ^ 2 = (Fin.cons (b 0) b : Fin (m + 1 + 1) → ℝ) k ^ 2 /
        ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := fun k => div_pow _ _ _
    rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.sum_div, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  unfold varL
  rw [e1, e2]

lemma measurable_varErr : Measurable (varErr : (Fin (m + 1) → ℝ) → ℝ≥0∞) := by
  have h1 : Measurable fun b : Fin (m + 1) → ℝ => varL (lTil b) - 1 := by
    simp only [varL_lTil]
    fun_prop
  have h2 : Measurable fun b : Fin (m + 1) → ℝ => ENNReal.ofReal |varL (lTil b) - 1| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp h1)
  have h3 : MeasurableSet
      {b : Fin (m + 1) → ℝ | ∀ j, b j ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)} := by
    have e : {b : Fin (m + 1) → ℝ | ∀ j, b j ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)} =
        ⋂ j, {b : Fin (m + 1) → ℝ | b j ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)} := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
  exact h2.indicator h3

/-! ### Sums over the eigenvalues are traces -/

lemma gramS_psd (G : Fin d → Fin d → ℝ) : (gramS G).PosSemidef := by
  have h : gramS G = (Matrix.of G)ᴴ * Matrix.of G := by
    ext i j
    rw [gramS_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma specL_equiv {M : Matrix (Fin d) (Fin d) ℝ} (h : M.IsHermitian) :
    ∃ e : Fin d ≃ Fin d, ∀ j, specL M j = h.eigenvalues (e j) := by
  let e : Fin d ≃ Fin d := (finCongr (Fintype.card_fin d).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  refine ⟨e, fun j => ?_⟩
  have h1 : h.eigenvalues (e j) = h.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm j) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [specL_of_herm h]
  exact h1.symm

lemma eigG_nonneg (G : Fin d → Fin d → ℝ) (j : Fin d) : 0 ≤ eigG (le_refl d) G j := by
  obtain ⟨e, he⟩ := specL_equiv (gramS_psd G).isHermitian
  have h1 : eigG (le_refl d) G j = specL (gramS G) (Fin.castLE (le_refl d) (Fin.rev j)) := rfl
  rw [h1, he]
  exact (gramS_psd G).eigenvalues_nonneg _

lemma sum_eigG (G : Fin d → Fin d → ℝ) (f : ℝ → ℝ) :
    ∑ j, f (eigG (le_refl d) G j) =
      ∑ j, f ((gramS_psd G).isHermitian.eigenvalues j) := by
  obtain ⟨e, he⟩ := specL_equiv (gramS_psd G).isHermitian
  have h1 : ∀ j, f (eigG (le_refl d) G j) = f (specL (gramS G) (Fin.revPerm j)) := fun _ => rfl
  have h2 : ∑ j : Fin d, f (specL (gramS G) (Fin.revPerm j)) = ∑ j, f (specL (gramS G) j) :=
    Equiv.sum_comp Fin.revPerm fun j => f (specL (gramS G) j)
  have h3 : ∑ j, f (specL (gramS G) j) =
      ∑ j, f ((gramS_psd G).isHermitian.eigenvalues j) := by
    simp only [he]
    exact Equiv.sum_comp e fun j => f ((gramS_psd G).isHermitian.eigenvalues j)
  exact (Finset.sum_congr rfl fun j _ => h1 j).trans (h2.trans h3)

/-- `∑ μ_j = tr GᵀG` and `∑ μ_j² = tr (GᵀG)²`. -/
theorem sums_eigG (G : Fin d → Fin d → ℝ) :
    ∑ j, eigG (le_refl d) G j = (gramS G).trace ∧
      ∑ j, eigG (le_refl d) G j ^ 2 = (gramS G * gramS G).trace := by
  obtain ⟨P, hP, -, hBP⟩ := B301.det_diagonalize (gramS_psd G).isHermitian
  have s1 := sum_eigG G fun x => x
  have s2 := sum_eigG G fun x => x ^ 2
  generalize (gramS_psd G).isHermitian.eigenvalues = e at hBP s1 s2
  have htr : ∀ D : Matrix (Fin d) (Fin d) ℝ, (P * D * Pᵀ).trace = D.trace := by
    intro D
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hsq : (P * Matrix.diagonal e * Pᵀ) * (P * Matrix.diagonal e * Pᵀ) =
      P * (Matrix.diagonal e * Matrix.diagonal e) * Pᵀ := by
    calc (P * Matrix.diagonal e * Pᵀ) * (P * Matrix.diagonal e * Pᵀ)
        = P * Matrix.diagonal e * (Pᵀ * P) * (Matrix.diagonal e * Pᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal e * Matrix.diagonal e) * Pᵀ := by
          rw [hP, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  constructor
  · have h1 : (gramS G).trace = ∑ j, e j := by
      rw [hBP, htr, Matrix.trace_diagonal]
    exact s1.trans h1.symm
  · have h1 : (gramS G * gramS G).trace = ∑ j, e j ^ 2 := by
      rw [hBP, hsq, htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun j _ => (sq (e j)).symm
    exact s2.trans h1.symm

lemma eigG_zero_le (G : Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ) (j : Fin (m + 1 + 1)) :
    eigG (le_refl (m + 1 + 1)) G 0 ≤ eigG (le_refl (m + 1 + 1)) G j := by
  have h1 : Fin.castLE (le_refl (m + 1 + 1)) (Fin.rev j) ≤
      Fin.castLE (le_refl (m + 1 + 1)) (Fin.rev 0) := by
    rw [Fin.le_def]
    exact Fin.le_def.1 (Fin.rev_le_rev.2 (Fin.zero_le j))
  exact specL_antitone (gramS_psd G).isHermitian h1

/-! ### The deterministic estimate -/

/-- The arithmetic, with `t = tr W / d`, `q = tr W² / d`, primes for the modified eigenvalues and
`r = 1 / d`. -/
lemma var_abs {t t' q q' r : ℝ} (hr : 0 ≤ r) (r2 : 0 ≤ t) (r3 : t ≤ 36) (t2 : 0 ≤ t')
    (t3 : t' ≤ 36) (q2 : 0 ≤ q') (q3 : q' ≤ 1296) (d1 : |t' - t| ≤ 36 * r)
    (d2 : |q' - q| ≤ 1296 * r) :
    |q' - t' ^ 2 - 1| ≤ 1297 ∧
    ∀ u : ℝ, u ≤ 1 → |t - 1| ≤ u → |q - 2| ≤ 4 * u + r →
      |q' - t' ^ 2 - 1| ≤ 7 * u + 3889 * r := by
  constructor
  · have h1 : t' ^ 2 ≤ 36 ^ 2 := pow_le_pow_left₀ t2 t3 2
    have h2 : 0 ≤ t' ^ 2 := sq_nonneg t'
    rw [abs_le]
    constructor <;> linarith
  · intro u hu1 ht hq
    have hu : 0 ≤ u := (abs_nonneg _).trans ht
    have h1 : |t' ^ 2 - t ^ 2| ≤ 2592 * r := by
      have e : t' ^ 2 - t ^ 2 = (t' - t) * (t' + t) := by ring
      have h : |t' + t| ≤ 72 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [e, abs_mul]
      calc |t' - t| * |t' + t| ≤ 36 * r * 72 :=
            mul_le_mul d1 h (abs_nonneg _) (by positivity)
        _ = 2592 * r := by ring
    have h2 : |t ^ 2 - 1| ≤ 3 * u := by
      have e : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
      have h : |t + 1| ≤ 3 := by
        have h' := abs_le.1 ht
        exact abs_le.2 ⟨by linarith, by linarith [h'.2]⟩
      rw [e, abs_mul]
      calc |t - 1| * |t + 1| ≤ u * 3 := mul_le_mul ht h (abs_nonneg _) hu
        _ = 3 * u := mul_comm _ _
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    obtain ⟨c1, c2⟩ := abs_le.1 d2
    obtain ⟨e1, e2⟩ := abs_le.1 hq
    rw [abs_le]
    constructor <;> linarith

/-- Replacing `a` by `b` in the two sums. `S`, `Q` are the sums over the other eigenvalues. -/
lemma var_num {D a b S Q : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (ha' : a ≤ 36 * D) (hb : 0 ≤ b)
    (hb' : b ≤ 36 * D) (s0 : 0 ≤ a + S) (s1 : a + S ≤ 36 * D * D) (t0 : 0 ≤ b + S)
    (t1 : b + S ≤ 36 * D * D) (q0 : 0 ≤ b ^ 2 + Q) (q1 : b ^ 2 + Q ≤ 1296 * D * D ^ 2) :
    |(b ^ 2 + Q) / D ^ 2 / D - ((b + S) / D / D) ^ 2 - 1| ≤ 1297 ∧
    ∀ u : ℝ, u ≤ 1 → |(a + S) / D / D - 1| ≤ u →
      |(a ^ 2 + Q) / D ^ 2 / D - 2| ≤ 4 * u + 1 / D →
      |(b ^ 2 + Q) / D ^ 2 / D - ((b + S) / D / D) ^ 2 - 1| ≤ 7 * u + 3889 * (1 / D) := by
  have hD2 : 0 < D ^ 2 := by positivity
  have hDn : D ≠ 0 := hD.ne'
  have et : (b + S) / D / D - (a + S) / D / D = (b - a) / D / D := by ring
  have ez : (b ^ 2 + Q) / D ^ 2 / D - (a ^ 2 + Q) / D ^ 2 / D = (b ^ 2 - a ^ 2) / D ^ 2 / D := by
    ring
  have t2 : 0 ≤ (b + S) / D / D := div_nonneg (div_nonneg t0 hD.le) hD.le
  have t3 : (b + S) / D / D ≤ 36 := by
    rw [div_le_iff₀ hD, div_le_iff₀ hD]
    exact t1
  have r2 : 0 ≤ (a + S) / D / D := div_nonneg (div_nonneg s0 hD.le) hD.le
  have r3 : (a + S) / D / D ≤ 36 := by
    rw [div_le_iff₀ hD, div_le_iff₀ hD]
    exact s1
  have q2 : 0 ≤ (b ^ 2 + Q) / D ^ 2 / D := div_nonneg (div_nonneg q0 hD2.le) hD.le
  have q3 : (b ^ 2 + Q) / D ^ 2 / D ≤ 1296 := by
    rw [div_le_iff₀ hD, div_le_iff₀ hD2]
    exact q1
  have d1 : |(b - a) / D / D| ≤ 36 * (1 / D) := by
    have h1 : |b - a| ≤ 36 * D := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : 36 * (1 / D) * D * D = 36 * D := by field_simp
    rw [abs_div, abs_div, abs_of_pos hD, div_le_iff₀ hD, div_le_iff₀ hD, h2]
    exact h1
  have d2 : |(b ^ 2 - a ^ 2) / D ^ 2 / D| ≤ 1296 * (1 / D) := by
    have h3 : a ^ 2 ≤ (36 * D) ^ 2 := pow_le_pow_left₀ ha ha' 2
    have h4 : b ^ 2 ≤ (36 * D) ^ 2 := pow_le_pow_left₀ hb hb' 2
    have h5 : (36 * D) ^ 2 = 1296 * D ^ 2 := by ring
    have h1 : |b ^ 2 - a ^ 2| ≤ 1296 * D ^ 2 :=
      abs_le.2 ⟨by linarith [sq_nonneg b], by linarith [sq_nonneg a]⟩
    have h2 : 1296 * (1 / D) * D * D ^ 2 = 1296 * D ^ 2 := by field_simp
    rw [abs_div, abs_div, abs_of_pos hD, abs_of_pos hD2, div_le_iff₀ hD, div_le_iff₀ hD2, h2]
    exact h1
  rw [← et] at d1
  rw [← ez] at d2
  exact var_abs (by positivity) r2 r3 t2 t3 q2 q3 d1 d2

/-- A sum of `D` terms in `[0, w]`. -/
lemma sum_box {n : ℕ} {f : Fin n → ℝ} {w : ℝ} (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ w) :
    0 ≤ ∑ j, f j ∧ ∑ j, f j ≤ n * w := by
  refine ⟨Finset.sum_nonneg fun j _ => h0 j, (Finset.sum_le_sum fun j _ => h1 j).trans ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma box_one {D a S : ℝ} (h1 : a ≤ 36 * D) (h2 : S ≤ (D - 1) * (36 * D)) :
    a + S ≤ 36 * D * D := by
  linarith

lemma box_two {D a Q : ℝ} (h1 : a ≤ 1296 * D ^ 2) (h2 : Q ≤ (D - 1) * (1296 * D ^ 2)) :
    a + Q ≤ 1296 * D * D ^ 2 := by
  linarith

/-- The estimate for a list of eigenvalues whose first entry is the smallest. -/
lemma var_vec {μ : Fin (m + 1 + 1) → ℝ} (p0 : ∀ j, 0 ≤ μ j) (p1 : ∀ j, μ 0 ≤ μ j)
    (hB : ∀ j, tl μ j ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)) {T₁ T₂ : ℝ} (e1 : ∑ j, μ j = T₁)
    (e2 : ∑ j, μ j ^ 2 = T₂) :
    |varL (lTil (tl μ)) - 1| ≤ 1297 ∧
    ∀ u : ℝ, u ≤ 1 →
      |T₁ / ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1| ≤ u →
      |T₂ / ((m + 1 + 1 : ℕ) : ℝ) ^ 3 - 2| ≤ 4 * u + 1 / ((m + 1 + 1 : ℕ) : ℝ) →
      |varL (lTil (tl μ)) - 1| ≤ 7 * u + 3889 * (1 / ((m + 1 + 1 : ℕ) : ℝ)) := by
  have hD : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have c1 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := Nat.cast_succ (m + 1)
  have c2 : ((m + 1 : ℕ) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) - 1 := eq_sub_of_add_eq c1.symm
  have b0 : ∀ j, 0 ≤ tl μ j := fun j => p0 j.succ
  have a1 : μ 0 ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ) := (p1 (Fin.succ 0)).trans (hB 0)
  have hsq : ∀ j, tl μ j ^ 2 ≤ 1296 * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by
    intro j
    have h := pow_le_pow_left₀ (b0 j) (hB j) 2
    have h' : (36 * ((m + 1 + 1 : ℕ) : ℝ)) ^ 2 = 1296 * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by ring
    exact h.trans h'.le
  obtain ⟨S0, S1⟩ := sum_box b0 hB
  obtain ⟨Q0, Q1⟩ := sum_box (f := fun j => tl μ j ^ 2) (fun j => sq_nonneg _) hsq
  rw [c2] at S1 Q1
  have f1 : ∑ j, μ j = μ 0 + ∑ j, tl μ j := Fin.sum_univ_succ μ
  have f2 : ∑ j, μ j ^ 2 = μ 0 ^ 2 + ∑ j, tl μ j ^ 2 := Fin.sum_univ_succ fun j => μ j ^ 2
  have h3 : T₂ / ((m + 1 + 1 : ℕ) : ℝ) ^ 3 =
      T₂ / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 + 1 : ℕ) : ℝ) := by
    have h : ((m + 1 + 1 : ℕ) : ℝ) ^ 3 =
        ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 + 1 : ℕ) : ℝ) := pow_succ _ 2
    rw [h, div_div]
  rw [varL_lTil, h3, ← e1, ← e2, f1, f2]
  exact var_num hD (p0 0) a1 (b0 0) (hB 0) (add_nonneg (p0 0) S0) (box_one a1 S1)
    (add_nonneg (b0 0) S0) (box_one (hB 0) S1) (add_nonneg (sq_nonneg _) Q0)
    (box_two (hsq 0) Q1)

/-- The estimate for one matrix, with all eigenvalues of `W` at most 36. -/
lemma var_det (G : Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ)
    (hB : ∀ j, tl (eigG (le_refl (m + 1 + 1)) G) j ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)) :
    |varL (lTil (tl (eigG (le_refl (m + 1 + 1)) G))) - 1| ≤ 1297 ∧
    ∀ u : ℝ, u ≤ 1 →
      |(gramS G).trace / ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1| ≤ u →
      |(gramS G * gramS G).trace / ((m + 1 + 1 : ℕ) : ℝ) ^ 3 - 2| ≤
        4 * u + 1 / ((m + 1 + 1 : ℕ) : ℝ) →
      |varL (lTil (tl (eigG (le_refl (m + 1 + 1)) G))) - 1| ≤
        7 * u + 3889 * (1 / ((m + 1 + 1 : ℕ) : ℝ)) :=
  var_vec (eigG_nonneg G) (eigG_zero_le G) hB (sums_eigG G).1 (sums_eigG G).2

/-! ### The probabilistic estimate -/

lemma trace_tail (hd : 0 < d) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    (Measure.pi fun _ : Fin d => gaussN d) {G | ¬ |(gramS G).trace / d / d - 1| ≤ u} ≤
      ENNReal.ofReal (2 * d * Real.exp (-(d * u ^ 2) / 8)) := by
  refine (measure_mono ?_).trans (diag_tail hd hu hu1)
  intro G hG
  by_contra hcon
  have h1 : ∀ i, |gramS G i i / d - 1| ≤ u := by
    intro i
    by_contra h
    exact hcon ⟨i, (not_le.1 h).le⟩
  have h2 := trace_near hd (W := Matrix.of fun i j => gramS G i j / (d : ℝ)) h1
  have h3 : (Matrix.of fun i j => gramS G i j / (d : ℝ)).trace = (gramS G).trace / d := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Finset.sum_div]
  rw [h3] at h2
  exact hG h2

/-- The explicit bound, for every `u` in `(0, 1]`. -/
theorem varErr_bound (m : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∫⁻ G, varErr (tl (eigG (le_refl (m + 1 + 1)) G))
        ∂(Measure.pi fun _ : Fin (m + 1 + 1) => gaussN (m + 1 + 1)) ≤
      ENNReal.ofReal (7 * u + 3889 * (1 / ((m + 1 + 1 : ℕ) : ℝ)) +
        1297 * (32 / (((m + 1 + 1 : ℕ) : ℝ) * u ^ 2) +
          2 * (2 * ((m + 1 + 1 : ℕ) : ℝ) *
            Real.exp (-(((m + 1 + 1 : ℕ) : ℝ) * u ^ 2) / 8)))) := by
  have hd : 0 < m + 1 + 1 := Nat.succ_pos _
  have hD : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.2 hd
  have t1 := trace_two hd hu hu1
  have t2 := trace_tail hd hu hu1
  let P : Measure (Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ) :=
    Measure.pi fun _ => gaussN (m + 1 + 1)
  let A : Set (Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ) :=
    {G | 4 * u + 1 / ((m + 1 + 1 : ℕ) : ℝ) ≤
      |(gramS G * gramS G).trace / ((m + 1 + 1 : ℕ) : ℝ) ^ 3 - 2|}
  let B : Set (Fin (m + 1 + 1) → Fin (m + 1 + 1) → ℝ) :=
    {G | ¬ |(gramS G).trace / ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1| ≤ u}
  let c : ℝ := 7 * u + 3889 * (1 / ((m + 1 + 1 : ℕ) : ℝ))
  let x : ℝ := 32 / (((m + 1 + 1 : ℕ) : ℝ) * u ^ 2)
  let y : ℝ := 2 * ((m + 1 + 1 : ℕ) : ℝ) * Real.exp (-(((m + 1 + 1 : ℕ) : ℝ) * u ^ 2) / 8)
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hx : 0 ≤ x := by
    dsimp only [x]
    positivity
  have hy : 0 ≤ y := by
    dsimp only [y]
    positivity
  have t1' : P A ≤ ENNReal.ofReal x + ENNReal.ofReal y := t1
  have t2' : P B ≤ ENNReal.ofReal y := t2
  have hpt : ∀ G, varErr (tl (eigG (le_refl (m + 1 + 1)) G)) ≤
      ENNReal.ofReal c + (A ∪ B).indicator (fun _ => ENNReal.ofReal 1297) G := by
    intro G
    unfold varErr
    by_cases hB : tl (eigG (le_refl (m + 1 + 1)) G) ∈
        {b : Fin (m + 1) → ℝ | ∀ j, b j ≤ 36 * ((m + 1 + 1 : ℕ) : ℝ)}
    · rw [Set.indicator_of_mem hB]
      obtain ⟨h1, h2⟩ := var_det G hB
      by_cases hG : G ∈ A ∪ B
      · rw [Set.indicator_of_mem hG]
        exact (ENNReal.ofReal_le_ofReal h1).trans le_add_self
      · have hA' : ¬ 4 * u + 1 / ((m + 1 + 1 : ℕ) : ℝ) ≤
            |(gramS G * gramS G).trace / ((m + 1 + 1 : ℕ) : ℝ) ^ 3 - 2| :=
          fun h => hG (Or.inl h)
        have hB' : |(gramS G).trace / ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1| ≤ u :=
          by_contra fun h => hG (Or.inr h)
        exact (ENNReal.ofReal_le_ofReal (h2 u hu1 hB' (not_le.1 hA').le)).trans le_self_add
    · rw [Set.indicator_of_notMem hB]
      simp
  have hU : P (A ∪ B) ≤ ENNReal.ofReal (x + 2 * y) := by
    refine (measure_union_le A B).trans ((add_le_add t1' t2').trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hx hy, ← ENNReal.ofReal_add (add_nonneg hx hy) hy]
    refine congrArg ENNReal.ofReal ?_
    ring
  change ∫⁻ G, varErr (tl (eigG (le_refl (m + 1 + 1)) G)) ∂P ≤
    ENNReal.ofReal (c + 1297 * (x + 2 * y))
  calc ∫⁻ G, varErr (tl (eigG (le_refl (m + 1 + 1)) G)) ∂P
      ≤ ∫⁻ G, (ENNReal.ofReal c + (A ∪ B).indicator (fun _ => ENNReal.ofReal 1297) G) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal c + ∫⁻ G, (A ∪ B).indicator (fun _ => ENNReal.ofReal 1297) G ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal c + ENNReal.ofReal 1297 * ENNReal.ofReal (x + 2 * y) :=
        add_le_add le_rfl ((lintegral_indicator_const_le (A ∪ B) (ENNReal.ofReal 1297)).trans
          (mul_le_mul' le_rfl hU))
    _ = ENNReal.ofReal (c + 1297 * (x + 2 * y)) := by
        have h1 : 0 ≤ x + 2 * y := by linarith
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1297),
          ← ENNReal.ofReal_add hc (mul_nonneg (by norm_num) h1)]

/-! ### The limit -/

lemma tendsto_rest {u : ℝ} (hu : 0 < u) :
    Tendsto (fun d : ℕ => 3889 * (1 / (d : ℝ)) + 1297 * (32 / ((d : ℝ) * u ^ 2) +
      2 * (2 * (d : ℝ) * Real.exp (-((d : ℝ) * u ^ 2) / 8)))) atTop (𝓝 0) := by
  have hu2 : 0 < u ^ 2 / 8 := by positivity
  have hun : u ≠ 0 := hu.ne'
  have h1 : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h2 : Tendsto (fun d : ℕ => (d : ℝ) * (u ^ 2 / 8)) atTop atTop :=
    Tendsto.atTop_mul_const hu2 tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun d : ℕ => ((d : ℝ) * (u ^ 2 / 8)) ^ 1 *
      Real.exp (-((d : ℝ) * (u ^ 2 / 8)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2
  have h4 := (h1.const_mul (3889 + 1297 * (32 / u ^ 2))).add
    (h3.const_mul (1297 * 4 * (8 / u ^ 2)))
  rw [mul_zero, mul_zero, add_zero] at h4
  refine h4.congr fun d => ?_
  have e1 : 32 / ((d : ℝ) * u ^ 2) = 32 / u ^ 2 * (1 / (d : ℝ)) := by
    rw [div_mul_div_comm, mul_one, mul_comm (u ^ 2)]
  have e2 : -((d : ℝ) * u ^ 2) / 8 = -((d : ℝ) * (u ^ 2 / 8)) := by ring
  have e3 : 8 / u ^ 2 * ((d : ℝ) * (u ^ 2 / 8)) = d := by field_simp
  rw [e1, e2]
  calc _ = 3889 * (1 / (d : ℝ)) + 1297 * (32 / u ^ 2 * (1 / (d : ℝ))) +
        1297 * 4 * (8 / u ^ 2 * ((d : ℝ) * (u ^ 2 / 8))) *
          Real.exp (-((d : ℝ) * (u ^ 2 / 8))) := by ring
    _ = _ := by
        rw [e3]
        ring

/-- **`ṽ → 1` (bridge C6 as used in F4).** With `d = m + 2` and `W = GᵀG / d`:
`E[ |ṽ - 1| ; all eigenvalues of W ≤ 36 ] → 0`. -/
theorem varTilde_tendsto :
    Tendsto (fun m : ℕ => ∫⁻ G, varErr (tl (eigG (le_refl (m + 1 + 1)) G))
      ∂(Measure.pi fun _ : Fin (m + 1 + 1) => gaussN (m + 1 + 1))) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨u, hu, hu1, huε⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ENNReal.ofReal (8 * u) ≤ ε := by
    by_cases h : ε = ⊤
    · refine ⟨1, one_pos, le_rfl, ?_⟩
      rw [h]
      exact le_top
    · have h1 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' h
      refine ⟨min 1 (ε.toReal / 8), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
      refine ENNReal.ofReal_le_of_le_toReal ?_
      have h2 := min_le_right (1 : ℝ) (ε.toReal / 8)
      linarith
  have h1 := (tendsto_rest hu).comp (tendsto_add_atTop_nat 2)
  have h2 : ∀ᶠ m : ℕ in atTop, 3889 * (1 / ((m + 1 + 1 : ℕ) : ℝ)) +
      1297 * (32 / (((m + 1 + 1 : ℕ) : ℝ) * u ^ 2) + 2 * (2 * ((m + 1 + 1 : ℕ) : ℝ) *
        Real.exp (-(((m + 1 + 1 : ℕ) : ℝ) * u ^ 2) / 8))) < u :=
    h1.eventually_lt_const hu
  filter_upwards [h2] with m hm
  refine (varErr_bound m hu hu1).trans ((ENNReal.ofReal_le_ofReal ?_).trans huε)
  linarith

/-- The same limit for the density of the ordered eigenvalues. -/
theorem varTilde_tendsto_density :
    Tendsto (fun m : ℕ => wishC (m + 1 + 1) (m + 1 + 1) * ∫⁻ μ in ordPos (m + 1 + 1),
      ENNReal.ofReal (wishW ((((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ) - 1) / 2) μ) *
        varErr (tl μ)) atTop (𝓝 0) :=
  varTilde_tendsto.congr fun m =>
    eigenvalue_density (le_refl (m + 1 + 1)) (measurable_varErr.comp measurable_tl)

/-- The same limit with the weight `κ` of the main term (`kapW` is at most the marginal weight). -/
theorem varTilde_tendsto_kap :
    Tendsto (fun m : ℕ => wishC (m + 1 + 1) (m + 1 + 1) * ∫⁻ b in ordPos (m + 1),
      ENNReal.ofReal (kapW (-1 / 2) b) * varErr b) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds varTilde_tendsto_density
    (fun _ => bot_le) fun m => ?_
  have hp : (((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ) - 1) / 2 = -1 / 2 := by
    rw [sub_self, zero_sub]
  have h := kap_le_one (p := -1 / 2) (by norm_num) (measurable_varErr (m := m))
  change wishC (m + 1 + 1) (m + 1 + 1) * _ ≤ wishC (m + 1 + 1) (m + 1 + 1) *
    ∫⁻ μ in ordPos (m + 1 + 1),
      ENNReal.ofReal (wishW ((((m + 1 + 1 : ℕ) : ℝ) - ((m + 1 + 1 : ℕ) : ℝ) - 1) / 2) μ) *
        varErr (tl μ)
  rw [hp]
  exact mul_le_mul' le_rfl h

end B301Sharp

#print axioms B301Sharp.varErr_bound
#print axioms B301Sharp.varTilde_tendsto
#print axioms B301Sharp.varTilde_tendsto_density
#print axioms B301Sharp.varTilde_tendsto_kap
