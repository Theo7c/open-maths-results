import SKETCH.PartB1

/-! Conjecture 7.1(b): the hard inputs and the bound for one embedding. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter
open scoped ENNReal Topology

namespace SKETCH
set_option linter.unusedSectionVars false

/-- Parameters of the prior: `(R, U)`. -/
abbrev XB (𝕜 : Type) [RCLike 𝕜] (q m : ℕ) : Type :=
  unitaryGroup (Fin q ⊕ Fin m) 𝕜 × unitaryGroup (Fin q ⊕ Fin m) 𝕜

section
variable {𝕜 : Type} [RCLike 𝕜] {n l q m d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
variable (J : Matrix (Fin d) (Fin q ⊕ Fin m) 𝕜) (K : Matrix (Fin n) (Fin q ⊕ Fin m) 𝕜)

/-- The right factor `D R* K*`. -/
def rt (c : 𝕜) (R : unitaryGroup (Fin q ⊕ Fin m) 𝕜) : Matrix (Fin q ⊕ Fin m) (Fin n) 𝕜 :=
  Dg (Fin q) (Fin m) c * ((R⁻¹).1 * Kᴴ)

/-- The input matrix `J U* D R* K*`. -/
def AM (c : 𝕜) (R U : unitaryGroup (Fin q ⊕ Fin m) 𝕜) : Matrix (Fin d) (Fin n) 𝕜 :=
  (J * (U⁻¹).1) * rt K c R

variable {J K}

theorem uinv_iso (U : unitaryGroup (Fin q ⊕ Fin m) 𝕜) : ((U⁻¹).1)ᴴ * (U⁻¹).1 = 1 :=
  mem_unitaryGroup_iff'.1 (U⁻¹).2

theorem JU_iso (hJ : Jᴴ * J = 1) (U : unitaryGroup (Fin q ⊕ Fin m) 𝕜) :
    (J * (U⁻¹).1)ᴴ * (J * (U⁻¹).1) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, uinv_iso]

theorem AM_gram (hJ : Jᴴ * J = 1) (c : 𝕜) (R U : unitaryGroup (Fin q ⊕ Fin m) 𝕜) :
    (AM J K c R U)ᴴ * AM J K c R U = (rt K c R)ᴴ * rt K c R := by
  rw [AM, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (J * (U⁻¹).1)ᴴ, JU_iso hJ,
    Matrix.one_mul]

theorem frob_right (hK : Kᴴ * K = 1) (R : unitaryGroup (Fin q ⊕ Fin m) 𝕜)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] (M : Matrix ρ (Fin q ⊕ Fin m) 𝕜) :
    frobSq (M * ((R⁻¹).1 * Kᴴ)) = frobSq M := by
  rw [← Matrix.mul_assoc, frobSq_mul_unitary K hK]
  have h := frobSq_mul_unitary R.1 (mem_unitaryGroup_iff'.1 R.2) M
  exact h

theorem AM_rank (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) {c : 𝕜} (hc : c ≠ 0)
    (R U : unitaryGroup (Fin q ⊕ Fin m) 𝕜) : (AM J K c R U).rank = q + m := by
  refine rank_sandwich (by simp) _ _ (J * (U⁻¹).1)ᴴ
    (K * (R.1 * Dg (Fin q) (Fin m) c⁻¹)) ?_
  have hR : (R⁻¹).1 * R.1 = 1 := mem_unitaryGroup_iff'.1 R.2
  rw [← Matrix.mul_assoc _ (J * (U⁻¹).1), JU_iso hJ, Matrix.one_mul, rt]
  calc _ = Dg (Fin q) (Fin m) c * ((R⁻¹).1 * ((Kᴴ * K) * R.1)) * Dg (Fin q) (Fin m) c⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hK, Matrix.one_mul, hR, Matrix.mul_one, Dg_inv hc]

/-- Dropping the second block leaves an error of `m`. -/
theorem AM_tail (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (c : 𝕜)
    (R U : unitaryGroup (Fin q ⊕ Fin m) 𝕜) : tailSq q (AM J K c R U) ≤ m := by
  let X : Matrix (Fin q ⊕ Fin m) (Fin q) 𝕜 := Matrix.of fun i a => if i = Sum.inl a then c else 0
  let Y : Matrix (Fin q) (Fin q ⊕ Fin m) 𝕜 := Matrix.of fun a i => if i = Sum.inl a then 1 else 0
  let A0 : Matrix (Fin d) (Fin n) 𝕜 := (J * (U⁻¹).1 * X) * (Y * ((R⁻¹).1 * Kᴴ))
  have h0 : A0.rank ≤ q := (rank_mul_le_left _ _).trans
    ((rank_le_card_width (J * (U⁻¹).1 * X)).trans (by simp))
  have h1 : AM J K c R U - A0 =
      (J * (U⁻¹).1) * ((Dg (Fin q) (Fin m) c - X * Y) * ((R⁻¹).1 * Kᴴ)) := by
    simp only [AM, rt, A0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h2 : Dg (Fin q) (Fin m) c - X * Y = diagonal (Sum.elim (fun _ => 0) fun _ => 1) := by
    ext i j
    rcases i with a | b <;> rcases j with a' | b' <;>
      simp [Dg, X, Y, mul_apply, diagonal_apply, eq_comm]
  refine (tailSq_le _ A0 h0).trans (le_of_eq ?_)
  rw [h1, frobSq_unitary_mul _ (JU_iso hJ U), frob_right hK, h2]
  simp [frobSq, diagonal_apply, apply_ite (f := norm), ite_pow]

/-- The reflection keeps the data `A Ω`. -/
theorem AM_refl_data {pc : ℕ} {c : 𝕜} (hc : c ≠ 0) (hs : star c = c)
    (R U : unitaryGroup (Fin q ⊕ Fin m) 𝕜) (C : Matrix (Fin q ⊕ Fin m) (Fin pc) 𝕜)
    (O : Matrix (Fin n) (Fin l) 𝕜) (hCO : Cᴴ * (Kᴴ * O) = 0) :
    AM J K c R (refl (Dg (Fin q) (Fin m) c⁻¹ * ((R⁻¹).1 * C)) * U) * O = AM J K c R U * O := by
  set E := Dg (Fin q) (Fin m) c⁻¹ * ((R⁻¹).1 * C) with hE
  have hR : R.1 * (R⁻¹).1 = 1 := mem_unitaryGroup_iff.1 R.2
  have h1 : Eᴴ * (rt K c R * O) = 0 := by
    have hRC : ((R⁻¹).1 * C)ᴴ = Cᴴ * R.1 := by
      rw [conjTranspose_mul]
      congr 1
      exact conjTranspose_conjTranspose R.1
    rw [hE, conjTranspose_mul, hRC, rt]
    calc _ = Cᴴ * (R.1 * (((Dg (Fin q) (Fin m) c⁻¹)ᴴ * Dg (Fin q) (Fin m) c) *
          ((R⁻¹).1 * (Kᴴ * O)))) := by simp only [Matrix.mul_assoc]
      _ = Cᴴ * ((R.1 * (R⁻¹).1) * (Kᴴ * O)) := by
        rw [Dg_star hc hs, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hR, Matrix.one_mul, hCO]
  have h2 : prj E * (rt K c R * O) = 0 := by
    rw [prj, Matrix.mul_assoc, h1, Matrix.mul_zero]
  rw [AM, AM, refl_inv]
  calc _ = (J * (U⁻¹).1) * (rt K c R * O) - ((J * (U⁻¹).1) * (prj E * (rt K c R * O)) +
        (J * (U⁻¹).1) * (prj E * (rt K c R * O))) := by
        simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.mul_zero, add_zero, sub_zero, ← Matrix.mul_assoc]

/-- The two inputs are far apart. -/
theorem AM_refl_diff {pc : ℕ} (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) {c : 𝕜} (hc : c ≠ 0)
    (hs : star c = c) (R U : unitaryGroup (Fin q ⊕ Fin m) 𝕜)
    (C : Matrix (Fin q ⊕ Fin m) (Fin pc) 𝕜) :
    frobSq (AM J K c R U - AM J K c R (refl (Dg (Fin q) (Fin m) c⁻¹ * ((R⁻¹).1 * C)) * U)) =
      4 * chik c ((R⁻¹).1 * C) := by
  set E := Dg (Fin q) (Fin m) c⁻¹ * ((R⁻¹).1 * C) with hE
  have h1 : AM J K c R U - AM J K c R (refl E * U) =
      (J * (U⁻¹).1) * ((prj E * Dg (Fin q) (Fin m) c + prj E * Dg (Fin q) (Fin m) c) *
        ((R⁻¹).1 * Kᴴ)) := by
    rw [AM, AM, refl_inv, rt]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [h1, frobSq_unitary_mul _ (JU_iso hJ U), frob_right hK, frobSq_double, prj_frob hc hs]

variable (J K) (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜)
  (ALG : Θ → Matrix (Fin d) (Fin l) 𝕜 → Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin d) (Fin n) 𝕜)

noncomputable def lossB (c : 𝕜) (t : Θ × XB 𝕜 q m) : ℝ≥0∞ :=
  ENNReal.ofReal (frobSq (AM J K c t.2.1 t.2.2 - ALG t.1 (AM J K c t.2.1 t.2.2 * Ω t.1)
    ((AM J K c t.2.1 t.2.2)ᴴ * AM J K c t.2.1 t.2.2 * Ω t.1)))

theorem lossB_meas (hΩ : Measurable Ω)
    (hA : Measurable fun x : Θ × Matrix (Fin d) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) (c : 𝕜) : Measurable (lossB J K Ω ALG c) := by
  have hR : Measurable fun t : Θ × XB 𝕜 q m => (t.2.1⁻¹).1 := meas_unitary_inv.comp (by fun_prop)
  have hU : Measurable fun t : Θ × XB 𝕜 q m => (t.2.2⁻¹).1 := meas_unitary_inv.comp (by fun_prop)
  have h1 : Measurable fun t : Θ × XB 𝕜 q m => AM J K c t.2.1 t.2.2 :=
    meas_mul (meas_mul measurable_const hU) (meas_mul measurable_const (meas_mul hR measurable_const))
  have h3 : Measurable fun t : Θ × XB 𝕜 q m => Ω t.1 := hΩ.comp measurable_fst
  exact ENNReal.measurable_ofReal.comp (meas_frob (meas_sub h1
    (hA.comp (measurable_fst.prodMk ((meas_mul h1 h3).prodMk
      (meas_mul (meas_mul (meas_star h1) h1) h3))))))

/-- The reflection bound, averaged over `U`. -/
theorem lossB_avg {pc : ℕ} (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (hΩ : Measurable Ω)
    (hA : Measurable fun x : Θ × Matrix (Fin d) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) {c : 𝕜} (hc : c ≠ 0) (hs : star c = c) (θ : Θ)
    (C : Matrix (Fin q ⊕ Fin m) (Fin pc) 𝕜) (hCO : Cᴴ * (Kᴴ * Ω θ) = 0)
    (R : unitaryGroup (Fin q ⊕ Fin m) 𝕜) :
    ENNReal.ofReal (chik c ((R⁻¹).1 * C)) ≤
      ∫⁻ U, lossB J K Ω ALG c (θ, R, U) ∂(haarU 𝕜 (Fin q ⊕ Fin m)) := by
  set W := refl (Dg (Fin q) (Fin m) c⁻¹ * ((R⁻¹).1 * C)) with hW
  have hm : Measurable fun U : unitaryGroup (Fin q ⊕ Fin m) 𝕜 => lossB J K Ω ALG c (θ, R, U) :=
    (lossB_meas J K Ω ALG hΩ hA c).comp (measurable_prodMk_left.comp measurable_prodMk_left)
  have h1 := lintegral_mul_left_eq_self (μ := haarU 𝕜 (Fin q ⊕ Fin m))
    (fun U => lossB J K Ω ALG c (θ, R, U)) W
  have h2 : 2 * ENNReal.ofReal (chik c ((R⁻¹).1 * C)) ≤
      2 * ∫⁻ U, lossB J K Ω ALG c (θ, R, U) ∂(haarU 𝕜 (Fin q ⊕ Fin m)) := by
    conv_rhs => rw [two_mul]
    conv_rhs => arg 2; rw [← h1]
    rw [← lintegral_add_left hm]
    calc _ = ∫⁻ _U, 2 * ENNReal.ofReal (chik c ((R⁻¹).1 * C)) ∂(haarU 𝕜 (Fin q ⊕ Fin m)) := by
          simp
      _ ≤ _ := by
          refine lintegral_mono fun U => ?_
          have d1 : AM J K c R (W * U) * Ω θ = AM J K c R U * Ω θ :=
            AM_refl_data hc hs R U C (Ω θ) hCO
          have d2 := AM_refl_diff hJ hK hc hs R U C
          simp only [lossB]
          rw [d1, AM_gram hJ, AM_gram hJ]
          rw [← hW] at d2
          have d3 := frobSq_pair (AM J K c R U) (AM J K c R (W * U))
            (ALG θ (AM J K c R U * Ω θ) ((rt K c R)ᴴ * rt K c R * Ω θ))
          rw [d2] at d3
          rw [← ENNReal.ofReal_add (frobSq_nonneg _) (frobSq_nonneg _),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h2

/-- Lower bound for each fixed embedding. -/
theorem coreB (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) (hql : q + alpha 𝕜 < l) (hlr : l ≤ q + m)
    (hΩ : Measurable Ω)
    (hA : Measurable fun x : Θ × Matrix (Fin d) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
      ALG x.1 x.2.1 x.2.2) (θ : Θ) :
    ENNReal.ofReal ((q + m - l) + q * (q + m - l) / (l - q - alpha 𝕜)) ≤
      liminf (fun k : ℕ => ∫⁻ x, lossB J K Ω ALG ((k : 𝕜) + 1) (θ, x)
        ∂((haarU 𝕜 (Fin q ⊕ Fin m)).prod (haarU 𝕜 (Fin q ⊕ Fin m)))) atTop := by
  obtain ⟨C, hC, hCW⟩ := exists_compl (p := q + m - l) (Kᴴ * Ω θ) (by simp; omega)
  have hck : ∀ k : ℕ, ((k : 𝕜) + 1) ≠ 0 := fun k => Nat.cast_add_one_ne_zero k
  have hsk : ∀ k : ℕ, star ((k : 𝕜) + 1) = (k : 𝕜) + 1 := fun k => by simp
  have hstep : ∀ k : ℕ, ∫⁻ h, ENNReal.ofReal (chik ((k : 𝕜) + 1) (col h))
        ∂(gam 𝕜 (Fin q ⊕ Fin m) (q + m - l)) ≤
      ∫⁻ x, lossB J K Ω ALG ((k : 𝕜) + 1) (θ, x)
        ∂((haarU 𝕜 (Fin q ⊕ Fin m)).prod (haarU 𝕜 (Fin q ⊕ Fin m))) := by
    intro k
    rw [lintegral_prod (fun x => lossB J K Ω ALG ((k : 𝕜) + 1) (θ, x)) ((lossB_meas J K Ω ALG hΩ hA _).comp measurable_prodMk_left).aemeasurable,
      ← haar_gauss (by simp) C hC (fun B => ENNReal.ofReal (chik ((k : 𝕜) + 1) B))
        (ENNReal.measurable_ofReal.comp (meas_chik _)) fun B T hT => by
          simp only [chik]
          rw [← Matrix.mul_assoc _ B T]
          exact congrArg (fun M => ENNReal.ofReal (RCLike.re (trace M)))
            (quot_inv B (Dg (Fin q) (Fin m) ((k : 𝕜) + 1)⁻¹ * B) T hT)]
    exact lintegral_mono fun R => lossB_avg J K Ω ALG hJ hK hΩ hA (hck k) (hsk k) θ C hCW R
  refine le_trans ?_ (liminf_le_liminf (Eventually.of_forall hstep))
  refine le_trans ?_ (lintegral_liminf_le fun k =>
    ENNReal.measurable_ofReal.comp ((meas_chik _).comp col_meas))
  have hinv : ∀ᵐ h ∂(gam 𝕜 (Fin q ⊕ Fin m) (q + m - l)),
      IsUnit ((bot (col h))ᴴ * bot (col h)).det := by
    have h1 := ae_indep (𝕜 := 𝕜) (ι := Fin m) (p := q + m - l) (by simp; omega)
    exact ((Measure.quasiMeasurePreserving_snd (μ := gam 𝕜 (Fin q) (q + m - l))
      (ν := gam 𝕜 (Fin m) (q + m - l))).comp
        (gam_rows (𝕜 := 𝕜) (ι := Fin q) (κ := Fin m)).quasiMeasurePreserving).ae h1
  have hlim : ∀ᵐ h ∂(gam 𝕜 (Fin q ⊕ Fin m) (q + m - l)),
      ENNReal.ofReal ((q + m - l : ℕ) : ℝ) + ENNReal.ofReal (chi (col h)) =
        liminf (fun k : ℕ => ENNReal.ofReal (chik ((k : 𝕜) + 1) (col h))) atTop := by
    filter_upwards [hinv] with h hh
    have h0 : 0 ≤ chi (col h) := by
      have := frob_quot (bot (col h)) (top (col h))
      unfold chi
      rw [← this]; exact frobSq_nonneg _
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (chik ((k : 𝕜) + 1) (col h))) atTop
        (𝓝 (ENNReal.ofReal ((q + m - l : ℕ) + chi (col h)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (chik_tendsto (col h) hh)
    rw [ht.liminf_eq,
      ENNReal.ofReal_add (by positivity) h0]
  rw [← lintegral_congr_ae hlim, lintegral_add_left measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]
  have ht := trace_gauss (𝕜 := 𝕜) (ι := Fin q) (κ := Fin m) (p := q + m - l) (by simp; omega)
  refine le_trans (le_of_eq ?_) (add_le_add_right ht _)
  have hαl : (q : ℝ) + alpha 𝕜 < l := by exact_mod_cast hql
  have hlr' : (l : ℝ) ≤ q + m := by exact_mod_cast hlr
  rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_sub hlr, Nat.cast_add,
    show (m : ℝ) - (q + m - l) - alpha 𝕜 = l - q - alpha 𝕜 by ring,
    ← ENNReal.ofReal_add (by linarith)
      (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))]
end

end SKETCH
