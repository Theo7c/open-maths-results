/- PORT to Lean 4.34.1 of `B301Sharp/HaarStep.lean` from the public package `lean-sharp-rate` of
`mo-485413-large-power` (Lean 4.33.1; AI-assisted, Apache-2.0, see README). Cut down to what step M3
needs; proofs changed only where Mathlib changed. -/
/- Bridge A9: the eigenvectors are uniformly distributed and independent of the eigenvalues.
The orthogonal group is compact, so it has a Haar probability measure; averaging any test function
over it gives a rotation-invariant one, to which `wishart_density` applies. -/
import B301Sharp.Wishart

open MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped ENNReal BigOperators

namespace B301Sharp

variable {n k : ℕ}

/-- The orthogonal group. -/
abbrev OGrp (n : ℕ) : Type := Matrix.unitaryGroup (Fin n) ℝ

instance : MeasurableSpace (OGrp n) := borel _
instance : BorelSpace (OGrp n) := ⟨rfl⟩

lemma isCompact_unitaryGroup :
    IsCompact (Matrix.unitaryGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have h1 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset h1 isClosed_unitary fun U hU => ?_
  intro i _ j _
  have h2 : |U i j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact entry_norm_bound_of_unitary hU i j
  exact abs_le.1 h2

instance : CompactSpace (OGrp n) := isCompact_iff_compactSpace.1 isCompact_unitaryGroup

/-- The uniform (Haar) probability measure on the orthogonal group. -/
noncomputable def haarO (n : ℕ) : Measure (OGrp n) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (OGrp n))

instance : IsProbabilityMeasure (haarO n) := by
  refine ⟨?_⟩
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (OGrp n)))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h

instance : (haarO n).IsMulLeftInvariant := by
  unfold haarO
  infer_instance

lemma ogrp_left (O : OGrp n) :
    (O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self O
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma measurable_entry (i j : Fin n) :
    Measurable fun O : OGrp n => (O : Matrix (Fin n) (Fin n) ℝ) i j := by
  have h : Continuous fun O : OGrp n => (O : Matrix (Fin n) (Fin n) ℝ) i j :=
    continuous_subtype_val.matrix_elem i j
  exact h.measurable

/-- Conjugation, entry by entry. -/
lemma conj_apply (O M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Oᵀ * M * O) i j = ∑ b, (∑ a, O a i * M a b) * O b j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

lemma measurable_conj_pair {f : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hf : Measurable fun M : Fin n → Fin n → ℝ => f (Matrix.of M)) :
    Measurable fun p : (Fin n → Fin n → ℝ) × OGrp n =>
      f ((p.2 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.of p.1 * (p.2 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hE : ∀ a i : Fin n, Measurable fun p : (Fin n → Fin n → ℝ) × OGrp n =>
      (p.2 : Matrix (Fin n) (Fin n) ℝ) a i := fun a i => (measurable_entry a i).comp measurable_snd
  have hM : ∀ a b : Fin n, Measurable fun p : (Fin n → Fin n → ℝ) × OGrp n => p.1 a b := fun a b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)
  have hin : ∀ i b : Fin n, Measurable fun p : (Fin n → Fin n → ℝ) × OGrp n =>
      ∑ a, (p.2 : Matrix (Fin n) (Fin n) ℝ) a i * p.1 a b := fun i b =>
    Finset.measurable_fun_sum _ fun a _ => (hE a i).mul (hM a b)
  have hout : ∀ i j : Fin n, Measurable fun p : (Fin n → Fin n → ℝ) × OGrp n =>
      ∑ b, (∑ a, (p.2 : Matrix (Fin n) (Fin n) ℝ) a i * p.1 a b) *
        (p.2 : Matrix (Fin n) (Fin n) ℝ) b j := fun i j =>
    Finset.measurable_fun_sum _ fun b _ => (hin i b).mul (hE b j)
  have h1 : Measurable fun p : (Fin n → Fin n → ℝ) × OGrp n => fun i j : Fin n =>
      ∑ b, (∑ a, (p.2 : Matrix (Fin n) (Fin n) ℝ) a i * p.1 a b) *
        (p.2 : Matrix (Fin n) (Fin n) ℝ) b j :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hout i j
  have h2 : (fun p : (Fin n → Fin n → ℝ) × OGrp n =>
      f ((p.2 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.of p.1 * (p.2 : Matrix (Fin n) (Fin n) ℝ))) =
      fun p : (Fin n → Fin n → ℝ) × OGrp n => f (Matrix.of fun i j =>
        ∑ b, (∑ a, (p.2 : Matrix (Fin n) (Fin n) ℝ) a i * p.1 a b) *
          (p.2 : Matrix (Fin n) (Fin n) ℝ) b j) := by
    funext p
    refine congrArg f ?_
    ext i j
    exact conj_apply _ _ i j
  rw [h2]
  exact hf.comp h1

/-- Averaging over the orthogonal group gives a rotation-invariant function. -/
lemma invFun_haar {f : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hf : Measurable fun M : Fin n → Fin n → ℝ => f (Matrix.of M)) :
    InvFun n fun M => ∫⁻ O, f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * M *
      (O : Matrix (Fin n) (Fin n) ℝ)) ∂haarO n := by
  refine ⟨(measurable_conj_pair hf).lintegral_prod_right', fun U hU M => ?_⟩
  have hU' : Uᵀ ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact hU
  let V : OGrp n := ⟨Uᵀ, hU'⟩
  have h1 := lintegral_mul_left_eq_self (μ := haarO n)
    (fun O : OGrp n => f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * M *
      (O : Matrix (Fin n) (Fin n) ℝ))) V
  change ∫⁻ O : OGrp n, f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U * M * Uᵀ) *
      (O : Matrix (Fin n) (Fin n) ℝ)) ∂haarO n =
    ∫⁻ O : OGrp n, f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * M *
      (O : Matrix (Fin n) (Fin n) ℝ)) ∂haarO n
  refine Eq.trans (lintegral_congr fun O => ?_) h1
  change f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U * M * Uᵀ) * (O : Matrix (Fin n) (Fin n) ℝ)) =
    f ((Uᵀ * (O : Matrix (Fin n) (Fin n) ℝ))ᵀ * M * (Uᵀ * (O : Matrix (Fin n) (Fin n) ℝ)))
  refine congrArg f ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The law of the Gram sum is invariant under each fixed rotation. -/
lemma lintegral_gram_rot {f : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hf : Measurable fun M : Fin n → Fin n → ℝ => f (Matrix.of M)) (O : OGrp n) :
    ∫⁻ G : Fin k → Fin n → ℝ, f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * gramS G *
        (O : Matrix (Fin n) (Fin n) ℝ)) ∂(Measure.pi fun _ => gaussN n) =
      ∫⁻ G : Fin k → Fin n → ℝ, f (gramS G) ∂(Measure.pi fun _ => gaussN n) := by
  set W : Matrix (Fin n) (Fin n) ℝ := (O : Matrix (Fin n) (Fin n) ℝ)ᵀ with hW
  have hWW : Wᵀ * W = 1 := by
    rw [hW, Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 (ogrp_left O)
  have hWm : Measurable fun g : Fin n → ℝ => W *ᵥ g :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' W)).measurable
  have h1 : MeasurePreserving (fun g : Fin n → ℝ => W *ᵥ g) (gaussN n) (gaussN n) := by
    refine ⟨hWm, Measure.ext fun s hs => ?_⟩
    have h2 := lintegral_rot hWW (f := s.indicator 1) (measurable_one.indicator hs)
    rw [lintegral_indicator_one hs] at h2
    rw [Measure.map_apply hWm hs]
    refine (lintegral_indicator_one (hWm hs)).symm.trans (Eq.trans ?_ h2)
    exact lintegral_congr fun g => rfl
  have h3 : MeasurePreserving (fun (G : Fin k → Fin n → ℝ) (j : Fin k) => W *ᵥ G j)
      (Measure.pi fun _ => gaussN n) (Measure.pi fun _ => gaussN n) :=
    measurePreserving_pi (fun _ : Fin k => gaussN n) (fun _ : Fin k => gaussN n)
      (f := fun _ g => W *ᵥ g) fun _ => h1
  have hg : Measurable fun G : Fin k → Fin n → ℝ => f (gramS G) := by
    have h4 : Measurable fun G : Fin k → Fin n → ℝ => fun i j : Fin n => ∑ l, G l i * G l j := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      fun_prop
    have h5 : (fun G : Fin k → Fin n → ℝ => f (gramS G)) =
        fun G : Fin k → Fin n → ℝ => f (Matrix.of fun i j => ∑ l, G l i * G l j) := by
      funext G
      refine congrArg f ?_
      ext i j
      exact gramS_apply G i j
    rw [h5]
    exact hf.comp h4
  refine Eq.trans (lintegral_congr fun G => ?_) (h3.lintegral_comp hg)
  have h6 : (O : Matrix (Fin n) (Fin n) ℝ) = Wᵀ := by rw [hW, Matrix.transpose_transpose]
  have h7 : W * gramS G * (O : Matrix (Fin n) (Fin n) ℝ) = gramS fun j => W *ᵥ G j := by
    rw [h6]
    unfold gramS
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  exact congrArg f h7

/-- **Haar step (bridge A9).** For every measurable `f ≥ 0`, not only the invariant ones: the Gram
sum has the law of `Oᵀ diag(μ, 0) O` with `O` uniform on the orthogonal group, independent of `μ`,
and `μ` distributed with the eigenvalue density. -/
theorem wishart_haar (h : k ≤ n) {f : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hf : Measurable fun M : Fin n → Fin n → ℝ => f (Matrix.of M)) :
    ∫⁻ G : Fin k → Fin n → ℝ, f (gramS G) ∂(Measure.pi fun _ => gaussN n) =
      wishC n k * ∫⁻ μ in ordPos k, ENNReal.ofReal (wishW (((n : ℝ) - k - 1) / 2) μ) *
        ∫⁻ O, f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * dmat n μ *
          (O : Matrix (Fin n) (Fin n) ℝ)) ∂haarO n := by
  refine Eq.trans ?_ (wishart_density n k h (invFun_haar hf))
  have hG : Measurable fun G : Fin k → Fin n → ℝ => fun i j : Fin n => ∑ l, G l i * G l j := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    fun_prop
  have hq : Measurable fun q : (Fin k → Fin n → ℝ) × OGrp n =>
      ((fun i j => ∑ l, q.1 l i * q.1 l j : Fin n → Fin n → ℝ), q.2) :=
    (hG.comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable (Function.uncurry fun (G : Fin k → Fin n → ℝ) (O : OGrp n) =>
      f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ * gramS G * (O : Matrix (Fin n) (Fin n) ℝ))) := by
    have h2 := (measurable_conj_pair hf).comp hq
    have h3 : ∀ G : Fin k → Fin n → ℝ, gramS G = Matrix.of fun i j => ∑ l, G l i * G l j := by
      intro G
      ext i j
      exact gramS_apply G i j
    simp only [h3]
    exact h2
  have e1 : ∫⁻ G : Fin k → Fin n → ℝ, ∫⁻ O : OGrp n, f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        gramS G * (O : Matrix (Fin n) (Fin n) ℝ)) ∂haarO n ∂(Measure.pi fun _ => gaussN n) =
      ∫⁻ O : OGrp n, ∫⁻ G : Fin k → Fin n → ℝ, f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        gramS G * (O : Matrix (Fin n) (Fin n) ℝ)) ∂(Measure.pi fun _ => gaussN n) ∂haarO n :=
    lintegral_lintegral_swap h1.aemeasurable
  have e2 : ∫⁻ O : OGrp n, ∫⁻ G : Fin k → Fin n → ℝ, f ((O : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        gramS G * (O : Matrix (Fin n) (Fin n) ℝ)) ∂(Measure.pi fun _ => gaussN n) ∂haarO n =
      ∫⁻ _O : OGrp n, ∫⁻ G : Fin k → Fin n → ℝ, f (gramS G) ∂(Measure.pi fun _ => gaussN n)
        ∂haarO n := lintegral_congr fun O => lintegral_gram_rot hf O
  have e3 : ∫⁻ _O : OGrp n, ∫⁻ G : Fin k → Fin n → ℝ, f (gramS G) ∂(Measure.pi fun _ => gaussN n)
        ∂haarO n = ∫⁻ G : Fin k → Fin n → ℝ, f (gramS G) ∂(Measure.pi fun _ => gaussN n) := by
    rw [lintegral_const, measure_univ, mul_one]
  exact (e1.trans (e2.trans e3)).symm

end B301Sharp

#print axioms B301Sharp.wishart_haar
