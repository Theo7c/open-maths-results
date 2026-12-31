import SketchReal.Core

/-! The near case for `q = 0` and `2r > n`. The correction is the projection onto the complement of
the range of `Ω` and of the first `j` columns of `H Ω`. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix Filter Topology
open scoped ENNReal ComplexOrder RealInnerProductSpace

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {n l m p j : ℕ}

/-- `Ω` followed by the first `j` columns of `Y`. -/
def cols (hj : j ≤ l) (Ω Y : Matrix (Fin n) (Fin l) 𝕜) : Matrix (Fin n) (Fin l ⊕ Fin j) 𝕜 :=
  Matrix.of fun i => Sum.elim (Ω i) fun k => Y i (Fin.castLE hj k)

noncomputable def G0 (hj : j ≤ l) (Ω Y : Matrix (Fin n) (Fin l) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  1 - prj (cols hj Ω Y)

theorem one_sub_prj_psd {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : Matrix ι κ 𝕜) : (1 - prj E).PosSemidef := by
  have := gram_psd (1 - prj E)
  rwa [one_sub_prj_star, one_sub_prj_sq] at this

theorem prj_trace {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {E : Matrix ι κ 𝕜} (h : IsUnit (Eᴴ * E).det) :
    RCLike.re (1 - prj E).trace = Fintype.card ι - Fintype.card κ := by
  rw [trace_sub, trace_one, prj, trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ h, trace_one]
  simp

theorem prj_psd {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : Matrix ι κ 𝕜) : (prj E).PosSemidef := by
  have := gram_psd (prj E)
  rwa [prj_star, prj_sq] at this

theorem G0_nuc (hj : j ≤ l) (Ω Y : Matrix (Fin n) (Fin l) 𝕜) : nuclearNorm (G0 hj Ω Y) ≤ n := by
  refine (nuc_psd_le (one_sub_prj_psd _)).trans ?_
  have h := trace_psd (prj_psd (cols hj Ω Y))
  rw [trace_sub, trace_one, map_sub]; simp; linarith

theorem cols_meas {X : Type*} [MeasurableSpace X] (hj : j ≤ l) {f g : X → Matrix (Fin n) (Fin l) 𝕜}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => cols hj (f x) (g x) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  rcases b with b | b
  · exact hf.eval_matrix
  · exact hg.eval_matrix

theorem G0_meas (hj : j ≤ l) : Measurable (fun x : Matrix (Fin n) (Fin l) 𝕜 × Matrix (Fin n) (Fin l) 𝕜 =>
    G0 hj x.1 x.2) :=
  meas_sub measurable_const (prj_meas (cols_meas hj measurable_fst measurable_snd))

theorem cols_mul (hj : j ≤ l) (V : Matrix (Fin n) (Fin n) 𝕜) (Ω Y : Matrix (Fin n) (Fin l) 𝕜) :
    cols hj (V * Ω) (V * Y) = V * cols hj Ω Y := by
  ext a b; rcases b with b | b <;> simp [cols, mul_apply]

theorem G0_conj (hj : j ≤ l) {V : Matrix (Fin n) (Fin n) 𝕜} (hV : Vᴴ * V = 1)
    (Ω Y : Matrix (Fin n) (Fin l) 𝕜) : G0 hj (V * Ω) (V * Y) = V * G0 hj Ω Y * Vᴴ := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  rw [G0, G0, cols_mul, prj, prj, conjTranspose_mul, Matrix.mul_assoc _ Vᴴ, ← Matrix.mul_assoc Vᴴ,
    hV, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV']
  simp only [Matrix.mul_assoc]

/-- Multiplying `Y` by a nonzero number does not change the projection. -/
theorem G0_smul (hj : j ≤ l) (Ω Y : Matrix (Fin n) (Fin l) 𝕜) {t : ℝ} (ht : t ≠ 0) :
    G0 hj Ω ((t : 𝕜) • Y) = G0 hj Ω Y := by
  have ht' : (t : 𝕜) ≠ 0 := by exact_mod_cast ht
  let D : Matrix (Fin l ⊕ Fin j) (Fin l ⊕ Fin j) 𝕜 :=
    diagonal (Sum.elim (fun _ => 1) fun _ => (t : 𝕜))
  have h1 : cols hj Ω ((t : 𝕜) • Y) = cols hj Ω Y * D := by
    ext a b; rcases b with b | b <;> simp [cols, D, mul_diagonal, mul_comm]
  have h2 : IsUnit D.det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rcases i with i | i <;> simp [ht]
  rw [G0, G0, h1, prj, prj, quot_inv _ _ _ h2]

/-- Unitary conjugation does not increase the nuclear norm. -/
theorem nuc_conj {V : Matrix (Fin n) (Fin n) 𝕜} (hV : Vᴴ * V = 1) (M : Matrix (Fin n) (Fin n) 𝕜) :
    nuclearNorm (V * M * Vᴴ) ≤ nuclearNorm M := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have iso : ∀ {W : Matrix (Fin n) (Fin n) 𝕜}, Wᴴ * W = 1 → ∀ x : EuclideanSpace 𝕜 (Fin n),
      ‖app W x‖ = ‖x‖ := by
    intro W hW x
    have : ‖app W x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_app, app_app, hW, app_one, real_inner_self_eq_norm_sq]
    rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at this
  obtain ⟨Q, hQ, h⟩ := dual_attain (V * M * Vᴴ)
  have h1 : (Q * (V * M * Vᴴ)).trace = (Vᴴ * Q * V * M).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [← h, h1]
  refine dual_le M _ fun x => ?_
  have h2 : (Vᴴ * Q * V)ᴴ = Vᴴ * Qᴴ * V := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h2, ← app_app, ← app_app, iso (by rw [conjTranspose_conjTranspose]; exact hV')]
  exact (hQ _).trans_eq (iso hV x)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {J : Matrix (Fin n) κ 𝕜} (hJ : Jᴴ * J = 1)
include hJ

/-- At equal eigenvalues the correction contains the invisible part of the range of `H`. -/
theorem G0_iso (hj : j ≤ l) {Ω : Matrix (Fin n) (Fin l) 𝕜}
    (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det)
    (hE : IsUnit ((cols hj Ω (J * Jᴴ * Ω))ᴴ * cols hj Ω (J * Jᴴ * Ω)).det) :
    nuclearNorm (pF J Ω - G0 hj Ω (J * Jᴴ * Ω)) ≤ (n - (l + j)) - RCLike.re (pF J Ω).trace := by
  set E := cols hj Ω (J * Jᴴ * Ω) with hEd
  have h1 : pF J Ω * Ω = 0 := pF_mul Ω hA
  have h2 : pF J Ω * (J * Jᴴ * Ω) = 0 := by
    have : pF J Ω * (J * Jᴴ) = pF J Ω := by
      calc _ = J * (1 - prj (Jᴴ * Ω)) * (Jᴴ * J) * Jᴴ := by simp only [pF, Matrix.mul_assoc]
        _ = _ := by rw [hJ, Matrix.mul_one, pF]
    rw [← Matrix.mul_assoc, this, h1]
  have h3 : pF J Ω * E = 0 := by
    ext a b
    rcases b with b | b
    · have := congrFun (congrFun h1 a) b
      simpa [hEd, cols, mul_apply] using this
    · have := congrFun (congrFun h2 a) (Fin.castLE hj b)
      rw [mul_apply] at this ⊢
      exact this
  have h4 : pF J Ω * prj E = 0 := by
    rw [prj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.zero_mul, Matrix.zero_mul]
  have h5 : prj E * pF J Ω = 0 := by
    have := congrArg conjTranspose h4
    rwa [conjTranspose_mul, prj_star, pF_star, conjTranspose_zero] at this
  -- the difference is itself a projection
  have h6 : (G0 hj Ω (J * Jᴴ * Ω) - pF J Ω).PosSemidef := by
    have hs : (1 - prj E - pF J Ω)ᴴ = 1 - prj E - pF J Ω := by
      rw [conjTranspose_sub, one_sub_prj_star, pF_star]
    have hq : (1 - prj E - pF J Ω) * (1 - prj E - pF J Ω) = 1 - prj E - pF J Ω := by
      have a1 : (1 - prj E) * pF J Ω = pF J Ω := by
        rw [Matrix.sub_mul, Matrix.one_mul, h5, sub_zero]
      have a2 : pF J Ω * (1 - prj E) = pF J Ω := by
        rw [Matrix.mul_sub, Matrix.mul_one, h4, sub_zero]
      rw [Matrix.sub_mul (1 - prj E) (pF J Ω), Matrix.mul_sub (1 - prj E) (1 - prj E),
        one_sub_prj_sq, a1, Matrix.mul_sub (pF J Ω) (1 - prj E), a2, pF_sq hJ, sub_self, sub_zero]
    have := gram_psd (1 - prj E - pF J Ω)
    rwa [hs, hq] at this
  have h7 : pF J Ω - G0 hj Ω (J * Jᴴ * Ω) = -(G0 hj Ω (J * Jᴴ * Ω) - pF J Ω) := by abel
  rw [h7]
  refine (nuc_neg _).trans ((nuc_psd_le h6).trans (le_of_eq ?_))
  rw [trace_sub, map_sub, G0, prj_trace hE]; simp

theorem pF_trace {Ω : Matrix (Fin n) (Fin l) 𝕜} (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det) :
    RCLike.re (pF J Ω).trace = Fintype.card κ - l := by
  rw [pF, trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul, prj_trace hA, Fintype.card_fin]
end

/-- Forgetting the last columns of a Gaussian matrix. -/
theorem gam_first {ι : Type} [Fintype ι] [DecidableEq ι] (hj : j ≤ l) :
    MeasurePreserving (fun g : Fin l → EuclideanSpace 𝕜 ι => fun k : Fin j => g (Fin.castLE hj k))
      (gam 𝕜 ι l) (gam 𝕜 ι j) := by
  induction l, hj using Nat.le_induction with
  | base => exact MeasurePreserving.id _
  | succ l hl ih =>
    have h1 := measurePreserving_piFinSuccAbove
      (fun _ : Fin (l + 1) => stdGaussian (EuclideanSpace 𝕜 ι)) (Fin.last l)
    have h2 : MeasurePreserving (fun g : Fin (l + 1) → EuclideanSpace 𝕜 ι =>
        fun k : Fin l => g k.castSucc) (gam 𝕜 ι (l + 1)) (gam 𝕜 ι l) := by
      have := (measurePreserving_snd (μ := stdGaussian (EuclideanSpace 𝕜 ι))
        (ν := gam 𝕜 ι l)).comp h1
      have e : (fun g : Fin (l + 1) → EuclideanSpace 𝕜 ι => fun k : Fin l => g k.castSucc) =
          Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ => EuclideanSpace 𝕜 ι) (Fin.last l) := by
        funext g k
        simp [MeasurableEquiv.piFinSuccAbove]
        rfl
      rw [e]; exact this
    exact ih.comp h2

/-- The matrix whose range is removed is almost surely injective. -/
theorem cols_ae {κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    {J : Matrix (Fin n) κ 𝕜} (hJ : Jᴴ * J = 1) {C : Matrix (Fin n) ρ 𝕜} (hC : Cᴴ * C = 1)
    (hCJ : Cᴴ * J = 0) (hl : l ≤ Fintype.card κ) (hj : j ≤ l) (hjρ : j ≤ Fintype.card ρ) :
    ∀ᵐ g ∂(gam 𝕜 (Fin n) l),
      IsUnit ((cols hj (col g) (J * Jᴴ * col g))ᴴ * cols hj (col g) (J * Jᴴ * col g)).det := by
  have h1 : ∀ᵐ g ∂(gam 𝕜 (Fin n) l), IsUnit ((Jᴴ * col g)ᴴ * (Jᴴ * col g)).det :=
    gam_ae (p := l) (s := fun M => IsUnit (Mᴴ * M).det) Jᴴ (by rwa [conjTranspose_conjTranspose])
      (ae_indep hl)
  have h2 : ∀ᵐ g ∂(gam 𝕜 (Fin n) l),
      IsUnit ((Cᴴ * col fun k : Fin j => g (Fin.castLE hj k))ᴴ *
        (Cᴴ * col fun k : Fin j => g (Fin.castLE hj k))).det :=
    (gam_first (𝕜 := 𝕜) (ι := Fin n) hj).quasiMeasurePreserving.ae
      (gam_ae (p := j) (s := fun M => IsUnit (Mᴴ * M).det) Cᴴ
        (by rwa [conjTranspose_conjTranspose]) (ae_indep hjρ))
  filter_upwards [h1, h2] with g hg1 hg2
  rw [gram_unit_iff] at hg1 hg2 ⊢
  intro v hv
  set Ω : Matrix (Fin n) (Fin l) 𝕜 := col g with hΩ
  -- extend the second block by zero
  let b : Fin l → 𝕜 := fun k => if h : k.1 < j then v (.inr ⟨k.1, h⟩) else 0
  let a : Fin l → 𝕜 := fun k => v (.inl k)
  have hb : ∀ M : Matrix (Fin n) (Fin l) 𝕜, ∀ i,
      ∑ k : Fin j, M i (Fin.castLE hj k) * v (.inr k) = (M *ᵥ b) i := by
    intro M i
    rw [mulVec, dotProduct]
    refine Finset.sum_of_injOn (Fin.castLE hj) (Fin.castLE_injective hj).injOn
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun k _ hk => ?_) (fun k _ => ?_)
    · have : ¬ k.1 < j := fun h => hk ⟨⟨k.1, h⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
      simp [b, this]
    · simp [b]
  have h3 : Ω *ᵥ a + (J * Jᴴ * Ω) *ᵥ b = 0 := by
    funext i
    have := congrFun hv i
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, cols, of_apply, Sum.elim_inl,
      Sum.elim_inr] at this
    rw [hb (J * Jᴴ * Ω) i] at this
    exact this
  have h4 : (Jᴴ * Ω) *ᵥ (a + b) = 0 := by
    have := congrArg (fun x => Jᴴ *ᵥ x) h3
    simp only [mulVec_add, mulVec_mulVec, mulVec_zero] at this
    rw [show Jᴴ * (J * Jᴴ * Ω) = Jᴴ * Ω by
      rw [Matrix.mul_assoc J, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul], ← mulVec_add] at this
    exact this
  have h5 : a + b = 0 := hg1 _ h4
  have h6 : (Cᴴ * Ω) *ᵥ a = 0 := by
    have := congrArg (fun x => Cᴴ *ᵥ x) h3
    simp only [mulVec_add, mulVec_mulVec, mulVec_zero] at this
    rwa [show Cᴴ * (J * Jᴴ * Ω) = 0 by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hCJ, Matrix.zero_mul, Matrix.zero_mul],
      zero_mulVec, add_zero] at this
  have h7 : (Cᴴ * Ω) *ᵥ b = 0 := by
    have : b = -a := eq_neg_of_add_eq_zero_right h5
    rw [this, mulVec_neg, h6, neg_zero]
  have h8 : (fun k : Fin j => v (.inr k)) = 0 := by
    refine hg2 _ ?_
    funext i
    have h9 := congrFun h7 i
    have h10 : (col fun k => g (Fin.castLE hj k)) *ᵥ (fun k : Fin j => v (.inr k)) = Ω *ᵥ b := by
      funext t
      rw [← hb Ω t]; rfl
    rw [← mulVec_mulVec] at h9 ⊢
    rw [h10]; exact h9
  have h9 : b = 0 := by
    funext k
    by_cases h : k.1 < j
    · simp only [b, h, dif_pos]; exact congrFun h8 ⟨k.1, h⟩
    · simp [b, h]
  have h10 : a = 0 := by rwa [h9, add_zero] at h5
  funext i
  rcases i with i | i
  · exact congrFun h10 i
  · exact congrFun h8 i

theorem G0_app_meas (hj : j ≤ l) (M : Matrix (Fin n) (Fin n) 𝕜) :
    Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => G0 hj (col g) (M * col g) := by
  have h1 : Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => M * col g :=
    meas_const_mul _ col_meas
  have h2 : Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => (col g, M * col g) :=
    col_meas.prodMk h1
  have h3 := (G0_meas (𝕜 := 𝕜) (n := n) hj).comp h2
  simpa only [Function.comp_def] using h3

/-- Continuity of the correction at the identity. -/
theorem G0_tendsto {κ : Type} [Fintype κ] [DecidableEq κ] {J : Matrix (Fin n) κ 𝕜} (hj : j ≤ l)
    (Ω : Matrix (Fin n) (Fin l) 𝕜)
    (hg : IsUnit ((cols hj Ω (J * Jᴴ * Ω))ᴴ * cols hj Ω (J * Jᴴ * Ω)).det) :
    Tendsto (fun w : κ → ℝ => nuclearNorm (G0 hj Ω (J * Jᴴ * Ω) - G0 hj Ω (J * dg 𝕜 w * Jᴴ * Ω)))
      (𝓝 1) (𝓝 0) := by
  have hdg : Continuous fun w : κ → ℝ => dg 𝕜 w := by
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    exact RCLike.continuous_ofReal.comp (continuous_apply i)
  let E : (κ → ℝ) → Matrix (Fin n) (Fin l ⊕ Fin j) 𝕜 := fun w =>
    cols hj Ω (J * dg 𝕜 w * Jᴴ * Ω)
  have hEc : Continuous E := by
    have h1 : Continuous fun w : κ → ℝ => J * dg 𝕜 w * Jᴴ * Ω :=
      ((continuous_const.matrix_mul hdg).matrix_mul continuous_const).matrix_mul continuous_const
    refine continuous_matrix fun a b => ?_
    rcases b with b | b
    · exact continuous_const
    · exact h1.matrix_elem a (Fin.castLE hj b)
  have hE1 : E 1 = cols hj Ω (J * Jᴴ * Ω) := by
    have : dg 𝕜 (1 : κ → ℝ) = 1 := by simp [dg]
    simp only [E, this, Matrix.mul_one]
  have hGc : Continuous fun w => (E w)ᴴ * E w := hEc.matrix_conjTranspose.matrix_mul hEc
  have hdet : ((E 1)ᴴ * E 1).det ≠ 0 := by rw [hE1]; exact hg.ne_zero
  have hinv : ContinuousAt (fun w => ((E w)ᴴ * E w)⁻¹) 1 := by
    have e : (fun w => ((E w)ᴴ * E w)⁻¹) =
        fun w => (((E w)ᴴ * E w).det)⁻¹ • ((E w)ᴴ * E w).adjugate := by
      funext w; rw [inv_def, Ring.inverse_eq_inv]
    rw [e]
    exact (hGc.matrix_det.continuousAt.inv₀ hdet).smul hGc.matrix_adjugate.continuousAt
  have hP : ContinuousAt (fun w => prj (E w)) 1 := by
    unfold prj
    have h1 : ContinuousAt (fun w => E w * ((E w)ᴴ * E w)⁻¹) 1 :=
      (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
        (hEc.continuousAt.prodMk hinv)
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (h1.prodMk hEc.matrix_conjTranspose.continuousAt)
  have hN : ContinuousAt (fun w => nuclearNorm (G0 hj Ω (J * Jᴴ * Ω) - (1 - prj (E w)))) 1 :=
    nuc_continuous.continuousAt.comp (continuousAt_const.sub (continuousAt_const.sub hP))
  have h2 : nuclearNorm (G0 hj Ω (J * Jᴴ * Ω) - (1 - prj (E 1))) = 0 := by
    rw [hE1, G0, sub_self]
    exact le_antisymm (by simpa using nuc_smul_le 0 (0 : Matrix (Fin n) (Fin n) 𝕜)) (nuc_nonneg _)
  have h3 := hN.tendsto
  rw [h2] at h3
  exact h3

/-- The mean change of the correction is small when all eigenvalues are nearly equal. -/
theorem G0_cont {κ : Type} [Fintype κ] [DecidableEq κ] {J : Matrix (Fin n) κ 𝕜} (hj : j ≤ l)
    (hE : ∀ᵐ g ∂(gam 𝕜 (Fin n) l),
      IsUnit ((cols hj (col g) (J * Jᴴ * col g))ᴴ * cols hj (col g) (J * Jᴴ * col g)).det)
    {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ∀ w : κ → ℝ, (∀ i, |w i - 1| ≤ ε) →
      ∫ g, nuclearNorm (G0 hj (col g) (J * Jᴴ * col g) - G0 hj (col g) (J * dg 𝕜 w * Jᴴ * col g))
        ∂(gam 𝕜 (Fin n) l) ≤ η := by
  let F : (κ → ℝ) → (Fin l → EuclideanSpace 𝕜 (Fin n)) → ℝ := fun w g =>
    nuclearNorm (G0 hj (col g) (J * Jᴴ * col g) - G0 hj (col g) (J * dg 𝕜 w * Jᴴ * col g))
  have hF : ∀ w, Measurable (F w) := fun w => meas_nuc (meas_sub
    (G0_app_meas hj _) (G0_app_meas hj _))
  have hlim : Tendsto (fun w => ∫ g, F w g ∂(gam 𝕜 (Fin n) l)) (𝓝 (1 : κ → ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _g : Fin l → EuclideanSpace 𝕜 (Fin n), (0 : ℝ) ∂(gam 𝕜 (Fin n) l) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (n + n : ℝ))
      (Eventually.of_forall fun w => (hF w).aestronglyMeasurable)
      (Eventually.of_forall fun w => ae_of_all _ fun g => ?_) (integrable_const _) ?_
    · rw [Real.norm_of_nonneg (nuc_nonneg _)]
      exact (nuc_sub_le _ _).trans (add_le_add (G0_nuc _ _ _) (G0_nuc _ _ _))
    · filter_upwards [hE] with g hg
      exact G0_tendsto hj (col g) hg
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ((tendsto_order.1 hlim).2 η hη)
  refine ⟨ε / 2, by positivity, fun w hw => (hb ?_).le⟩
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_) (half_lt_self hε)
  rw [Real.dist_eq]; exact hw i

/-- The pointwise gain. -/
theorem near0_pt {J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1) (hj : j ≤ l)
    {w : Fin 0 ⊕ Fin m → ℝ} (hw : ∀ i, 0 < w i) {d c : ℝ} (hd : ∀ i, d ≤ w i)
    {Ω : Matrix (Fin n) (Fin l) 𝕜} (hA : IsUnit ((Jᴴ * Ω)ᴴ * (Jᴴ * Ω)).det)
    (hE : IsUnit ((cols hj Ω (J * Jᴴ * Ω))ᴴ * cols hj Ω (J * Jᴴ * Ω)).det)
    (hc : 0 ≤ c) (hcd : c * nu Ω (J * dg 𝕜 w * Jᴴ * Ω) ≤ d) :
    nuclearNorm (J * dg 𝕜 w * Jᴴ - algG (G0 hj) c Ω (J * dg 𝕜 w * Jᴴ * Ω)) ≤
      RCLike.re (res (J * dg 𝕜 w * Jᴴ) Ω).trace - c * (nu Ω (J * dg 𝕜 w * Jᴴ * Ω) *
        ((2 * (m - l) - (n - (l + j)) : ℝ) -
          nuclearNorm (G0 hj Ω (J * Jᴴ * Ω) - G0 hj Ω (J * dg 𝕜 w * Jᴴ * Ω)))) := by
  set H := J * dg 𝕜 w * Jᴴ with hHd
  have hH : H.PosSemidef := low_psd hw
  have hK : IsUnit (Ωᴴ * (H * Ω)).det := by rw [hHd, low_K hJ]; exact dg_gram hw hA
  have hν : 0 ≤ nu Ω (H * Ω) := nu_nonneg hH
  have hle : ∀ x : EuclideanSpace 𝕜 (Fin n),
      c * nu Ω (H * Ω) * ⟪x, app (pF J Ω) x⟫ ≤ ⟪x, app H x⟫ := by
    intro x
    have h1 : ⟪x, app (pF J Ω) x⟫ ≤ ‖app Jᴴ x‖ ^ 2 := by
      have : ⟪x, app (pF J Ω) x⟫ = ‖app (pF J Ω) x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_app, app_app, pF_star, pF_sq hJ]
      rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) (pF_app_le hJ Ω x) 2
    calc _ ≤ c * nu Ω (H * Ω) * ‖app Jᴴ x‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hν)
      _ ≤ d * ‖app Jᴴ x‖ ^ 2 := mul_le_mul_of_nonneg_right hcd (sq_nonneg _)
      _ ≤ _ := low_quad_ge hJ hd x
  have h1 := err_split (G := G0 hj Ω (H * Ω)) hH hK (mul_nonneg hc hν) (pF_star Ω) (pF_mul Ω hA) hle
  refine h1.trans ?_
  have ht := pF_trace hJ hA
  have h2 := G0_iso hJ hj hA hE
  have h3 : nuclearNorm (pF J Ω - G0 hj Ω (H * Ω)) ≤ (n - (l + j)) - RCLike.re (pF J Ω).trace +
      nuclearNorm (G0 hj Ω (J * Jᴴ * Ω) - G0 hj Ω (H * Ω)) := by
    have e : pF J Ω - G0 hj Ω (H * Ω) = (pF J Ω - G0 hj Ω (J * Jᴴ * Ω)) +
        (G0 hj Ω (J * Jᴴ * Ω) - G0 hj Ω (H * Ω)) := by abel
    rw [e]; exact (nuc_add_le _ _).trans (add_le_add h2 le_rfl)
  have ht' : RCLike.re (pF J Ω).trace = m - l := by rw [ht]; simp
  rw [ht'] at h3 ⊢
  have h4 : (2 * (m - l) - (n - (l + j)) : ℝ) -
      nuclearNorm (G0 hj Ω (J * Jᴴ * Ω) - G0 hj Ω (H * Ω)) ≤
      (m - l) - nuclearNorm (pF J Ω - G0 hj Ω (H * Ω)) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc hν)
  rw [mul_assoc] at h5
  linarith

/-- A fixed frame and its complement. -/
theorem frame0 (hn : m ≤ n) : ∃ J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜, Jᴴ * J = 1 ∧
    ∃ C : Matrix (Fin n) (Fin (n - m)) 𝕜, Cᴴ * C = 1 ∧ Cᴴ * J = 0 := by
  let τ : Fin 0 ⊕ Fin m → Fin n := fun i => Fin.castLE (by omega) (finSumFinEquiv i)
  have hτ : Function.Injective τ :=
    (Fin.castLE_injective (by omega)).comp finSumFinEquiv.injective
  let ω : Fin (n - m) → Fin n := fun k => ⟨m + k.1, by omega⟩
  have hω : Function.Injective ω := fun a b h => by
    have h1 := congrArg Fin.val h
    simp only [ω] at h1
    exact Fin.ext (by omega)
  have hne : ∀ a b, ω a ≠ τ b := by
    intro a b h
    have h1 := congrArg Fin.val h
    have h2 := (finSumFinEquiv b).2
    simp only [ω, τ, Fin.val_castLE] at h1
    omega
  clear_value τ ω
  refine ⟨(1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id τ, ?_,
    (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id ω, ?_, ?_⟩
  · ext a b; simp [mul_apply, one_apply, hτ.eq_iff, eq_comm]
  · ext a b; simp [mul_apply, one_apply, hω.eq_iff, eq_comm]
  · ext a b; simp [mul_apply, one_apply, hne]

theorem lo_meas (J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜) :
    Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => lowNu m (col g) (kap1 (Jᴴ * col g)) :=
  lowNu_meas col_meas (kap1_meas.comp (meas_const_mul _ col_meas))

theorem lo_int (J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜) :
    Integrable (fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => lowNu m (col g) (kap1 (Jᴴ * col g)))
      (gam 𝕜 (Fin n) l) :=
  Integrable.of_bound (lo_meas J).aestronglyMeasurable 1 (ae_of_all _ fun g => by
    rw [Real.norm_of_nonneg (lowNu_nonneg _ (kap1_nonneg _))]; exact lowNu_le _ _)

theorem lowNu_pos (hm : 0 < m) {Ω : Matrix (Fin n) (Fin l) 𝕜} (hf : 0 < frobSq Ω) {k : ℝ}
    (hk : 0 < k) : 0 < lowNu m Ω k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact lt_min zero_lt_one (by positivity)

/-- The mean of the lower bound of `ν` is positive. -/
theorem lo_pos (hl0 : 0 < l) (hm : 0 < m) (hlm : l ≤ m) {J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜}
    (hJ : Jᴴ * J = 1) : 0 < ∫ g, lowNu m (col g) (kap1 (Jᴴ * col g)) ∂(gam 𝕜 (Fin n) l) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : ∀ g : Fin l → EuclideanSpace 𝕜 (Fin n), 0 ≤ lowNu m (col g) (kap1 (Jᴴ * col g)) :=
    fun g => lowNu_nonneg _ (kap1_nonneg _)
  refine (integral_nonneg h0).lt_of_ne' fun h1 => ?_
  rw [integral_eq_zero_iff_of_nonneg h0 (lo_int J)] at h1
  obtain ⟨g, hg1, hg2⟩ := (h1.and (low_ae hJ (l := l) (by omega))).exists
  have hAu := om_unit hJ hg2
  have hk : 0 < kap1 (Jᴴ * col g) := kap1_pos hl0 hg2
  have hf : 0 < frobSq (col g) := by
    have : Nonempty (Fin l) := ⟨⟨0, hl0⟩⟩
    have h1 : ((col g)ᴴ * col g).PosDef :=
      (gram_psd _).posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hAu)
    have h2 := (RCLike.pos_iff.1 h1.trace_pos).1
    rwa [← frobSq_eq, RCLike.ofReal_re] at h2
  exact (lowNu_pos hm hf hk).ne' hg1

/-- Rotation from one frame to another. -/
theorem rot_int {F : (Fin l → EuclideanSpace 𝕜 (Fin n)) → ℝ} (hF : Measurable F)
    {V : Matrix (Fin n) (Fin n) 𝕜} (hV : V * Vᴴ = 1) :
    ∫ g, F (fun k => app Vᴴ (g k)) ∂(gam 𝕜 (Fin n) l) = ∫ g, F g ∂(gam 𝕜 (Fin n) l) := by
  have hmp := gam_unitary (𝕜 := 𝕜) (p := l) Vᴴ
    (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hV)
  have h1 := integral_map (μ := gam 𝕜 (Fin n) l) hmp.measurable.aemeasurable (f := F)
    hF.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  exact h1.symm

theorem lo_rot {J₀ : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜} {V : Matrix (Fin n) (Fin n) 𝕜}
    (hV : V * Vᴴ = 1) : ∫ g, lowNu m (col g) (kap1 ((V * J₀)ᴴ * col g)) ∂(gam 𝕜 (Fin n) l) =
      ∫ g, lowNu m (col g) (kap1 (J₀ᴴ * col g)) ∂(gam 𝕜 (Fin n) l) := by
  rw [← rot_int (lo_meas J₀) hV]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [col_app, lowNu]
  rw [frobSq_unitary_mul Vᴴ (by rwa [conjTranspose_conjTranspose]), conjTranspose_mul,
    Matrix.mul_assoc]

theorem unit_rot {J₀ : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜} (hj : j ≤ l)
    {V : Matrix (Fin n) (Fin n) 𝕜} (hVu : Vᴴ * V = 1) (hV : V * Vᴴ = 1)
    (h : ∀ᵐ g ∂(gam 𝕜 (Fin n) l),
      IsUnit ((cols hj (col g) (J₀ * J₀ᴴ * col g))ᴴ * cols hj (col g) (J₀ * J₀ᴴ * col g)).det) :
    ∀ᵐ g ∂(gam 𝕜 (Fin n) l), IsUnit ((cols hj (col g) (V * J₀ * (V * J₀)ᴴ * col g))ᴴ *
      cols hj (col g) (V * J₀ * (V * J₀)ᴴ * col g)).det := by
  have hmp := gam_unitary (𝕜 := 𝕜) (p := l) Vᴴ (by rwa [conjTranspose_conjTranspose])
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with g hg
  rw [col_app] at hg
  have e0 : col g = V * (Vᴴ * col g) := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have e1 : V * J₀ * (V * J₀)ᴴ * col g = V * (J₀ * J₀ᴴ * (Vᴴ * col g)) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have e : cols hj (col g) (V * J₀ * (V * J₀)ᴴ * col g) =
      V * cols hj (Vᴴ * col g) (J₀ * J₀ᴴ * (Vᴴ * col g)) := by
    rw [← cols_mul, ← e0, ← e1]
  rw [e, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVu, Matrix.one_mul]
  exact hg

/-- The change of the correction. -/
noncomputable def dl (hj : j ≤ l) (J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜) (w : Fin 0 ⊕ Fin m → ℝ)
    (Ω : Matrix (Fin n) (Fin l) 𝕜) : ℝ :=
  nuclearNorm (G0 hj Ω (J * Jᴴ * Ω) - G0 hj Ω (J * dg 𝕜 w * Jᴴ * Ω))

theorem dl_nonneg (hj : j ≤ l) (J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜) (w : Fin 0 ⊕ Fin m → ℝ)
    (Ω : Matrix (Fin n) (Fin l) 𝕜) : 0 ≤ dl hj J w Ω := nuc_nonneg _

theorem dl_le (hj : j ≤ l) (J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜) (w : Fin 0 ⊕ Fin m → ℝ)
    (Ω : Matrix (Fin n) (Fin l) 𝕜) : dl hj J w Ω ≤ n + n :=
  (nuc_sub_le _ _).trans (add_le_add (G0_nuc _ _ _) (G0_nuc _ _ _))

theorem dl_meas (hj : j ≤ l) (J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜) (w : Fin 0 ⊕ Fin m → ℝ) :
    Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => dl hj J w (col g) := by
  unfold dl
  exact meas_nuc (meas_sub (G0_app_meas hj _) (G0_app_meas hj _))

theorem dl_int (hj : j ≤ l) (J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜) (w : Fin 0 ⊕ Fin m → ℝ) :
    Integrable (fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => dl hj J w (col g)) (gam 𝕜 (Fin n) l) :=
  Integrable.of_bound (dl_meas hj J w).aestronglyMeasurable (n + n) (ae_of_all _ fun g => by
    rw [Real.norm_of_nonneg (dl_nonneg _ _ _ _)]; exact dl_le _ _ _ _)

theorem dl_rot (hj : j ≤ l) {J₀ : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜} {V : Matrix (Fin n) (Fin n) 𝕜}
    (hVu : Vᴴ * V = 1) (hV : V * Vᴴ = 1) (w : Fin 0 ⊕ Fin m → ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∫ g, dl hj (V * J₀) w (col g) ∂(gam 𝕜 (Fin n) l) ≤
      ∫ g, dl hj J₀ (fun i => t * w i) (col g) ∂(gam 𝕜 (Fin n) l) := by
  rw [← rot_int (dl_meas hj J₀ _) hV]
  have hmp := gam_unitary (𝕜 := 𝕜) (p := l) Vᴴ (by rwa [conjTranspose_conjTranspose])
  refine integral_mono (dl_int _ _ _) (hmp.integrable_comp_of_integrable (dl_int hj J₀ _)) fun g => ?_
  simp only [col_app]
  set Ω := Vᴴ * col g with hΩ
  have e0 : col g = V * Ω := by rw [hΩ, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have e1 : V * J₀ * (V * J₀)ᴴ * (V * Ω) = V * (J₀ * J₀ᴴ * Ω) := by
    calc _ = V * (J₀ * (J₀ᴴ * ((Vᴴ * V) * Ω))) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVu, Matrix.one_mul, Matrix.mul_assoc J₀]
  have e2 : V * J₀ * dg 𝕜 w * (V * J₀)ᴴ * (V * Ω) = V * (J₀ * dg 𝕜 w * J₀ᴴ * Ω) := by
    calc _ = V * (J₀ * (dg 𝕜 w * (J₀ᴴ * ((Vᴴ * V) * Ω)))) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVu, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have e3 : J₀ * dg 𝕜 (fun i => t * w i) * J₀ᴴ * Ω = (t : 𝕜) • (J₀ * dg 𝕜 w * J₀ᴴ * Ω) := by
    have : dg 𝕜 (fun i => t * w i) = (t : 𝕜) • dg 𝕜 w := by
      rw [dg, dg, ← diagonal_smul]; congr 1; funext i
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [this]; simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [e0, dl, dl, e1, e2, G0_conj hj hVu, G0_conj hj hVu, e3, G0_smul hj _ _ ht,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact nuc_conj hVu _

/-- The mean gain for one matrix. -/
theorem near_z_gain (hl0 : 0 < l) (hm : 0 < m) (hlm : l ≤ m) (hj : j ≤ l) {β a c : ℝ} (hβ : 0 < β)
    (hgain : (1 : ℝ) ≤ 2 * (m - l) - (n - (l + j)))
    {J : Matrix (Fin n) (Fin 0 ⊕ Fin m) 𝕜} (hJ : Jᴴ * J = 1) {w : Fin 0 ⊕ Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {T : ℝ} (hTd : T = ∑ k, w (.inr k)) (hT0 : 0 < T)
    (hdw : ∀ i, T / (2 * m) ≤ w i) (hc0 : 0 ≤ c) (hcT : c * T ≤ T / (2 * m))
    (hE : ∀ᵐ g ∂(gam 𝕜 (Fin n) l),
      IsUnit ((cols hj (col g) (J * Jᴴ * col g))ᴴ * cols hj (col g) (J * Jᴴ * col g)).det)
    (ha : ∫ g, lowNu m (col g) (kap1 (Jᴴ * col g)) ∂(gam 𝕜 (Fin n) l) = a)
    (hΔ : ∫ g, dl hj J w (col g) ∂(gam 𝕜 (Fin n) l) ≤ a / 2)
    (hSB : ∫⁻ g, ENNReal.ofReal (RCLike.re (res (J * dg 𝕜 w * Jᴴ) (col g)).trace)
      ∂(gam 𝕜 (Fin n) l) ≤ ENNReal.ofReal (β * T)) :
    ∫⁻ g, ENNReal.ofReal (nuclearNorm (J * dg 𝕜 w * Jᴴ -
        algG (G0 hj) c (col g) (J * dg 𝕜 w * Jᴴ * col g))) ∂(gam 𝕜 (Fin n) l) ≤
      ENNReal.ofReal (β * T - c * (a / 2 * T)) := by
  have hA := low_ae hJ (l := l) (by omega)
  have hpsd := low_psd (J := J) hw
  have hnear : ∀ᵐ g ∂(gam 𝕜 (Fin n) l), c * nu (col g) (J * dg 𝕜 w * Jᴴ * col g) ≤ T / (2 * m) →
      nuclearNorm (J * dg 𝕜 w * Jᴴ - algG (G0 hj) c (col g) (J * dg 𝕜 w * Jᴴ * col g)) ≤
        RCLike.re (res (J * dg 𝕜 w * Jᴴ) (col g)).trace - c * (nu (col g) (J * dg 𝕜 w * Jᴴ * col g) *
          ((2 * (m - l) - (n - (l + j)) : ℝ) - dl hj J w (col g))) := by
    filter_upwards [hA, hE] with g hg hEg h
    exact near0_pt hJ hj hw hdw hg hEg hc0 h
  have hνT : ∀ᵐ g ∂(gam 𝕜 (Fin n) l), nu (col g) (J * dg 𝕜 w * Jᴴ * col g) ≤ T :=
    hA.mono fun g hg => hTd ▸ nu_le_tail hJ hl0 hw hg
  have hlo : ∀ᵐ g ∂(gam 𝕜 (Fin n) l), T * lowNu m (col g) (kap1 (Jᴴ * col g)) ≤
      nu (col g) (J * dg 𝕜 w * Jᴴ * col g) := hA.mono fun g hg => nu_low hm hl0 hJ hw hT0 hdw hg
  have hν0 : ∀ g : Fin l → EuclideanSpace 𝕜 (Fin n),
      0 ≤ nu (col g) (J * dg 𝕜 w * Jᴴ * col g) := fun g => nu_nonneg hpsd
  have mS : Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin n) =>
      RCLike.re (res (J * dg 𝕜 w * Jᴴ) (col g)).trace :=
    RCLike.measurable_re.comp (meas_trace ((res_meas _).comp col_meas))
  have hS0 : ∀ᵐ g ∂(gam 𝕜 (Fin n) l), 0 ≤ RCLike.re (res (J * dg 𝕜 w * Jᴴ) (col g)).trace :=
    hA.mono fun g hg => trace_psd (res_psd hpsd (by rw [low_K hJ]; exact dg_gram hw hg))
  have mν : Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin n) =>
      nu (col g) (J * dg 𝕜 w * Jᴴ * col g) := by
    have mH : Measurable fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => J * dg 𝕜 w * Jᴴ * col g :=
      meas_const_mul _ col_meas
    exact (RCLike.measurable_re.comp (meas_trace (meas_mul (meas_mul col_meas
      (meas_inv (meas_mul (meas_star col_meas) mH))) (meas_star col_meas)))).inv
  generalize J * dg 𝕜 w * Jᴴ = H at *
  set u : ℝ := 2 * (m - l) - (n - (l + j)) with hu
  clear_value u
  have hxi : Integrable (fun g : Fin l → EuclideanSpace 𝕜 (Fin n) =>
      nu (col g) (H * col g) * (u - dl hj J w (col g))) (gam 𝕜 (Fin n) l) := by
    refine Integrable.of_bound (mν.mul (measurable_const.sub (dl_meas hj J w))).aestronglyMeasurable
      (T * (u + (n + n))) (hνT.mono fun g hg => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hν0 g)]
    refine mul_le_mul hg ?_ (abs_nonneg _) hT0.le
    have h1 := dl_nonneg hj J w (col g)
    have h2 := dl_le hj J w (col g)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hKx : a / 2 * T ≤ ∫ g, nu (col g) (H * col g) * (u - dl hj J w (col g))
      ∂(gam 𝕜 (Fin n) l) := by
    have h1 : ∫ g, (T * lowNu m (col g) (kap1 (Jᴴ * col g)) - T * dl hj J w (col g))
        ∂(gam 𝕜 (Fin n) l) ≤ ∫ g, nu (col g) (H * col g) * (u - dl hj J w (col g))
          ∂(gam 𝕜 (Fin n) l) := by
      refine integral_mono_ae (((lo_int J).const_mul T).sub ((dl_int hj J w).const_mul T)) hxi ?_
      filter_upwards [hνT, hlo] with g hν h1
      have h2 := dl_nonneg hj J w (col g)
      have h3 := mul_le_mul_of_nonneg_right hν h2
      have h4 := mul_le_mul_of_nonneg_left hgain (hν0 g)
      linarith
    rw [integral_sub ((lo_int J).const_mul T) ((dl_int hj J w).const_mul T), integral_const_mul,
      integral_const_mul, ha] at h1
    have h2 := mul_le_mul_of_nonneg_left hΔ hT0.le
    linarith
  refine gain_int mS hS0 (by positivity) hSB hxi hKx hc0 (fun g => nuc_nonneg _) ?_
  filter_upwards [hνT, hnear] with g hν h
  exact h ((mul_le_mul_of_nonneg_left hν hc0).trans hcT)

theorem near_z (hl0 : 0 < l) (hp0 : 0 < p) (hpm : p + alpha 𝕜 < m) (hc : p + l = m)
    (hn : m ≤ n) (h2 : n < 2 * m) : NearGain 𝕜 n l p 0 m := by
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨j, hjd⟩ : ∃ j, j = min l (n - m) := ⟨_, rfl⟩
  have hj : j ≤ l := by omega
  have hβ := bet_pos (𝕜 := 𝕜) (q := 0) hp0 hpm
  obtain ⟨J₀, hJ₀, C, hC, hCJ⟩ := frame0 (𝕜 := 𝕜) hn
  have hE₀ := cols_ae (l := l) hJ₀ hC hCJ (by simp; omega) hj (by simp; omega)
  have ha0 := lo_pos hl0 hm (by omega) hJ₀
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ g, lowNu m (col g) (kap1 (J₀ᴴ * col g)) ∂(gam 𝕜 (Fin n) l) := ⟨_, rfl⟩
  rw [← ha] at ha0
  have hgain : (1 : ℝ) ≤ 2 * (m - l) - (n - (l + j)) := by
    have : n + l + 1 ≤ 2 * m + j := by omega
    have : ((n + l + 1 : ℕ) : ℝ) ≤ (2 * m + j : ℕ) := by exact_mod_cast this
    push_cast at this; linarith
  obtain ⟨ε, hε, hcont⟩ := G0_cont hj hE₀ (half_pos ha0)
  refine ⟨G0 hj, G0_meas hj, G0_nuc hj, min ε (1 / 2), 1, a / 2, 1 / (2 * m),
    lt_min hε (by norm_num), one_pos, by positivity, by positivity,
    fun J hJ w hw hnear _ c hc0 hcc => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ k, w (.inr k) := ⟨_, rfl⟩
  rw [← hT] at hnear ⊢
  have hT0 : 0 < T := hT ▸ Finset.sum_pos (fun j _ => hw _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hdw : ∀ i, T / (2 * m) ≤ w i := by
    rintro (i | k)
    · exact i.elim0
    · have h1 := (abs_le.1 (hnear k)).1
      have h2 := mul_le_mul_of_nonneg_right (min_le_right ε (1 / 2)) hT0.le
      rw [div_le_iff₀ (by positivity)]
      linarith
  have hcT : c * T ≤ T / (2 * m) := by
    have := mul_le_mul_of_nonneg_right hcc hT0.le
    rwa [one_div, inv_mul_eq_div] at this
  obtain ⟨V, hV⟩ := frame_trans J₀ J hJ₀ hJ
  have hVu : V.1ᴴ * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
  have hVu' : V.1 * V.1ᴴ = 1 := mem_unitaryGroup_iff.1 V.2
  have hw' : ∀ i, |m / T * w i - 1| ≤ ε := by
    rintro (i | k)
    · exact i.elim0
    · have h1 := (hnear k).trans (mul_le_mul_of_nonneg_right (min_le_left ε (1 / 2)) hT0.le)
      have e : m / T * w (.inr k) - 1 = (m * w (.inr k) - T) / T := by field_simp
      rw [e, abs_div, abs_of_pos hT0, div_le_iff₀ hT0]; exact h1
  have hSB : ∫⁻ g, ENNReal.ofReal (RCLike.re (res (J * dg 𝕜 w * Jᴴ) (col g)).trace)
      ∂(gam 𝕜 (Fin n) l) ≤ ENNReal.ofReal (bet 𝕜 0 m p * T) := by
    rw [low_mean hJ, hT]; exact base_le (𝕜 := 𝕜) hpm (by omega) hw
  have h1 := near_z_gain hl0 hm (by omega) hj hβ hgain hJ hw hT hT0 hdw hc0.le hcT
    (by rw [← hV]; exact unit_rot hj hVu hVu' hE₀) (by rw [← hV, lo_rot hVu', ← ha])
    (by
      rw [← hV]
      exact (dl_rot hj hVu hVu' w (t := m / T) (by positivity)).trans (hcont _ hw')) hSB
  refine h1.trans (le_of_eq ?_)
  congr 1; ring

end SketchReal
