import SketchReal.GenAvg

/-! Part (d): generalised Nyström approximation is not worst-case optimal among methods with
full-rank random embeddings. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal ComplexOrder

namespace SketchReal
set_option linter.unusedSectionVars false

variable {𝕜 : Type} [RCLike 𝕜] {a b d n k l r q : ℕ}

/-! ### Definitions -/

/-- The four Penrose equations: `X` is the pseudoinverse of `M`. -/
structure IsMP (M : Matrix (Fin a) (Fin b) 𝕜) (X : Matrix (Fin b) (Fin a) 𝕜) : Prop where
  mxm : M * X * M = M
  xmx : X * M * X = X
  mx : (M * X)ᴴ = M * X
  xm : (X * M)ᴴ = X * M

theorem exists_mp (M : Matrix (Fin a) (Fin b) 𝕜) : ∃ X, IsMP M X := by
  have hH := isHermitian_conjTranspose_mul_self M
  let V : Matrix (Fin b) (Fin b) 𝕜 := Matrix.of fun i j => hH.eigenvectorBasis j i
  have hV : Vᴴ * V = 1 := (orth_cols V).2 hH.eigenvectorBasis.orthonormal
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  let e := hH.eigenvalues
  let D : Matrix (Fin b) (Fin b) 𝕜 := diagonal fun i => (e i : 𝕜)
  let D' : Matrix (Fin b) (Fin b) 𝕜 := diagonal fun i => ((e i)⁻¹ : 𝕜)
  have hD : Mᴴ * M * V = V * D := by
    ext i j
    have := congrFun (hH.mulVec_eigenvectorBasis j) i
    simp only [D, mul_diagonal]
    rw [mul_apply]
    simp only [mulVec, dotProduct, Pi.smul_apply, RCLike.real_smul_eq_coe_mul] at this
    rw [mul_comm (V i j)]
    exact this
  have hG : Mᴴ * M = V * D * Vᴴ := by
    rw [← hD, Matrix.mul_assoc, hV', Matrix.mul_one]
  have hDs : D'ᴴ = D' := by
    simp only [D', diagonal_conjTranspose]
    congr 1; funext i; simp
  have h1 : D * D' * D = D := by
    simp only [D, D', diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : (e i : 𝕜) = 0
    · simp [h]
    · field_simp
  have h2 : D' * D * D' = D' := by
    simp only [D, D', diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : (e i : 𝕜) = 0
    · simp [h]
    · field_simp
  have hcomm : (D' * D)ᴴ = D' * D := by
    simp only [D, D', diagonal_mul_diagonal, diagonal_conjTranspose]
    congr 1; funext i; simp
  let K := V * D' * Vᴴ
  have hKs : Kᴴ = K := by
    simp only [K, conjTranspose_mul, conjTranspose_conjTranspose, hDs, Matrix.mul_assoc]
  have hKG : K * (Mᴴ * M) = V * (D' * D) * Vᴴ := by
    calc _ = V * D' * (Vᴴ * V) * D * Vᴴ := by rw [hG]; simp only [K, Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hGKG : Mᴴ * M * (K * (Mᴴ * M)) = Mᴴ * M := by
    calc _ = V * D * (Vᴴ * V) * (D' * D) * Vᴴ := by rw [hKG, hG]; simp only [Matrix.mul_assoc]
      _ = V * (D * D' * D) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, hG]
  have hKGK : K * (Mᴴ * M) * K = K := by
    calc _ = V * (D' * D) * (Vᴴ * V) * D' * Vᴴ := by rw [hKG]; simp only [K, Matrix.mul_assoc]
      _ = V * (D' * D * D') * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]
  refine ⟨K * Mᴴ, ?_, ?_, ?_, ?_⟩
  · set F := M * (K * Mᴴ) * M - M with hF
    have hz : Mᴴ * F = 0 := by
      rw [hF, Matrix.mul_sub, sub_eq_zero]
      calc _ = Mᴴ * M * (K * (Mᴴ * M)) := by simp only [Matrix.mul_assoc]
        _ = _ := hGKG
    have h3 : Fᴴ * F = 0 := by
      have : F = M * (K * Mᴴ * M - 1) := by
        rw [hF, Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      conv_lhs => rw [this, conjTranspose_mul, ← this, Matrix.mul_assoc, hz, Matrix.mul_zero]
    exact sub_eq_zero.1 (conjTranspose_mul_self_eq_zero.1 h3)
  · calc _ = K * (Mᴴ * M) * K * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hKGK]
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hKs, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hKG, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hcomm]
    simp only [Matrix.mul_assoc]

theorem IsMP.unique {M : Matrix (Fin a) (Fin b) 𝕜} {X Y : Matrix (Fin b) (Fin a) 𝕜}
    (hX : IsMP M X) (hY : IsMP M Y) : X = Y := by
  have h1 : M * X = M * Y := by
    calc M * X = (M * X)ᴴ := hX.mx.symm
      _ = ((M * Y) * (M * X))ᴴ := by
        rw [← Matrix.mul_assoc (M * Y), hY.mxm]
      _ = M * X * (M * Y) := by rw [conjTranspose_mul, hX.mx, hY.mx]
      _ = M * Y := by rw [← Matrix.mul_assoc, hX.mxm]
  have h2 : X * M = Y * M := by
    calc X * M = (X * M)ᴴ := hX.xm.symm
      _ = ((X * M) * (Y * M))ᴴ := by
        rw [Matrix.mul_assoc X, ← Matrix.mul_assoc M, hY.mxm]
      _ = Y * M * (X * M) := by rw [conjTranspose_mul, hX.xm, hY.xm]
      _ = Y * M := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, hX.mxm]
  calc X = X * M * X := hX.xmx.symm
    _ = Y * M * Y := by rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2]
    _ = Y := hY.xmx

/-- The Moore–Penrose pseudoinverse. -/
noncomputable def pinv (M : Matrix (Fin a) (Fin b) 𝕜) : Matrix (Fin b) (Fin a) 𝕜 :=
  (exists_mp M).choose

theorem pinv_spec (M : Matrix (Fin a) (Fin b) 𝕜) : IsMP M (pinv M) := (exists_mp M).choose_spec

theorem pinv_eq {M : Matrix (Fin a) (Fin b) 𝕜} (h : IsUnit (Mᴴ * M).det) : pinv M = lin M := by
  refine (pinv_spec M).unique ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, lin_mul h, Matrix.mul_one]
  · rw [lin_mul h, Matrix.one_mul]
  · have : M * lin M = prj M := by rw [lin, prj, Matrix.mul_assoc]
    rw [this, prj_star]
  · rw [lin_mul h, conjTranspose_one]

/-- Generalised Nyström approximation `A Ω (Ψ* A Ω)⁺ Ψ* A`. -/
noncomputable def genNys (Ω : Matrix (Fin n) (Fin l) 𝕜) (Ψ : Matrix (Fin d) (Fin k) 𝕜)
    (A : Matrix (Fin d) (Fin n) 𝕜) : Matrix (Fin d) (Fin n) 𝕜 :=
  A * Ω * pinv (Ψᴴ * (A * Ω)) * (Ψᴴ * A)

/-- Squared Frobenius error of the best approximation of rank at most `q`. -/
noncomputable def tailSq (q : ℕ) (A : Matrix (Fin d) (Fin n) 𝕜) : ℝ :=
  ⨅ B : {B : Matrix (Fin d) (Fin n) 𝕜 // B.rank ≤ q}, frobSq (A - B.1)

/-- Worst case, over matrices of rank `r`, of the mean squared error of a random approximation
relative to the best rank-`q` error. -/
noncomputable def worst {Θ : Type} [MeasurableSpace Θ] (P : Measure Θ) (r q : ℕ)
    (F : Θ → Matrix (Fin d) (Fin n) 𝕜 → Matrix (Fin d) (Fin n) 𝕜) : ℝ≥0∞ :=
  ⨆ (A : Matrix (Fin d) (Fin n) 𝕜) (_ : A.rank = r),
    (∫⁻ θ, ENNReal.ofReal (frobSq (A - F θ A)) ∂P) / ENNReal.ofReal (tailSq q A)

/-- The improved method `gnp` is generalised Nyström plus the correction `Ψ (Ψ* A - Ψ* GN)`. -/
theorem gnp_eq (Ω : Matrix (Fin n) (Fin l) 𝕜) (Ψ : Matrix (Fin d) (Fin k) 𝕜)
    (A : Matrix (Fin d) (Fin n) 𝕜)
    (h : IsUnit ((Ψᴴ * (A * Ω))ᴴ * (Ψᴴ * (A * Ω))).det) :
    gnp Ψ (A * Ω) (Ψᴴ * A) =
      genNys Ω Ψ A + Ψ * (Ψᴴ * A - Ψᴴ * genNys Ω Ψ A) := by
  rw [gnp, gnf, genNys, pinv_eq h]

/-! ### Rows of a matrix of given rank -/

theorem exists_rows (A : Matrix (Fin d) (Fin n) 𝕜) (hA : A.rank = r) :
    ∃ C : Matrix (Fin n) (Fin r) 𝕜, Cᴴ * C = 1 ∧ A * C * Cᴴ = A ∧
      ∃ X : Matrix (Fin d) (Fin r) 𝕜, C = Aᴴ * X := by
  let S := LinearMap.range (toEuclideanLin Aᴴ)
  have h1 : finrank 𝕜 S = r := by
    rw [← hA, ← rank_conjTranspose]
    let b := (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    let c := (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis
    have e : toEuclideanLin Aᴴ = toLin c b Aᴴ := by rw [toEuclideanLin_eq_toLin_orthonormal]
    rw [rank_eq_finrank_range_toLin Aᴴ b c, ← e]
  let b : OrthonormalBasis (Fin r) 𝕜 S := (stdOrthonormalBasis 𝕜 S).reindex (finCongr h1)
  let C : Matrix (Fin n) (Fin r) 𝕜 := Matrix.of fun i j => (b j : EuclideanSpace 𝕜 (Fin n)) i
  have hb := b.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  have hC : Cᴴ * C = 1 := (orth_cols C).2 hb
  have hx : ∀ j, ∃ x : EuclideanSpace 𝕜 (Fin d), toEuclideanLin Aᴴ x = b j := fun j => (b j).2
  choose x hx using hx
  have hCA : C * Cᴴ * Aᴴ = Aᴴ := by
    ext i j
    let w : S := ⟨toEuclideanLin Aᴴ (EuclideanSpace.single j 1), ⟨_, rfl⟩⟩
    have hw : ∀ i, (w : EuclideanSpace 𝕜 (Fin n)) i = Aᴴ i j := by
      intro i; simp [w, toLpLin_apply]
    have h2 := congrArg (fun v : S => (v : EuclideanSpace 𝕜 (Fin n)) i) (b.sum_repr w)
    simp only [hw] at h2
    rw [← h2, Matrix.mul_assoc, mul_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm]
    congr 1
    rw [b.repr_apply_apply, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, mul_apply,
      dotProduct]
    exact Finset.sum_congr rfl fun u _ => by
      rw [hw]; simp [C, mul_comm]
  refine ⟨C, hC, ?_, Matrix.of fun i j => x j i, ?_⟩
  · have := congrArg conjTranspose hCA
    simpa [conjTranspose_mul, Matrix.mul_assoc] using this
  · ext i j
    have := congrArg (fun v : EuclideanSpace 𝕜 (Fin n) => v i) (hx j)
    simp only [toLpLin_apply] at this
    change (b j : EuclideanSpace 𝕜 (Fin n)) i = _
    rw [← this]; simp [mulVec, dotProduct, mul_apply]

/-- A Gaussian sketch of a matrix of rank at least `ℓ` has independent columns. -/
theorem sketch_ae (hlr : l ≤ r) (A : Matrix (Fin d) (Fin n) 𝕜) (hA : A.rank = r) :
    ∀ᵐ g ∂(gam 𝕜 (Fin n) l), IsUnit ((A * col g)ᴴ * (A * col g)).det := by
  obtain ⟨C, hC, -, X, hX⟩ := exists_rows A hA
  filter_upwards [gam_ae (p := l) Cᴴ (by rw [conjTranspose_conjTranspose, hC])
    (s := fun M => IsUnit (Mᴴ * M).det) (ae_indep (𝕜 := 𝕜) (ι := Fin r) (by simpa using hlr))]
    with g hg
  rw [gram_unit_iff] at hg ⊢
  intro v hv
  apply hg
  have h1 : Cᴴ * col g = Xᴴ * (A * col g) := by
    rw [hX, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1, ← mulVec_mulVec, hv, mulVec_zero]

theorem prj_comp (Y : Matrix (Fin d) (Fin l) 𝕜) {T : Matrix (Fin l) (Fin l) 𝕜} (hT : IsUnit T.det) :
    prj (Y * T) = prj Y := by
  have := quot_inv Y Y T hT
  rw [prj, prj, this]

/-! ### The right embedding: randomised SVD error -/

/-- Mean squared error of the projection onto the range of `A Ω`, for a Gaussian `Ω`. -/
noncomputable def rsvd (l : ℕ) (A : Matrix (Fin d) (Fin n) 𝕜) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (frobSq ((1 - prj (A * col g)) * A)) ∂(gam 𝕜 (Fin n) l)

theorem rsvd_int_meas (A : Matrix (Fin d) (Fin n) 𝕜) :
    Measurable fun X : Matrix (Fin n) (Fin l) 𝕜 =>
      ENNReal.ofReal (frobSq ((1 - prj (A * X)) * A)) := by
  have h1 : Measurable fun X : Matrix (Fin n) (Fin l) 𝕜 => A * X :=
    meas_mul measurable_const measurable_id
  exact (meas_frob (meas_mul (meas_sub measurable_const (meas_mul (meas_mul h1
    (meas_inv (meas_mul (meas_star h1) h1))) (meas_star h1))) measurable_const)).ennreal_ofReal

theorem rsvd_haar (hln : l ≤ n) (A : Matrix (Fin d) (Fin n) 𝕜) {Ω : Matrix (Fin n) (Fin l) 𝕜}
    (hΩ : IsUnit (Ωᴴ * Ω).det) :
    ∫⁻ V : unitaryGroup (Fin n) 𝕜, ENNReal.ofReal
      (frobSq ((1 - prj (A * (V.1ᴴ * Ω))) * A)) ∂(haarU 𝕜 (Fin n)) = rsvd l A := by
  obtain ⟨T, hT, hC⟩ := exists_orth Ω hΩ
  rw [rsvd, ← haar_gauss (by simpa using hln) (Ω * T) hC _ (rsvd_int_meas A) (fun B T hT => by
    rw [← Matrix.mul_assoc, prj_comp _ hT])]
  refine lintegral_congr fun V => ?_
  have : A * ((V⁻¹).1 * (Ω * T)) = A * (V.1ᴴ * Ω) * T := by
    change A * (V.1ᴴ * (Ω * T)) = _
    simp only [Matrix.mul_assoc]
  rw [this, prj_comp _ hT]

theorem sketch_haar (hln : l ≤ n) (hlr : l ≤ r) (A : Matrix (Fin d) (Fin n) 𝕜) (hA : A.rank = r)
    {Ω : Matrix (Fin n) (Fin l) 𝕜} (hΩ : IsUnit (Ωᴴ * Ω).det) :
    ∀ᵐ V : unitaryGroup (Fin n) 𝕜 ∂(haarU 𝕜 (Fin n)),
      IsUnit ((A * (V.1ᴴ * Ω))ᴴ * (A * (V.1ᴴ * Ω))).det := by
  obtain ⟨T, hT, hC⟩ := exists_orth Ω hΩ
  have hms : MeasurableSet {X : Matrix (Fin n) (Fin l) 𝕜 | IsUnit ((A * X)ᴴ * (A * X)).det} := by
    have h1 : Measurable fun X : Matrix (Fin n) (Fin l) 𝕜 => ((A * X)ᴴ * (A * X)).det := by
      have := meas_mul (measurable_const (a := A)) (measurable_id (α := Matrix (Fin n) (Fin l) 𝕜))
      exact meas_det (meas_mul (meas_star this) this)
    have h2 : {X : Matrix (Fin n) (Fin l) 𝕜 | IsUnit ((A * X)ᴴ * (A * X)).det} =
        (fun X : Matrix (Fin n) (Fin l) 𝕜 => ((A * X)ᴴ * (A * X)).det) ⁻¹' {0}ᶜ := by
      ext X; simp [isUnit_iff_ne_zero]
    rw [h2]; exact h1 (measurableSet_singleton 0).compl
  filter_upwards [haar_ae (by simpa using hln) (Ω * T) hC hms (fun B T hT => by
    simp only [Set.mem_setOf_eq]
    rw [← Matrix.mul_assoc A B T]
    exact gram_unit_mul hT) (sketch_ae hlr A hA)] with V hV

  rw [← Matrix.mul_assoc V.1ᴴ, ← Matrix.mul_assoc A] at hV
  exact (gram_unit_mul hT).1 hV

theorem frob_proj_le {P : Matrix (Fin d) (Fin d) 𝕜} (hP : Pᴴ = P) (hPP : P * P = P)
    (M : Matrix (Fin d) (Fin n) 𝕜) : frobSq ((1 - P) * M) ≤ frobSq M := by
  have h1 : frobSq ((1 - P) * M + P * M) = frobSq ((1 - P) * M) + frobSq (P * M) := by
    apply frob_pyth
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ P, Matrix.sub_mul, hPP, Matrix.one_mul, sub_self, Matrix.zero_mul,
      Matrix.mul_zero]
  rw [← Matrix.add_mul, sub_add_cancel, Matrix.one_mul] at h1
  linarith [frobSq_nonneg (P * M)]

theorem frob_sub_le (X Y : Matrix (Fin d) (Fin n) 𝕜) :
    frobSq (X - Y) ≤ 2 * (frobSq X + frobSq Y) := by
  have := frobSq_pair X Y 0
  simpa using this

/-- A finite constant for the rank-`q` part. -/
noncomputable def kfin (𝕜 : Type) [RCLike 𝕜] (n l q : ℕ) : ℝ≥0∞ :=
  ∫⁻ h, ENNReal.ofReal (2 * (n + (q + frobSq (top (col h) * (lin (bot (col h))ᴴ)ᴴ))))
    ∂(gam 𝕜 (Fin (n - q) ⊕ Fin q) l)

theorem bot_meas_gram : Measurable fun M : Matrix (Fin (n - q) ⊕ Fin q) (Fin l) 𝕜 =>
    frobSq (top M * (lin (bot M)ᴴ)ᴴ) := by
  have h1 : Measurable fun M : Matrix (Fin (n - q) ⊕ Fin q) (Fin l) 𝕜 => (bot M)ᴴ := meas_star meas_bot
  exact meas_frob (meas_mul meas_top (meas_star (meas_mul (meas_inv (meas_mul (meas_star h1) h1))
    (meas_star h1))))

theorem kfin_lt (hq : q + alpha 𝕜 < l) : kfin 𝕜 n l q < ⊤ := by
  have hm := (bot_meas_gram (𝕜 := 𝕜) (n := n) (l := l) (q := q)).comp
    (col_meas (𝕜 := 𝕜) (ι := Fin (n - q) ⊕ Fin q) (p := l))
  have h0 : ∀ h : Fin l → EuclideanSpace 𝕜 (Fin (n - q) ⊕ Fin q),
      ENNReal.ofReal (2 * (n + (q + frobSq (top (col h) * (lin (bot (col h))ᴴ)ᴴ)))) =
      ENNReal.ofReal (2 * (n + q)) + ENNReal.ofReal 2 *
        ENNReal.ofReal (frobSq (top (col h) * (lin (bot (col h))ᴴ)ᴴ)) := by
    intro h
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg zero_le_two (frobSq_nonneg _))]
    congr 1; ring
  unfold kfin
  simp_rw [h0]
  rw [lintegral_add_left measurable_const, lintegral_const_mul
    (f := fun h : Fin l → EuclideanSpace 𝕜 (Fin (n - q) ⊕ Fin q) =>
      ENNReal.ofReal (frobSq (top (col h) * (lin (bot (col h))ᴴ)ᴴ))) _ hm.ennreal_ofReal]
  refine ENNReal.add_lt_top.2 ⟨by
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
  let F : (Fin l → EuclideanSpace 𝕜 (Fin (n - q))) × (Fin l → EuclideanSpace 𝕜 (Fin q)) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (frobSq (col x.1 * (lin (col x.2)ᴴ)ᴴ))
  have hb : Measurable fun x : (Fin l → EuclideanSpace 𝕜 (Fin (n - q))) ×
      (Fin l → EuclideanSpace 𝕜 (Fin q)) => (col x.2)ᴴ := meas_star (col_meas.comp measurable_snd)
  have hF : Measurable F := (meas_frob (meas_mul (col_meas.comp measurable_fst) (meas_star
    (meas_mul (meas_inv (meas_mul (meas_star hb) hb)) (meas_star hb))))).ennreal_ofReal
  have h1 : ∫⁻ h, ENNReal.ofReal (frobSq (top (col h) * (lin (bot (col h))ᴴ)ᴴ))
      ∂(gam 𝕜 (Fin (n - q) ⊕ Fin q) l) =
      ∫⁻ x, F x ∂((gam 𝕜 (Fin (n - q)) l).prod (gam 𝕜 (Fin q) l)) := gam_rows.lintegral_comp hF
  rw [h1, lintegral_prod_symm _ hF.aemeasurable]
  simp only [F]
  simp_rw [gam_mul, frobSq_conjTranspose, frob_lin]
  have hG : Measurable fun g : Fin q → EuclideanSpace 𝕜 (Fin l) => ENNReal.ofReal
      (((Fintype.card (Fin (n - q)) : ℕ) : ℝ) * finrank ℝ 𝕜 *
        RCLike.re (((col g)ᴴ * col g)⁻¹).trace) :=
    ((RCLike.measurable_re.comp (meas_trace (meas_inv (meas_mul (meas_star col_meas)
      col_meas)))).const_mul _).ennreal_ofReal
  have h2 := (gam_conj (𝕜 := 𝕜) (p := l) (m := q)).lintegral_comp hG
  simp only [col_conj] at h2
  rw [h2]
  have h3 : ∀ g : Fin q → EuclideanSpace 𝕜 (Fin l), ENNReal.ofReal
      (((Fintype.card (Fin (n - q)) : ℕ) : ℝ) * finrank ℝ 𝕜 *
        RCLike.re (((col g)ᴴ * col g)⁻¹).trace) =
      ENNReal.ofReal (((Fintype.card (Fin (n - q)) : ℕ) : ℝ) * finrank ℝ 𝕜) *
        ENNReal.ofReal (RCLike.re (((col g)ᴴ * col g)⁻¹).trace) := fun g =>
    ENNReal.ofReal_mul (by positivity)
  simp_rw [h3]
  rw [lintegral_const_mul (f := fun g : Fin q → EuclideanSpace 𝕜 (Fin l) =>
    ENNReal.ofReal (RCLike.re (((col g)ᴴ * col g)⁻¹).trace)) _ (RCLike.measurable_re.comp (meas_trace (meas_inv (meas_mul
    (meas_star col_meas) col_meas)))).ennreal_ofReal]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  refine (inv_trace_le (𝕜 := 𝕜) (ι := Fin l) (p := q) (by simp; omega) ?_).trans_lt
    ENNReal.ofReal_lt_top
  rw [Fintype.card_fin]
  unfold alpha at hq
  rcases dim_cases 𝕜 with h | h <;> rw [h] at hq ⊢ <;> omega

/-- The mean error is at most a constant times the error of any matrix `B` of rank `q`. -/
theorem rsvd_le (hq : q + alpha 𝕜 < l) (hln : l ≤ n) (hlr : l ≤ r) (A : Matrix (Fin d) (Fin n) 𝕜)
    (hA : A.rank = r) (B : Matrix (Fin d) (Fin n) 𝕜) (hB : B.rank = q) :
    rsvd l A ≤ kfin 𝕜 n l q * ENNReal.ofReal (frobSq (A - B)) := by
  obtain ⟨C, hC, hBC, -⟩ := exists_rows B hB
  obtain ⟨Φ, hΦ, hΦC, hΦf⟩ := exists_frame (p := n - q) C (by rw [hC]; simp) (by simp; omega)
  have hres := frame_res hC hΦ hΦC hΦf
  set Z := fromRows Φᴴ Cᴴ with hZ
  have hZZ : Z * Zᴴ = 1 := rows_iso hC hΦ hΦC
  have hφ : Measurable fun M : Matrix (Fin (n - q) ⊕ Fin q) (Fin l) 𝕜 =>
      ENNReal.ofReal (2 * (n + (q + frobSq (top M * (lin (bot M)ᴴ)ᴴ)))) :=
    (((bot_meas_gram.const_add _).const_add _).const_mul _).ennreal_ofReal
  rw [kfin, ← gam_int Z hZZ _ hφ, ← lintegral_mul_const
    (f := fun g : Fin l → EuclideanSpace 𝕜 (Fin n) => ENNReal.ofReal
      (2 * (n + (q + frobSq (top (Z * col g) * (lin (bot (Z * col g))ᴴ)ᴴ))))) _
    (hφ.comp (meas_mul measurable_const col_meas))]
  have hbot : ∀ᵐ g ∂(gam 𝕜 (Fin n) l), IsUnit (((Cᴴ * col g)ᴴ)ᴴ * (Cᴴ * col g)ᴴ).det := by
    refine gam_ae Cᴴ (by rw [conjTranspose_conjTranspose, hC])
      (s := fun M : Matrix (Fin q) (Fin l) 𝕜 => IsUnit ((Mᴴ)ᴴ * Mᴴ).det) ?_
    have := (gam_conj (𝕜 := 𝕜) (p := l) (m := q)).quasiMeasurePreserving.ae
      (ae_indep (𝕜 := 𝕜) (ι := Fin l) (p := q) (by simp; omega))
    simpa only [col_conj] using this
  refine lintegral_mono_ae ?_
  filter_upwards [sketch_ae hlr A hA, hbot] with g hg hW
  rw [← ENNReal.ofReal_mul (by
    have := frobSq_nonneg (top (Z * col g) * (lin (bot (Z * col g))ᴴ)ᴴ); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have t1 : top (Z * col g) = Φᴴ * col g := by ext i j; simp [top, Z, mul_apply]
  have t2 : bot (Z * col g) = Cᴴ * col g := by ext i j; simp [bot, Z, mul_apply]
  rw [t1, t2]
  set W := Cᴴ * col g with hWd
  set X₀ := (lin Wᴴ)ᴴ with hX₀
  have hWX : W * X₀ = 1 := by
    have := congrArg conjTranspose (lin_mul hW)
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  set M := 1 - col g * X₀ * Cᴴ with hM
  have hBM : B * M = 0 := by
    have h1 : Cᴴ * M = 0 := by
      rw [hM, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hWd, hWX,
        Matrix.one_mul, sub_self]
    rw [← hBC, Matrix.mul_assoc, h1, Matrix.mul_zero]
  have hP : (1 - prj (A * col g)) * (A * col g) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, prj, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ hg, Matrix.mul_one, sub_self]
  have h1 : (1 - prj (A * col g)) * A = (1 - prj (A * col g)) * ((A - B) * M) := by
    rw [Matrix.sub_mul A B M, hBM, sub_zero, hM, Matrix.mul_sub A, Matrix.mul_one, Matrix.mul_sub _ A,
      ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, ← Matrix.mul_assoc _ _ Cᴴ,
      ← Matrix.mul_assoc _ _ X₀, hP]
    simp
  have h2 : frobSq M ≤ 2 * (n + (q + frobSq (Φᴴ * col g * X₀))) := by
    refine (frob_sub_le _ _).trans ?_
    rw [frob_one, frobSq_mul_unitary _ hC]
    have h3 : col g * X₀ = C * (Cᴴ * (col g * X₀)) + Φ * (Φᴴ * (col g * X₀)) := by
      rw [← Matrix.mul_assoc C, ← Matrix.mul_assoc Φ, ← Matrix.add_mul, hres, Matrix.one_mul]
    have h4 : frobSq (col g * X₀) = q + frobSq (Φᴴ * col g * X₀) := by
      have hCΦ : Cᴴ * Φ = 0 := by
        have := congrArg conjTranspose hΦC
        simpa [conjTranspose_mul] using this
      conv_lhs => rw [h3]
      rw [frob_pyth (by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ Φ, hCΦ]; simp),
        frobSq_unitary_mul _ hC, frobSq_unitary_mul _ hΦ, ← Matrix.mul_assoc, ← hWd, hWX, frob_one,
        Matrix.mul_assoc]
    rw [h4]
  rw [h1]
  calc _ ≤ frobSq ((A - B) * M) := frob_proj_le (prj_star _) (prj_sq _) _
    _ ≤ frobSq (A - B) * frobSq M := frob_mul_le _ _
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (frobSq_nonneg _)

theorem rsvd_tail (hq : q + alpha 𝕜 < l) (hln : l ≤ n) (hlr : l ≤ r) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ A : Matrix (Fin d) (Fin n) 𝕜, A.rank = r →
      rsvd l A ≤ K * ENNReal.ofReal (tailSq q A) := by
  set K := 1 + ∑ t ∈ Finset.range (q + 1), kfin 𝕜 n l t with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun t ht => ?_⟩
    exact (kfin_lt (by have := Finset.mem_range.1 ht; omega)).ne
  have hK0 : K ≠ 0 := by rw [hK]; simp
  refine ⟨K, hKt, fun A hA => ?_⟩
  have h1 : ∀ B : {B : Matrix (Fin d) (Fin n) 𝕜 // B.rank ≤ q},
      rsvd l A / K ≤ ENNReal.ofReal (frobSq (A - B.1)) := by
    intro ⟨B, hB⟩
    refine ENNReal.div_le_of_le_mul ?_
    refine (rsvd_le (q := B.rank) (by omega) hln hlr A hA B rfl).trans ?_
    rw [mul_comm]
    refine mul_le_mul_right ?_ _
    exact (Finset.single_le_sum (f := fun t => kfin 𝕜 n l t) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega))).trans (self_le_add_left _ _)
  have : Nonempty {B : Matrix (Fin d) (Fin n) 𝕜 // B.rank ≤ q} := ⟨⟨0, by simp⟩⟩
  have hfin : rsvd l A / K ≠ ⊤ := ((h1 (Classical.arbitrary _)).trans_lt ENNReal.ofReal_lt_top).ne
  have h2 : (rsvd l A / K).toReal ≤ tailSq q A :=
    le_ciInf fun B => ENNReal.toReal_le_of_le_ofReal (frobSq_nonneg _) (h1 B)
  have h3 : rsvd l A / K ≤ ENNReal.ofReal (tailSq q A) := by
    rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal h2
  rw [mul_comm]
  exact (ENNReal.div_le_iff hK0 hKt).1 h3

theorem rsvd_pos (hlr : l < r) (A : Matrix (Fin d) (Fin n) 𝕜) (hA : A.rank = r) : 0 < rsvd l A := by
  rw [pos_iff_ne_zero, rsvd, Ne, lintegral_eq_zero_iff
    (f := fun g : Fin l → EuclideanSpace 𝕜 (Fin n) =>
      ENNReal.ofReal (frobSq ((1 - prj (A * col g)) * A))) ((rsvd_int_meas A).comp col_meas)]
  intro h
  have : ∀ᵐ _g ∂(gam 𝕜 (Fin n) l), False := by
    filter_upwards [h] with g hg
    simp only [Function.comp, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hg
    have h1 := le_antisymm hg (frobSq_nonneg _)
    have h2 : (1 - prj (A * col g)) * A = 0 := by
      have := frobSq_eq ((1 - prj (A * col g)) * A)
      rw [h1, RCLike.ofReal_zero] at this
      exact trace_conjTranspose_mul_self_eq_zero_iff.1 this.symm
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h2
    have h3 : A.rank ≤ l := by
      rw [h2, prj]
      simp only [Matrix.mul_assoc]
      refine (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ?_)
      simpa using (col g).rank_le_card_width
    omega
  exact absurd (by simpa using this) (IsProbabilityMeasure.ne_zero (gam 𝕜 (Fin n) l))

theorem tail_unitary (U : unitaryGroup (Fin d) 𝕜) (V : unitaryGroup (Fin n) 𝕜)
    (A : Matrix (Fin d) (Fin n) 𝕜) : tailSq q (U.1ᴴ * A * V.1ᴴ) = tailSq q A := by
  have key : ∀ (U : unitaryGroup (Fin d) 𝕜) (V : unitaryGroup (Fin n) 𝕜)
      (A : Matrix (Fin d) (Fin n) 𝕜), tailSq q (U.1ᴴ * A * V.1ᴴ) ≤ tailSq q A := by
    intro U V A
    have : Nonempty {B : Matrix (Fin d) (Fin n) 𝕜 // B.rank ≤ q} := ⟨⟨0, by simp⟩⟩
    refine le_ciInf fun B => ?_
    refine (ciInf_le ⟨0, by rintro _ ⟨B, rfl⟩; exact frobSq_nonneg _⟩
      ⟨U.1ᴴ * B.1 * V.1ᴴ, ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans B.2⟩).trans
      (le_of_eq ?_)
    have hU : (U.1ᴴ)ᴴ * U.1ᴴ = 1 := by
      rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.1 U.2
    have hV : V.1ᴴ * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
    change frobSq (U.1ᴴ * A * V.1ᴴ - U.1ᴴ * B.1 * V.1ᴴ) = _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, frobSq_mul_unitary _ hV, frobSq_unitary_mul _ hU]
  refine le_antisymm (key U V A) ?_
  have := key U⁻¹ V⁻¹ (U.1ᴴ * A * V.1ᴴ)
  have e : (U⁻¹).1ᴴ * (U.1ᴴ * A * V.1ᴴ) * (V⁻¹).1ᴴ = A := by
    have hU : U.1 * U.1ᴴ = 1 := mem_unitaryGroup_iff.1 U.2
    have hV : V.1ᴴ * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
    change U.1ᴴᴴ * (U.1ᴴ * A * V.1ᴴ) * V.1ᴴᴴ = A
    rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose]
    calc _ = (U.1 * U.1ᴴ) * A * (V.1ᴴ * V.1) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  rwa [e] at this

/-! ### Comparison -/

/-- Exchange of averages: a bound for the mean over `v, u` for almost every `θ` gives a bound for the
largest mean over `θ`. -/
theorem avg_sup {Θ V U : Type*} [MeasurableSpace Θ] [MeasurableSpace V] [MeasurableSpace U]
    {P : Measure Θ} {μ : Measure V} {ν : Measure U} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : Θ → V → U → ℝ≥0∞}
    (hL : Measurable fun x : (Θ × V) × U => L x.1.1 x.1.2 x.2) {c t s : ℝ≥0∞}
    (h1 : ∀ᵐ θ ∂P, c ≤ ∫⁻ v, ∫⁻ u, L θ v u ∂ν ∂μ)
    (h3 : ∀ v u, (∫⁻ θ, L θ v u ∂P) * t ≤ s) : c * t ≤ s := by
  have hL1 : Measurable fun x : Θ × V => ∫⁻ u, L x.1 x.2 u ∂ν := hL.lintegral_prod_right'
  have hL2 : ∀ v, Measurable fun x : Θ × U => L x.1 v x.2 := fun v =>
    hL.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have h2 : c ≤ ∫⁻ v, ∫⁻ u, ∫⁻ θ, L θ v u ∂P ∂ν ∂μ := by
    calc c = ∫⁻ _θ, c ∂P := by simp
      _ ≤ ∫⁻ θ, ∫⁻ v, ∫⁻ u, L θ v u ∂ν ∂μ ∂P := lintegral_mono_ae h1
      _ = ∫⁻ v, ∫⁻ θ, ∫⁻ u, L θ v u ∂ν ∂P ∂μ := lintegral_lintegral_swap hL1.aemeasurable
      _ = _ := lintegral_congr fun v => lintegral_lintegral_swap (hL2 v).aemeasurable
  have m3 : Measurable fun x : V × U => ∫⁻ θ, L θ x.1 x.2 ∂P := by
    have : Measurable fun x : (V × U) × Θ => L x.2 x.1.1 x.1.2 :=
      hL.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
    exact this.lintegral_prod_right'
  have m4 : Measurable fun v => ∫⁻ u, ∫⁻ θ, L θ v u ∂P ∂ν := m3.lintegral_prod_right'
  calc c * t ≤ (∫⁻ v, ∫⁻ u, ∫⁻ θ, L θ v u ∂P ∂ν ∂μ) * t := mul_le_mul_left h2 _
    _ = ∫⁻ v, ∫⁻ u, (∫⁻ θ, L θ v u ∂P) * t ∂ν ∂μ := by
        rw [← lintegral_mul_const _ m4]
        refine lintegral_congr fun v => ?_
        have m5 : Measurable fun u => ∫⁻ θ, L θ v u ∂P :=
          m3.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_mul_const _ m5]
    _ ≤ ∫⁻ _v, ∫⁻ _u, s ∂ν ∂μ := lintegral_mono fun v => lintegral_mono fun u => h3 v u
    _ = s := by simp

theorem low_le (U : unitaryGroup (Fin d) 𝕜) (V : unitaryGroup (Fin n) 𝕜)
    (A : Matrix (Fin d) (Fin n) 𝕜) (Ω : Matrix (Fin n) (Fin l) 𝕜) (Ψ : Matrix (Fin d) (Fin k) 𝕜) :
    lowF A (A * (V.1ᴴ * Ω)) (U.1 * Ψ) ≤ ENNReal.ofReal
      (frobSq (U.1ᴴ * A * V.1ᴴ - genNys Ω Ψ (U.1ᴴ * A * V.1ᴴ))) := by
  rw [lowF]
  split_ifs with h
  · exact zero_le
  have hM : Ψᴴ * (U.1ᴴ * A * V.1ᴴ * Ω) = (U.1 * Ψ)ᴴ * (A * (V.1ᴴ * Ω)) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h' := isUnit_iff_ne_zero.2 h
  rw [genNys, hM, pinv_eq h', gnf]
  have hU : (U.1ᴴ)ᴴ * U.1ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.1 U.2
  have hV : V.1ᴴ * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
  have e : U.1ᴴ * A * V.1ᴴ - U.1ᴴ * A * V.1ᴴ * Ω * lin ((U.1 * Ψ)ᴴ * (A * (V.1ᴴ * Ω))) *
      (Ψᴴ * (U.1ᴴ * A * V.1ᴴ)) = U.1ᴴ * (A - A * (V.1ᴴ * Ω) *
        lin ((U.1 * Ψ)ᴴ * (A * (V.1ᴴ * Ω))) * ((U.1 * Ψ)ᴴ * A)) * V.1ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    have : (U.1 * Ψ)ᴴ * A = Ψᴴ * (U.1ᴴ * A) := by rw [conjTranspose_mul, Matrix.mul_assoc]
    rw [this]; simp only [Matrix.mul_assoc]
  rw [e, frobSq_mul_unitary _ hV, frobSq_unitary_mul _ hU]

set_option maxHeartbeats 3200000 in
/-- Generalised Nyström with any full-rank embeddings is at least as bad as the average. -/
theorem worst_gn_ge {p : ℕ} (hpk : p + k = d) (hal : l + alpha 𝕜 < k) (hln : l ≤ n) (hlr : l ≤ r)
    {Θ : Type} [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜) (Ψ : Θ → Matrix (Fin d) (Fin k) 𝕜) (hΩm : Measurable Ω)
    (hΨm : Measurable Ψ) (hΩ : ∀ᵐ θ ∂P, (Ω θ).rank = l) (hΨ : ∀ᵐ θ ∂P, (Ψ θ).rank = k)
    (A : Matrix (Fin d) (Fin n) 𝕜) (hA : A.rank = r) :
    ENNReal.ofReal (((d - l : ℝ) + (kapd 𝕜 p k l).toReal) / (d - l)) *
        (rsvd l A / ENNReal.ofReal (tailSq q A)) ≤
      worst P r q fun θ => genNys (Ω θ) (Ψ θ) := by
  set c := ENNReal.ofReal (((d - l : ℝ) + (kapd 𝕜 p k l).toReal) / (d - l)) with hc
  set t := ENNReal.ofReal (tailSq q A) with ht
  set s := worst P r q fun θ => genNys (Ω θ) (Ψ θ) with hs
  let L : Θ → unitaryGroup (Fin n) 𝕜 → unitaryGroup (Fin d) 𝕜 → ℝ≥0∞ := fun θ V U =>
    lowF A (A * (V.1ᴴ * Ω θ)) (U.1 * Ψ θ)
  have hL : Measurable fun x : (Θ × unitaryGroup (Fin n) 𝕜) × unitaryGroup (Fin d) 𝕜 =>
      L x.1.1 x.1.2 x.2 := by
    have m1 : Measurable fun x : (Θ × unitaryGroup (Fin n) 𝕜) × unitaryGroup (Fin d) 𝕜 => x.1.1 :=
      measurable_fst.comp measurable_fst
    have m2 : Measurable fun x : (Θ × unitaryGroup (Fin n) 𝕜) × unitaryGroup (Fin d) 𝕜 => x.1.2 :=
      measurable_snd.comp measurable_fst
    exact lowF_meas measurable_const (meas_mul measurable_const (meas_mul (meas_star
      (meas_unitary.comp m2)) (hΩm.comp m1))) (meas_mul (meas_unitary.comp measurable_snd)
      (hΨm.comp m1))
  have h1 : ∀ᵐ θ ∂P, c * rsvd l A ≤
      ∫⁻ V, ∫⁻ U, L θ V U ∂(haarU 𝕜 (Fin d)) ∂(haarU 𝕜 (Fin n)) := by
    filter_upwards [hΩ, hΨ] with θ h1 h2
    have g1 := full_gram h1
    rw [← rsvd_haar hln A g1, ← lintegral_const_mul
      (f := fun V : unitaryGroup (Fin n) 𝕜 =>
        ENNReal.ofReal (frobSq ((1 - prj (A * (V.1ᴴ * Ω θ))) * A))) _ ((rsvd_int_meas A).comp
      (meas_mul (meas_star meas_unitary) measurable_const))]
    refine lintegral_mono_ae ?_
    filter_upwards [sketch_haar hln hlr A hA g1] with V hV
    exact gn_lower (by omega) hpk hal (full_gram h2) hV A
  have h3 : ∀ (V : unitaryGroup (Fin n) 𝕜) (U : unitaryGroup (Fin d) 𝕜),
      (∫⁻ θ, L θ V U ∂P) * t⁻¹ ≤ s := by
    intro V U
    have hr : (U.1ᴴ * A * V.1ᴴ).rank = r := by
      have hU : IsUnit (U.1ᴴ).det := by
        rw [det_conjTranspose]
        exact (IsUnit.of_mul_eq_one _ (by
          rw [← det_mul, mem_unitaryGroup_iff.1 U.2, det_one])).star
      have hV : IsUnit (V.1ᴴ).det := by
        rw [det_conjTranspose]
        exact (IsUnit.of_mul_eq_one _ (by
          rw [← det_mul, mem_unitaryGroup_iff.1 V.2, det_one])).star
      rw [rank_mul_eq_left_of_isUnit_det _ _ hV, rank_mul_eq_right_of_isUnit_det _ _ hU, hA]
    rw [← div_eq_mul_inv, hs, worst]
    refine le_trans ?_ (le_iSup₂_of_le (U.1ᴴ * A * V.1ᴴ) hr le_rfl)
    rw [tail_unitary]
    exact ENNReal.div_le_div_right (lintegral_mono fun θ => low_le U V A _ _) _
  rw [div_eq_mul_inv, ← mul_assoc]
  exact avg_sup hL h1 h3

set_option maxHeartbeats 3200000 in
/-- Part (d). There are full-rank random embeddings and an explicit method (generalised Nyström
followed by the projection onto `{X : Ψ* X = Ψ* A}`) whose worst-case error is smaller, by a fixed
factor `ρ < 1`, than that of generalised Nyström with any full-rank random embeddings. -/
theorem genNys_not_optimal (𝕜 : Type) [RCLike 𝕜] {d n k l r q : ℕ} (hq : q + alpha 𝕜 < l)
    (hl : l + alpha 𝕜 < k) (hk : k ≤ d) (hlr : l < r) (hrd : r ≤ d) (hrn : r ≤ n) :
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (P : Measure Θ) (_ : IsProbabilityMeasure P)
      (Ω : Θ → Matrix (Fin n) (Fin l) 𝕜) (Ψ : Θ → Matrix (Fin d) (Fin k) 𝕜),
      Measurable Ω ∧ Measurable Ψ ∧ (∀ θ, (Ω θ).rank = l) ∧ (∀ θ, (Ψ θ).rank = k) ∧
      Measurable (fun x : Matrix (Fin d) (Fin k) 𝕜 × Matrix (Fin d) (Fin l) 𝕜 ×
        Matrix (Fin k) (Fin n) 𝕜 => gnp x.1 x.2.1 x.2.2) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        worst P r q (fun θ A => gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A)) ≠ ⊤ ∧
        ∀ (Θ' : Type) [MeasurableSpace Θ'] (P' : Measure Θ') [IsProbabilityMeasure P']
          (Ω' : Θ' → Matrix (Fin n) (Fin l) 𝕜) (Ψ' : Θ' → Matrix (Fin d) (Fin k) 𝕜),
          Measurable Ω' → Measurable Ψ' → (∀ᵐ θ ∂P', (Ω' θ).rank = l) →
          (∀ᵐ θ ∂P', (Ψ' θ).rank = k) →
          worst P r q (fun θ A => gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A)) ≤
              ENNReal.ofReal ρ * worst P' r q (fun θ => genNys (Ω' θ) (Ψ' θ)) ∧
          worst P r q (fun θ A => gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A)) <
            worst P' r q (fun θ => genNys (Ω' θ) (Ψ' θ)) := by
  have hln : l ≤ n := by omega
  have hlk : l < k := by omega
  obtain ⟨p, hpk⟩ : ∃ p, p + k = d := ⟨d - k, by omega⟩
  obtain ⟨J, hJ⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin n) (κ := Fin l) (by simpa using hln)
  obtain ⟨I, hI⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin d) (κ := Fin k) (by simpa using hk)
  set κ := (kapd 𝕜 p k l).toReal with hκ
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  have hlk' : (l : ℝ) < k := by exact_mod_cast hlk
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have hdl : (0 : ℝ) < d - l := by linarith
  set a₂ := ((d - l : ℝ) + κ) / (d - l) with ha₂
  set a₁ := ((d - k : ℝ) + κ) / (d - l) with ha₁
  have ha₂p : 0 < a₂ := by positivity
  have ha₁p : 0 ≤ a₁ := div_nonneg (by linarith) hdl.le
  have h12 : a₁ < a₂ := div_lt_div_of_pos_right (by linarith) hdl
  let Θ := unitaryGroup (Fin n) 𝕜 × unitaryGroup (Fin d) 𝕜
  let P : Measure Θ := (haarU 𝕜 (Fin n)).prod (haarU 𝕜 (Fin d))
  let Ω : Θ → Matrix (Fin n) (Fin l) 𝕜 := fun θ => θ.1.1ᴴ * J
  let Ψ : Θ → Matrix (Fin d) (Fin k) 𝕜 := fun θ => θ.2.1 * I
  have hΩ : Measurable Ω := meas_mul (meas_star (meas_unitary.comp measurable_fst)) measurable_const
  have hΨ : Measurable Ψ := meas_mul (meas_unitary.comp measurable_snd) measurable_const
  have frk : ∀ {x y : ℕ} (M : Matrix (Fin x) (Fin y) 𝕜), Mᴴ * M = 1 → M.rank = y := by
    intro x y M hM
    refine le_antisymm (by simpa using M.rank_le_card_width) ?_
    have h := rank_mul_le_right Mᴴ M
    rw [hM, rank_one] at h; simpa using h
  have hΩr : ∀ θ, (Ω θ).rank = l := by
    intro θ; apply frk
    have : θ.1.1 * θ.1.1ᴴ = 1 := mem_unitaryGroup_iff.1 θ.1.2
    simp only [Ω]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc θ.1.1,
      this, Matrix.one_mul, hJ]
  have hΨr : ∀ θ, (Ψ θ).rank = k := by
    intro θ; apply frk
    have : θ.2.1ᴴ * θ.2.1 = 1 := mem_unitaryGroup_iff'.1 θ.2.2
    simp only [Ψ]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ θ.2.1, this, Matrix.one_mul, hI]
  -- the worst randomised-SVD ratio
  set S := ⨆ (A : Matrix (Fin d) (Fin n) 𝕜) (_ : A.rank = r),
    rsvd l A / ENNReal.ofReal (tailSq q A) with hS
  have hgJ : IsUnit (Jᴴ * J).det := by rw [hJ]; simp
  have hup : worst P r q (fun θ A => gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A)) ≤ ENNReal.ofReal a₁ * S := by
    refine iSup₂_le fun A hA => ?_
    have hm : Measurable fun θ : Θ => ENNReal.ofReal
        (frobSq (A - gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A))) :=
      (meas_frob (meas_sub measurable_const (gnp_meas hΨ (meas_mul measurable_const hΩ)
        (meas_mul (meas_star hΨ) measurable_const)))).ennreal_ofReal
    have h1 : ∫⁻ θ, ENNReal.ofReal (frobSq (A - gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A))) ∂P =
        ENNReal.ofReal a₁ * rsvd l A := by
      rw [lintegral_prod _ hm.aemeasurable, ← rsvd_haar hln A hgJ, ← lintegral_const_mul
        (f := fun V : unitaryGroup (Fin n) 𝕜 =>
          ENNReal.ofReal (frobSq ((1 - prj (A * (V.1ᴴ * J))) * A))) _
        ((rsvd_int_meas A).comp (meas_mul (meas_star meas_unitary) measurable_const))]
      refine lintegral_congr_ae ?_
      filter_upwards [sketch_haar hln hlr.le A hA hgJ] with V hV
      exact gp_upper hlk hpk hl hI hV A
    change (∫⁻ θ, ENNReal.ofReal (frobSq (A - gnp (Ψ θ) (A * Ω θ) ((Ψ θ)ᴴ * A))) ∂P) / _ ≤ _
    rw [h1, mul_div_assoc]
    have h2 : rsvd l A / ENNReal.ofReal (tailSq q A) ≤ S := by
      rw [hS]
      exact le_iSup₂_of_le (f := fun (A : Matrix (Fin d) (Fin n) 𝕜) (_ : A.rank = r) =>
        rsvd l A / ENNReal.ofReal (tailSq q A)) A hA le_rfl
    exact mul_le_mul_right h2 _
  have hlow : ∀ (Θ' : Type) [MeasurableSpace Θ'] (P' : Measure Θ') [IsProbabilityMeasure P']
      (Ω' : Θ' → Matrix (Fin n) (Fin l) 𝕜) (Ψ' : Θ' → Matrix (Fin d) (Fin k) 𝕜),
      Measurable Ω' → Measurable Ψ' → (∀ᵐ θ ∂P', (Ω' θ).rank = l) →
      (∀ᵐ θ ∂P', (Ψ' θ).rank = k) →
      ENNReal.ofReal a₂ * S ≤ worst P' r q (fun θ => genNys (Ω' θ) (Ψ' θ)) := by
    intro Θ' _ P' _ Ω' Ψ' m1 m2 h1 h2
    rw [hS, ENNReal.mul_iSup]
    refine iSup_le fun A => ?_
    rw [ENNReal.mul_iSup]
    exact iSup_le fun hA => worst_gn_ge hpk hl hln hlr.le P' Ω' Ψ' m1 m2 h1 h2 A hA
  obtain ⟨K, hK, hKA⟩ := rsvd_tail (𝕜 := 𝕜) (d := d) hq hln hlr.le
  have hSt : S ≠ ⊤ := by
    refine ne_top_of_le_ne_top hK (iSup₂_le fun A hA => ENNReal.div_le_of_le_mul (hKA A hA))
  have hS0 : S ≠ 0 := by
    -- a matrix of rank `r`
    obtain ⟨J₁, hJ₁⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin d) (κ := Fin r) (by simpa using hrd)
    obtain ⟨J₂, hJ₂⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin n) (κ := Fin r) (by simpa using hrn)
    have hA : (J₁ * J₂ᴴ).rank = r := rank_sandwich (by simp) _ _ J₁ᴴ J₂ (by
      rw [← Matrix.mul_assoc, hJ₁, Matrix.one_mul, hJ₂])
    refine (lt_of_lt_of_le ?_ (le_iSup₂_of_le (J₁ * J₂ᴴ) hA le_rfl)).ne'
    exact ENNReal.div_pos (rsvd_pos hlr _ hA).ne' ENNReal.ofReal_ne_top
  have hlt : ENNReal.ofReal a₁ * S < ENNReal.ofReal a₂ * S :=
    ENNReal.mul_lt_mul_left hS0 hSt ((ENNReal.ofReal_lt_ofReal_iff ha₂p).2 h12)
  refine ⟨Θ, inferInstance, P, inferInstance, Ω, Ψ, hΩ, hΨ, hΩr, hΨr,
    gnp_meas measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd),
    a₁ / a₂, by positivity, (div_lt_one ha₂p).2 h12,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt) hup, ?_⟩
  intro Θ' _ P' _ Ω' Ψ' m1 m2 h1 h2
  have h3 := hlow Θ' P' Ω' Ψ' m1 m2 h1 h2
  refine ⟨hup.trans ?_, (hup.trans_lt hlt).trans_le h3⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h3 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ ha₂p.ne']

end SketchReal
