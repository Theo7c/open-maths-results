import SketchReal.Schur
import SketchReal.Nuc2

/-! The cases where Conjecture 7.1(c) is true: `r = ℓ`, and `q = 0` with `2 r ≤ n`. -/

open MeasureTheory ProbabilityTheory Module WithLp Matrix
open scoped ENNReal ComplexOrder

namespace SketchReal
set_option linter.unusedSectionVars false

universe u
variable {𝕜 : Type} [RCLike 𝕜]

/-- For `r = ℓ` the claimed bound is `0`. -/
theorem true_of_eq (𝕜 : Type) [RCLike 𝕜] (n l q : ℕ) : NystromOptimalAt.{u} 𝕜 n l l q := by
  intro Θ _ P _ Ω _ _ ALG _
  simp

section
variable {n l r p k : ℕ}

/-- `C W C* + (1 - C C*)`. -/
def emb (C : Matrix (Fin n) (Fin k) 𝕜) (W : Matrix (Fin k) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 := C * W * Cᴴ + (1 - C * Cᴴ)

theorem emb_mul {C : Matrix (Fin n) (Fin k) 𝕜} (hC : Cᴴ * C = 1) (W V : Matrix (Fin k) (Fin k) 𝕜) :
    emb C W * emb C V = emb C (W * V) := by
  have h1 : (1 - C * Cᴴ) * (1 - C * Cᴴ) = 1 - C * Cᴴ := by
    have : C * Cᴴ * (C * Cᴴ) = C * Cᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, this]; simp
  have h2 : C * W * Cᴴ * (1 - C * Cᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc _ Cᴴ, ← Matrix.mul_assoc Cᴴ, hC,
      Matrix.one_mul, sub_self]
  have h3 : (1 - C * Cᴴ) * (C * V * Cᴴ) = 0 := by
    have : C * Cᴴ * (C * V * Cᴴ) = C * V * Cᴴ := by
      calc _ = C * (Cᴴ * C) * V * Cᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hC, Matrix.mul_one]
    rw [Matrix.sub_mul, this, Matrix.one_mul, sub_self]
  have h4 : C * W * Cᴴ * (C * V * Cᴴ) = C * (W * V) * Cᴴ := by
    calc _ = C * W * (Cᴴ * C) * V * Cᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hC]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  unfold emb
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4]; simp

theorem emb_star (C : Matrix (Fin n) (Fin k) 𝕜) (W : Matrix (Fin k) (Fin k) 𝕜) :
    (emb C W)ᴴ = emb C Wᴴ := by
  simp [emb, conjTranspose_mul, Matrix.mul_assoc]

theorem emb_one (C : Matrix (Fin n) (Fin k) 𝕜) : emb C (1 : Matrix (Fin k) (Fin k) 𝕜) = 1 := by
  simp [emb]

theorem emb_fix {C : Matrix (Fin n) (Fin k) 𝕜} {Ω : Matrix (Fin n) (Fin l) 𝕜} (h : Cᴴ * Ω = 0)
    (W : Matrix (Fin k) (Fin k) 𝕜) : emb C W * Ω = Ω := by
  rw [emb, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc _ Cᴴ, h, Matrix.mul_assoc C Cᴴ, h]; simp

theorem meas_emb (C : Matrix (Fin n) (Fin k) 𝕜) :
    Measurable (fun W : unitaryGroup (Fin k) 𝕜 => emb C W.1) := by
  have h1 := meas_mul (meas_mul (measurable_const (a := C)) (meas_unitary (𝕜 := 𝕜) (ι := Fin k)))
    (measurable_const (a := Cᴴ))
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact h1.eval_matrix.add measurable_const

theorem full_gram {Ω : Matrix (Fin n) (Fin l) 𝕜} (h : Ω.rank = l) : IsUnit (Ωᴴ * Ω).det := by
  rw [gram_unit_iff]
  intro v hv
  have h1 := Ω.mulVecLin.finrank_range_add_finrank_ker
  have h2 : finrank 𝕜 Ω.mulVecLin.range = l := h
  have h3 : Ω.mulVecLin.ker = ⊥ := by
    rw [← Submodule.finrank_eq_zero]; simp at h1; omega
  have h4 : v ∈ Ω.mulVecLin.ker := hv
  rw [h3] at h4
  exact h4

set_option maxHeartbeats 1600000 in
/-- Bayes bound for one embedding and one projection: averaging over the unitary matrices that fix
`Ω`, no estimator from `P Ω` has mean error below `r - ℓ`. -/
theorem stab_bound (hpl : p + l = r) (hn : 2 * r ≤ n) {Ω : Matrix (Fin n) (Fin l) 𝕜}
    (hΩ : Ω.rank = l) (J : Matrix (Fin n) (Fin r) 𝕜) (hJ : Jᴴ * J = 1)
    {C : Matrix (Fin n) (Fin k) 𝕜} (hC : Cᴴ * C = 1) (hCΩ : Cᴴ * Ω = 0)
    (hCf : ∀ {τ : Type} [Fintype τ] (M : Matrix (Fin n) τ 𝕜), Cᴴ * M = 0 →
      ∃ X : Matrix (Fin l) τ 𝕜, M = Ω * X)
    {G : Matrix (Fin n) (Fin l) 𝕜 → Matrix (Fin n) (Fin n) 𝕜} (hG : Measurable G) :
    ENNReal.ofReal p ≤ ∫⁻ W : unitaryGroup (Fin k) 𝕜, ENNReal.ofReal (nuclearNorm
      (((emb C W.1)ᴴ * J) * ((emb C W.1)ᴴ * J)ᴴ -
        G ((((emb C W.1)ᴴ * J) * ((emb C W.1)ᴴ * J)ᴴ) * Ω))) ∂(haarU 𝕜 (Fin k)) := by
  -- two frames
  obtain ⟨a, ha, haΩ⟩ := exists_compl (p := p) (Jᴴ * Ω) (by simp; omega)
  obtain ⟨F₂, hF₂, hF₂'⟩ := exists_compl (p := p)
    ((fromCols J Ω).submatrix id (finSumFinEquiv.symm : Fin (r + l) → _)) (by simp; omega)
  have hF₂J : F₂ᴴ * J = 0 := by
    ext i j
    have := congrFun (congrFun hF₂' i) (Fin.castAdd l j)
    simpa [mul_apply] using this
  have hF₂Ω : F₂ᴴ * Ω = 0 := by
    ext i j
    have := congrFun (congrFun hF₂' i) (Fin.natAdd r j)
    simpa [mul_apply] using this
  set F₁ := J * a with hF₁d
  set P := J * Jᴴ with hP
  have hPs : Pᴴ = P := by simp [hP]
  have hF₁ : F₁ᴴ * F₁ = 1 := by
    rw [hF₁d, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, ha]
  have hF₁Ω : F₁ᴴ * Ω = 0 := by rw [hF₁d, conjTranspose_mul, Matrix.mul_assoc, haΩ]
  have hPF₁ : P * F₁ = F₁ := by
    rw [hP, hF₁d, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hPF₂ : P * F₂ = 0 := by
    have : Jᴴ * F₂ = 0 := by
      have := congrArg conjTranspose hF₂J
      simpa [conjTranspose_mul] using this
    rw [hP, Matrix.mul_assoc, this, Matrix.mul_zero]
  have hF₁P : F₁ᴴ * P = F₁ᴴ := by
    have := congrArg conjTranspose hPF₁
    rwa [conjTranspose_mul, hPs] at this
  have hF₂P : F₂ᴴ * P = 0 := by
    have := congrArg conjTranspose hPF₂
    rwa [conjTranspose_mul, hPs, conjTranspose_zero] at this
  have h12 : F₁ᴴ * F₂ = 0 := by rw [← hF₁P, Matrix.mul_assoc, hPF₂, Matrix.mul_zero]
  have h21 : F₂ᴴ * F₁ = 0 := by
    have := congrArg conjTranspose h12
    simpa [conjTranspose_mul] using this
  set D := F₁ - F₂ with hD
  clear_value D F₁ P
  have hDs : Dᴴ = F₁ᴴ - F₂ᴴ := by rw [hD, conjTranspose_sub]
  have hDD : Dᴴ * D = 1 + 1 := by
    rw [hDs, hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hF₁, hF₂, h12, h21]; abel
  have hDΩ : Dᴴ * Ω = 0 := by rw [hDs, Matrix.sub_mul, hF₁Ω, hF₂Ω, sub_zero]
  have hΩD : Ωᴴ * D = 0 := by
    have := congrArg conjTranspose hDΩ
    simpa [conjTranspose_mul] using this
  have hDP : Dᴴ * P = F₁ᴴ := by rw [hDs, Matrix.sub_mul, hF₁P, hF₂P, sub_zero]
  have hPD : P * D = F₁ := by rw [hD, Matrix.mul_sub, hPF₁, hPF₂, sub_zero]
  have hF₁D : F₁ᴴ * D = 1 := by rw [hD, Matrix.mul_sub, hF₁, h12, sub_zero]
  -- `D` lies in the range of `C`
  have hCD : C * (Cᴴ * D) = D := by
    obtain ⟨X, hX⟩ := hCf (D - C * (Cᴴ * D)) (by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hC, Matrix.one_mul, sub_self])
    have h1 : Ωᴴ * (D - C * (Cᴴ * D)) = 0 := by
      have : Ωᴴ * C = 0 := by
        have := congrArg conjTranspose hCΩ
        simpa [conjTranspose_mul] using this
      rw [Matrix.mul_sub, hΩD, ← Matrix.mul_assoc, this, Matrix.zero_mul, sub_zero]
    have h2 : X = 0 := by
      rw [hX, ← Matrix.mul_assoc] at h1
      have := congrArg ((Ωᴴ * Ω)⁻¹ * ·) h1
      simpa [← Matrix.mul_assoc, nonsing_inv_mul _ (full_gram hΩ)] using this
    rw [h2, Matrix.mul_zero, sub_eq_zero] at hX
    exact hX.symm
  -- the swap, as a unitary matrix of size `k`
  set d := Cᴴ * D with hd
  clear_value d
  have hdd : dᴴ * d = 1 + 1 := by
    have h1 : (C * d)ᴴ * (C * d) = dᴴ * d := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul]
    rw [← h1, hCD, hDD]
  have hsq : (1 - d * dᴴ) * (1 - d * dᴴ) = 1 := by
    have : d * dᴴ * (d * dᴴ) = d * dᴴ + d * dᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc dᴴ, hdd, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_add]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, this]; simp
  let s : unitaryGroup (Fin k) 𝕜 := ⟨1 - d * dᴴ, by
    have h1 : (1 - d * dᴴ)ᴴ = 1 - d * dᴴ := by
      rw [conjTranspose_sub, conjTranspose_mul d dᴴ, conjTranspose_conjTranspose,
        conjTranspose_one]
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, h1, hsq]⟩
  have hs : emb C s.1 = 1 - D * Dᴴ := by
    change C * (1 - d * dᴴ) * Cᴴ + (1 - C * Cᴴ) = _
    have : C * (d * dᴴ) * Cᴴ = D * Dᴴ := by
      have h1 : C * (d * dᴴ) * Cᴴ = (C * d) * (C * d)ᴴ := by
        rw [conjTranspose_mul C d, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [h1, hCD]
    rw [Matrix.mul_sub, Matrix.sub_mul, this, Matrix.mul_one]; abel
  have hsP : (1 - D * Dᴴ) * P * (1 - D * Dᴴ) = P - F₁ * F₁ᴴ + F₂ * F₂ᴴ := by
    have e1 : (1 - D * Dᴴ) * P = P - D * F₁ᴴ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hDP]
    rw [e1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one,
      ← Matrix.mul_assoc P, hPD, Matrix.mul_assoc D F₁ᴴ, ← Matrix.mul_assoc F₁ᴴ, hF₁D,
      Matrix.one_mul, hDs, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hsY : (1 - D * Dᴴ) * (P * Ω) = P * Ω := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc D Dᴴ, ← Matrix.mul_assoc Dᴴ P, hDP, hF₁Ω]
    simp
  -- the integrand
  let f : Matrix (Fin n) (Fin n) 𝕜 → ℝ := fun M =>
    nuclearNorm ((M * J) * (M * J)ᴴ - G (((M * J) * (M * J)ᴴ) * Ω))
  have hf : Measurable f := by
    have h1 : Measurable fun M : Matrix (Fin n) (Fin n) 𝕜 => M * J :=
      meas_mul measurable_id measurable_const
    have h2 := meas_mul h1 (meas_star h1)
    exact meas_nuc (meas_sub h2 (hG.comp (meas_mul h2 measurable_const)))
  have hfe : Measurable fun W : unitaryGroup (Fin k) 𝕜 => ENNReal.ofReal (f (emb C W.1)ᴴ) :=
    (hf.comp (meas_star (meas_emb C))).ennreal_ofReal
  change _ ≤ ∫⁻ W : unitaryGroup (Fin k) 𝕜, ENNReal.ofReal (f (emb C W.1)ᴴ) ∂(haarU 𝕜 (Fin k))
  have hpt : ∀ W : unitaryGroup (Fin k) 𝕜,
      ENNReal.ofReal (2 * p) ≤ ENNReal.ofReal (f (emb C W.1)ᴴ) +
        ENNReal.ofReal (f (emb C (s * W).1)ᴴ) := by
    intro W
    set L := emb C W.1 with hL
    have hLL : L * Lᴴ = 1 := by
      rw [hL, emb_star, emb_mul hC, ← emb_one C]
      congr 1; exact mem_unitaryGroup_iff.1 W.2
    have hLΩ : L * Ω = Ω := emb_fix hCΩ _
    have e0 : emb C (s * W).1 = (1 - D * Dᴴ) * L := by
      rw [← hs, hL, emb_mul hC]; rfl
    have hss : (1 - D * Dᴴ)ᴴ = 1 - D * Dᴴ := by simp
    have e1 : (Lᴴ * J) * (Lᴴ * J)ᴴ = Lᴴ * P * L := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hP]; simp only [Matrix.mul_assoc]
    have e2 : ((emb C (s * W).1)ᴴ * J) * ((emb C (s * W).1)ᴴ * J)ᴴ =
        Lᴴ * (P - F₁ * F₁ᴴ + F₂ * F₂ᴴ) * L := by
      rw [e0, ← hsP, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_conjTranspose, hss, hP]
      simp only [Matrix.mul_assoc]
    have e3 : Lᴴ * (P - F₁ * F₁ᴴ + F₂ * F₂ᴴ) * L * Ω = Lᴴ * P * L * Ω := by
      rw [← hsP, Matrix.mul_assoc _ L, Matrix.mul_assoc _ L, hLΩ, Matrix.mul_assoc,
        Matrix.mul_assoc _ _ Ω, Matrix.mul_assoc _ _ Ω]
      have : (1 - D * Dᴴ) * Ω = Ω := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hDΩ, Matrix.mul_zero, sub_zero]
      rw [this, Matrix.mul_assoc (1 - D * Dᴴ), hsY]
    rw [← ENNReal.ofReal_add (nuc_nonneg _) (nuc_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ ≤ nuclearNorm _ + nuclearNorm _
    rw [e1, e2, e3]
    refine le_trans ?_ (nuc_sub_le _ _)
    have e4 : Lᴴ * P * L - G (Lᴴ * P * L * Ω) -
        (Lᴴ * (P - F₁ * F₁ᴴ + F₂ * F₂ᴴ) * L - G (Lᴴ * P * L * Ω)) =
        (Lᴴ * F₁) * (Lᴴ * F₁)ᴴ - (Lᴴ * F₂) * (Lᴴ * F₂)ᴴ := by
      rw [sub_sub_sub_cancel_right, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have : P - (P - F₁ * F₁ᴴ + F₂ * F₂ᴴ) = F₁ * F₁ᴴ - F₂ * F₂ᴴ := by abel
      rw [this, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have e5 : ∀ A B : Matrix (Fin n) (Fin p) 𝕜, (Lᴴ * A)ᴴ * (Lᴴ * B) = Aᴴ * B := by
      intro A B
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc L,
        hLL, Matrix.one_mul]
    rw [e4]
    exact nuc_two_proj _ _ (by rw [e5, hF₁]) (by rw [e5, hF₂]) (by rw [e5, h12])
  have h1 := lintegral_mono (μ := haarU 𝕜 (Fin k)) hpt
  rw [lintegral_add_left hfe, lintegral_mul_left_eq_self
    (fun W : unitaryGroup (Fin k) 𝕜 => ENNReal.ofReal (f (emb C W.1)ᴴ)) s] at h1
  rw [lintegral_const, measure_univ, mul_one, ← two_mul, ENNReal.ofReal_mul zero_le_two] at h1
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  rw [h2] at h1
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h1
end

theorem zero_of_rank {a b : ℕ} {M : Matrix (Fin a) (Fin b) 𝕜} (h : M.rank = 0) : M = 0 := by
  have h1 : M.mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h)
  ext i j
  have := congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
  simpa using this

theorem pair_meas {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {g : X → Y → ℝ≥0∞} (hg : Measurable fun x : X × Y => g x.1 x.2) {a : Z → X} {b : Z → Y}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun z => g (a z) (b z) :=
  hg.comp (ha.prodMk hb)

theorem tail_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝕜) : tailNuc 0 H = nuclearNorm H := by
  have h : ∀ B : {B : Matrix (Fin n) (Fin n) 𝕜 // B.rank ≤ 0}, nuclearNorm (H - B.1) = nuclearNorm H := by
    intro B
    have : B.1 = 0 := zero_of_rank (Nat.le_zero.1 B.2)
    rw [this, sub_zero]
  have : Nonempty {B : Matrix (Fin n) (Fin n) 𝕜 // B.rank ≤ 0} := ⟨⟨0, by simp⟩⟩
  unfold tailNuc
  simp_rw [h]
  exact ciInf_const

set_option maxHeartbeats 1600000 in
/-- For `q = 0` and `2 r ≤ n` the conjectured bound holds. -/
theorem true_of_zero (𝕜 : Type) [RCLike 𝕜] {n l r : ℕ} (hl : 0 < l) (hlr : l ≤ r) (hn : 2 * r ≤ n) :
    NystromOptimalAt.{u} 𝕜 n l r 0 := by
  intro Θ _ μ _ Ω hΩ hrk ALG hA
  obtain ⟨p, hp⟩ : ∃ p, p + l = r := ⟨r - l, by omega⟩
  have hr : 0 < r := by omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨J, hJ⟩ := exists_iso (𝕜 := 𝕜) (ι := Fin n) (κ := Fin r) (by simp; omega)
  set s := ⨆ (H : Matrix (Fin n) (Fin n) 𝕜) (_ : H.PosSemidef) (_ : H.rank = r),
      (∫⁻ θ, ENNReal.ofReal (nuclearNorm (H - ALG (Ω θ) (H * Ω θ))) ∂μ) /
        ENNReal.ofReal (tailNuc 0 H) with hs
  let X : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := fun M => (M * J) * (M * J)ᴴ
  have hXm : Measurable X := by
    have h1 : Measurable fun M : Matrix (Fin n) (Fin n) 𝕜 => M * J :=
      meas_mul measurable_id measurable_const
    exact meas_mul h1 (meas_star h1)
  let g : Matrix (Fin n) (Fin n) 𝕜 → Θ → ℝ≥0∞ := fun M θ =>
    ENNReal.ofReal (nuclearNorm (X M - ALG (Ω θ) (X M * Ω θ)))
  have hg : Measurable fun x : Matrix (Fin n) (Fin n) 𝕜 × Θ => g x.1 x.2 := by
    have h1 : Measurable fun x : Matrix (Fin n) (Fin n) 𝕜 × Θ => X x.1 := hXm.comp measurable_fst
    have h2 : Measurable fun x : Matrix (Fin n) (Fin n) 𝕜 × Θ => Ω x.2 := hΩ.comp measurable_snd
    exact (meas_nuc (meas_sub h1 (hA.comp (h2.prodMk (meas_mul h1 h2))))).ennreal_ofReal
  -- every unitary image of the projection is admissible
  have h1 : ∀ U : unitaryGroup (Fin n) 𝕜, ∫⁻ θ, g U.1 θ ∂μ ≤ s * ENNReal.ofReal r := by
    intro U
    have hU : U.1ᴴ * U.1 = 1 := mem_unitaryGroup_iff'.1 U.2
    have hUJ : (U.1 * J)ᴴ * (U.1 * J) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.1, hU, Matrix.one_mul, hJ]
    have hpsd : (X U.1).PosSemidef := posSemidef_self_mul_conjTranspose _
    have hrank : (X U.1).rank = r := by
      refine rank_sandwich (by simp) _ _ (U.1 * J)ᴴ (U.1 * J) ?_
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hUJ, Matrix.mul_one, hUJ]
    have htr : RCLike.re (X U.1).trace = r := by
      simp only [X]; rw [trace_mul_comm, hUJ]; simp
    have htail : tailNuc 0 (X U.1) = r := by
      rw [tail_zero]
      refine le_antisymm ((nuc_psd_le hpsd).trans_eq htr) ?_
      have := compress_le (X U.1) 1 (by simp) (by simp)
      rwa [Matrix.one_mul, htr] at this
    have h2 : (∫⁻ θ, g U.1 θ ∂μ) / ENNReal.ofReal r ≤ s := by
      rw [hs]
      refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (X U.1) hpsd (le_iSup_of_le hrank le_rfl))
      rw [htail]
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hr').ne' ENNReal.ofReal_ne_top).1 h2
  -- averaging
  have h2 : ∀ᵐ θ ∂μ, ENNReal.ofReal p ≤ ∫⁻ U, g U.1 θ ∂(haarU 𝕜 (Fin n)) := by
    filter_upwards [hrk] with θ hθ
    obtain ⟨C, hC, hCΩ, hCf⟩ := exists_frame (p := n - l) (Ω θ) (full_gram hθ) (by simp; omega)
    have hgθ : Measurable fun M : Matrix (Fin n) (Fin n) 𝕜 => g M θ :=
      pair_meas (g := g) hg measurable_id measurable_const
    have hGm : Measurable (ALG (Ω θ)) := hA.comp (measurable_const.prodMk measurable_id)
    have hE : ∀ W : unitaryGroup (Fin (n - l)) 𝕜, (emb C W.1)ᴴ * emb C W.1 = 1 := by
      intro W
      rw [emb_star, emb_mul hC, ← emb_one C]
      congr 1; exact mem_unitaryGroup_iff'.1 W.2
    have h3 : ∀ W : unitaryGroup (Fin (n - l)) 𝕜,
        ∫⁻ U : unitaryGroup (Fin n) 𝕜, g ((emb C W.1)ᴴ * U.1) θ ∂(haarU 𝕜 (Fin n)) =
          ∫⁻ U, g U.1 θ ∂(haarU 𝕜 (Fin n)) := by
      intro W
      let V : unitaryGroup (Fin n) 𝕜 := ⟨(emb C W.1)ᴴ, by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose, hE]⟩
      exact lintegral_mul_left_eq_self (fun U : unitaryGroup (Fin n) 𝕜 => g U.1 θ) V
    have hjoint : Measurable fun x : unitaryGroup (Fin (n - l)) 𝕜 × unitaryGroup (Fin n) 𝕜 =>
        g ((emb C x.1.1)ᴴ * x.2.1) θ :=
      pair_meas (g := g) hg (meas_mul (meas_star ((meas_emb C).comp measurable_fst))
        (meas_unitary.comp measurable_snd)) measurable_const
    calc ENNReal.ofReal p = ∫⁻ _U : unitaryGroup (Fin n) 𝕜, ENNReal.ofReal p ∂(haarU 𝕜 (Fin n)) := by
          simp
      _ ≤ ∫⁻ U : unitaryGroup (Fin n) 𝕜, ∫⁻ W : unitaryGroup (Fin (n - l)) 𝕜,
            g ((emb C W.1)ᴴ * U.1) θ ∂(haarU 𝕜 (Fin (n - l))) ∂(haarU 𝕜 (Fin n)) := by
          refine lintegral_mono fun U => ?_
          have hU : U.1ᴴ * U.1 = 1 := mem_unitaryGroup_iff'.1 U.2
          have := stab_bound hp hn hθ (U.1 * J) (by
            rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.1, hU,
              Matrix.one_mul, hJ]) hC hCΩ hCf hGm
          simpa only [g, X, Matrix.mul_assoc] using this
      _ = ∫⁻ W : unitaryGroup (Fin (n - l)) 𝕜, ∫⁻ U : unitaryGroup (Fin n) 𝕜,
            g ((emb C W.1)ᴴ * U.1) θ ∂(haarU 𝕜 (Fin n)) ∂(haarU 𝕜 (Fin (n - l))) :=
          (lintegral_lintegral_swap hjoint.aemeasurable).symm
      _ = _ := by simp_rw [h3]; simp
  have hgU : Measurable fun x : Θ × unitaryGroup (Fin n) 𝕜 => g x.2.1 x.1 :=
    pair_meas (g := g) hg (meas_unitary.comp measurable_snd) measurable_fst
  have h3 : ENNReal.ofReal p ≤ s * ENNReal.ofReal r := by
    calc ENNReal.ofReal p = ∫⁻ _θ, ENNReal.ofReal p ∂μ := by simp
      _ ≤ ∫⁻ θ, ∫⁻ U, g U.1 θ ∂(haarU 𝕜 (Fin n)) ∂μ := lintegral_mono_ae h2
      _ = ∫⁻ U : unitaryGroup (Fin n) 𝕜, ∫⁻ θ, g U.1 θ ∂μ ∂(haarU 𝕜 (Fin n)) :=
          lintegral_lintegral_swap hgU.aemeasurable
      _ ≤ ∫⁻ _U : unitaryGroup (Fin n) 𝕜, s * ENNReal.ofReal r ∂(haarU 𝕜 (Fin n)) :=
          lintegral_mono fun U => h1 U
      _ = _ := by simp
  have h4 : ENNReal.ofReal (((r - l : ℝ) / (r - (0 : ℕ))) * (1 + (0 : ℕ) / (l - (0 : ℕ) - alpha 𝕜))) =
      ENNReal.ofReal p / ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_div_of_pos hr']
    congr 1
    rw [← hp]; push_cast; simp
  rw [h4]
  exact ENNReal.div_le_of_le_mul h3

end SketchReal
