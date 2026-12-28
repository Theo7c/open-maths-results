import LPMEAN.Alt

/-! The weighted geometric mean, and existence and uniqueness of the Lim-Palfia mean. -/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LPMEAN
variable {m n : ℕ} {A B X Y Z : Mat m} {s : ℝ}

lemma geo_def (hX : X.PosDef) : geo s X B = sand X (sand X⁻¹ B ^ s) := by
  rw [sand, sand, inv_half hX]; rfl

lemma pd_geo (hX : X.PosDef) (hB : B.PosDef) : (geo s X B).PosDef := by
  rw [geo_def hX]; exact pd_sand hX (pd_rpow (pd_sand hX.inv hB) s)

lemma geo_conj {G : Mat m} (hG : IsUnit G) (hX : X.PosDef) (hB : B.PosDef) :
    geo s (G * X * Gᴴ) (G * B * Gᴴ) = G * geo s X B * Gᴴ := by
  have hR := (pd_rpow hX (1 / 2)).isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det G).1 hG
  have e0 : X = X ^ (1 / 2 : ℝ) * (X ^ (1 / 2 : ℝ))ᴴ := by rw [herm_rpow hX, mul_rpow_half hX]
  have e : G * X * Gᴴ = (G * X ^ (1 / 2 : ℝ)) * (G * X ^ (1 / 2 : ℝ))ᴴ := by
    nth_rw 1 [e0]; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hi : Gᴴ * (G⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.nonsing_inv_mul _ hd, conjTranspose_one]
  rw [e, geo_eq (hG.mul hR) (pd_conj hB hG)]
  nth_rw 5 [e0]
  rw [geo_eq hR hB]
  have : (G * X ^ (1 / 2 : ℝ))⁻¹ * (G * B * Gᴴ) * ((G * X ^ (1 / 2 : ℝ))⁻¹)ᴴ
      = (X ^ (1 / 2 : ℝ))⁻¹ * B * ((X ^ (1 / 2 : ℝ))⁻¹)ᴴ := by
    rw [Matrix.mul_inv_rev, conjTranspose_mul]
    calc _ = (X ^ (1 / 2 : ℝ))⁻¹ * (G⁻¹ * G) * B * (Gᴴ * (G⁻¹)ᴴ) * ((X ^ (1 / 2 : ℝ))⁻¹)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hd, hi]; simp
  rw [this, conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma geo_sand (hA : A.PosDef) (hX : X.PosDef) (hB : B.PosDef) :
    geo s (sand A X) (sand A B) = sand A (geo s X B) := by
  rw [sand_eq hA, sand_eq hA, sand_eq hA, geo_conj (pd_rpow hA _).isUnit hX hB]

lemma geo_one (B : Mat m) : geo s 1 B = B ^ s := by simp [geo]

lemma geo_self (hX : X.PosDef) : geo s X X = X := by
  have := geo_sand (s := s) hX (X := 1) (B := 1) Matrix.PosDef.one Matrix.PosDef.one
  rwa [sand_one hX, geo_one, one_rpow', sand_one hX] at this

/-- The formula seen from the second argument. -/
lemma geo_alt (hX : X.PosDef) (hB : B.PosDef) :
    geo s X B = sand B (sand B⁻¹ X ^ (1 - s)) := by
  have hK := pd_sand hB.inv hX
  have key : geo s (sand B⁻¹ X) 1 = sand B⁻¹ X ^ (1 - s) := by
    rw [geo_def hK, sand_one hK.inv, inv_rpow' hK, sand_rpow_self hK]; congr 1
  have := geo_sand (s := s) hB hK Matrix.PosDef.one
  rwa [sand_sand_inv hB, sand_one hB, key] at this

lemma geo_mono (hX : X.PosDef) (hB : B.PosDef) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hXY : X ≤ Y)
    (hBA : B ≤ A) : geo s X B ≤ geo s Y A := by
  have hY := pd_of_le hX hXY
  calc geo s X B ≤ geo s Y B := by
        rw [geo_alt hX hB, geo_alt hY hB]
        exact sand_mono hB (rpow_le (by linarith) (by linarith) (sand_mono hB.inv hXY))
    _ ≤ geo s Y A := by
        rw [geo_def hY, geo_def hY]
        exact sand_mono hY (rpow_le h0 h1 (sand_mono hY.inv hBA))

lemma geo_smul_left (hX : X.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    geo s (c • X) B = c ^ (1 - s) • geo s X B := by
  rw [geo_alt (pd_smul hX hc) hB, geo_alt hX hB, sand_smul, smul_rpow (pd_sand hB.inv hX) hc,
    sand_smul]

lemma geo_smul_right (hX : X.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    geo s X (c • B) = c ^ s • geo s X B := by
  rw [geo_def hX, geo_def hX, sand_smul, smul_rpow (pd_sand hX.inv hB) hc, sand_smul]

lemma geo_smul (hX : X.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    geo s (c • X) (c • B) = c • geo s X B := by
  rw [geo_smul_left hX (pd_smul hB hc) hc, geo_smul_right hX hB hc, smul_smul,
    ← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]

/-- The right side of the mean equation. -/
noncomputable def Fm (s : ℝ) (w : Fin n → ℝ) (B : Fin n → Mat m) (X : Mat m) : Mat m :=
  ∑ j, w j • geo s X (B j)

variable {w : Fin n → ℝ} {C D : Fin n → Mat m}

lemma sum_mono (hw : ∀ j, 0 < w j) (h : ∀ j, C j ≤ D j) : ∑ j, w j • C j ≤ ∑ j, w j • D j :=
  Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_left (h j) (hw j).le

lemma Fm_mono (hw : ∀ j, 0 < w j) (hC : ∀ j, (C j).PosDef) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hX : X.PosDef) (hXY : X ≤ Y) (hCD : ∀ j, C j ≤ D j) : Fm s w C X ≤ Fm s w D Y :=
  sum_mono hw fun j => geo_mono hX (hC j) h0 h1 hXY (hCD j)

lemma sand_sum (a : Mat m) : sand a (∑ j, w j • C j) = ∑ j, w j • sand a (C j) := by
  simp [sand, Finset.mul_sum, Finset.sum_mul]

lemma Fm_sand (hA : A.PosDef) (hX : X.PosDef) (hC : ∀ j, (C j).PosDef) :
    Fm s w (fun j => sand A (C j)) (sand A X) = sand A (Fm s w C X) := by
  rw [Fm, Fm, sand_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [geo_sand hA hX (hC j)]

lemma Fm_norm (hX : X.PosDef) : Fm s w C X = sand X (∑ j, w j • sand X⁻¹ (C j) ^ s) := by
  rw [Fm, sand_sum]; exact Finset.sum_congr rfl fun j _ => by rw [geo_def hX]

lemma nonempty_of_sum (h : ∑ j, w j = 1) : (Finset.univ : Finset (Fin n)).Nonempty := by
  by_contra h'; rw [Finset.not_nonempty_iff_eq_empty] at h'; simp [h'] at h

lemma pd_sum (hw : ∀ j, 0 < w j) (h1 : ∑ j, w j = 1) (hC : ∀ j, (C j).PosDef) :
    (∑ j, w j • C j).PosDef :=
  Matrix.posDef_sum (nonempty_of_sum h1) fun j _ => pd_smul (hC j) (hw j)

lemma pd_Fm (hw : ∀ j, 0 < w j) (h1 : ∑ j, w j = 1) (hC : ∀ j, (C j).PosDef) (hX : X.PosDef) :
    (Fm s w C X).PosDef := pd_sum hw h1 fun j => pd_geo hX (hC j)

lemma mean_norm (h : IsMean s w C X) : ∑ j, w j • sand X⁻¹ (C j) ^ s = 1 := by
  have e : X = Fm s w C X := h.2
  rw [Fm_norm h.1] at e
  have := congrArg (sand X⁻¹) e
  rw [sand_inv_sand h.1] at this
  rw [← this]; nth_rw 2 [← sand_one h.1]; rw [sand_inv_sand h.1]

lemma le_norm (h : A.PosDef) : ∃ α : ℝ, 0 < α ∧ A ≤ α • (1 : Mat m) := by
  refine ⟨‖A‖ + 1, by positivity, ?_⟩
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self A h.isHermitian.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at h1
  exact h1.trans (smul_le_smul_of_nonneg_right (by linarith) zero_le_one)

lemma smul_one_inv {c : ℝ} (hc : 0 < c) : (c • (1 : Mat m))⁻¹ = c⁻¹ • 1 := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul, Matrix.mul_one]

lemma ge_norm (h : A.PosDef) : ∃ α : ℝ, 0 < α ∧ α⁻¹ • (1 : Mat m) ≤ A := by
  obtain ⟨α, h0, h1⟩ := le_norm h.inv
  refine ⟨α, h0, ?_⟩
  have := inv_anti h.inv h1
  rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 h.isUnit)] at this
  rwa [smul_one_inv h0] at this

/-- Comparison: a subsolution lies below every supersolution. -/
theorem cmp (hw : ∀ j, 0 < w j) (hC : ∀ j, (C j).PosDef) (h0 : 0 < s) (h1 : s ≤ 1)
    (hX : X.PosDef) (hZ : Z.PosDef) (hsub : X ≤ Fm s w C X) (hsup : Fm s w C Z ≤ Z) : X ≤ Z := by
  let S : Set ℝ := Set.Icc 0 1 ∩ {c | c • X ≤ Z}
  have hcl : IsClosed {c : ℝ | c • X ≤ Z} := isClosed_le (by fun_prop) continuous_const
  have hS : IsCompact S := isCompact_Icc.inter_right hcl
  obtain ⟨α, hα, hXα⟩ := le_norm hX
  obtain ⟨β, hβ, hZβ⟩ := ge_norm hZ
  let d := min 1 (β⁻¹ * α⁻¹)
  have hd : 0 < d := by positivity
  have hdS : d ∈ S := by
    refine ⟨⟨hd.le, min_le_left _ _⟩, ?_⟩
    calc d • X ≤ d • (α • (1 : Mat m)) := smul_le_smul_of_nonneg_left hXα hd.le
      _ = (d * α) • 1 := smul_smul _ _ _
      _ ≤ β⁻¹ • 1 := by
        refine smul_le_smul_of_nonneg_right ?_ zero_le_one
        calc d * α ≤ β⁻¹ * α⁻¹ * α := mul_le_mul_of_nonneg_right (min_le_right _ _) hα.le
          _ = β⁻¹ := by field_simp
      _ ≤ Z := hZβ
  obtain ⟨c, hcS, hmax⟩ := hS.exists_isGreatest ⟨d, hdS⟩
  have hc : 0 < c := hd.trans_le (hmax hdS)
  have hnext : c ^ (1 - s) • X ≤ Z := by
    calc c ^ (1 - s) • X ≤ c ^ (1 - s) • Fm s w C X :=
          smul_le_smul_of_nonneg_left hsub (Real.rpow_pos_of_pos hc _).le
      _ = Fm s w C (c • X) := by
          rw [Fm, Fm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [geo_smul_left hX (hC j) hc, smul_comm]
      _ ≤ Fm s w C Z := Fm_mono hw hC h0.le h1 (pd_smul hX hc) hcS.2 fun j => le_rfl
      _ ≤ Z := hsup
  have hle : c ^ (1 - s) ≤ c := hmax
    ⟨⟨(Real.rpow_pos_of_pos hc _).le, Real.rpow_le_one hc.le hcS.1.2 (by linarith)⟩, hnext⟩
  have hc1 : c = 1 := by
    refine le_antisymm hcS.1.2 (le_of_not_gt fun hlt => ?_)
    have := Real.rpow_lt_rpow_of_exponent_gt hc hlt (show 1 - s < 1 by linarith)
    rw [Real.rpow_one] at this
    linarith
  simpa [hc1] using hcS.2

theorem mean_unique (hw : ∀ j, 0 < w j) (hC : ∀ j, (C j).PosDef) (h0 : 0 < s) (h1 : s ≤ 1)
    (hX : IsMean s w C X) (hY : IsMean s w C Y) : X = Y := by
  have eX : X = Fm s w C X := hX.2
  have eY : Y = Fm s w C Y := hY.2
  exact le_antisymm (cmp hw hC h0 h1 hX.1 hY.1 eX.le eY.ge) (cmp hw hC h0 h1 hY.1 hX.1 eY.le eX.ge)

lemma geo_cont (hB : B.PosDef) : ContinuousOn (fun X => geo s X B) {X : Mat m | X.PosDef} := by
  have h1 : ContinuousOn (fun X : Mat m => sand B (sand B⁻¹ X ^ (1 - s))) {X | X.PosDef} := by
    have h2 : ContinuousOn (fun X : Mat m => sand B⁻¹ X ^ (1 - s)) {X | X.PosDef} := by
      refine (CFC.continuousOn_rpow (A := Mat m) (1 - s)).comp (f := fun X => sand B⁻¹ X) ?_ ?_
      · unfold sand; fun_prop
      · intro X hX; exact sp (pd_sand hB.inv hX)
    unfold sand at h2 ⊢; fun_prop
  exact h1.congr fun X hX => geo_alt hX hB

theorem mean_exists (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) (hC : ∀ j, (C j).PosDef)
    (h0 : 0 < s) (h1 : s ≤ 1) : ∃ X, IsMean s w C X := by
  choose α hα hCα using fun j => le_norm (hC j)
  choose β hβ hCβ using fun j => ge_norm (hC j)
  have hne := nonempty_of_sum hw1
  let a := ∑ j, α j
  let b := (∑ j, β j)⁻¹
  have ha : 0 < a := Finset.sum_pos (fun j _ => hα j) hne
  have hb' : 0 < ∑ j, β j := Finset.sum_pos (fun j _ => hβ j) hne
  have hb : 0 < b := inv_pos.2 hb'
  have hCa : ∀ j, C j ≤ a • (1 : Mat m) := fun j => (hCα j).trans
    (smul_le_smul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => (hα i).le) (Finset.mem_univ j)) zero_le_one)
  have hCb : ∀ j, b • (1 : Mat m) ≤ C j := fun j => le_trans
    (smul_le_smul_of_nonneg_right (inv_anti₀ (hβ j)
      (Finset.single_le_sum (fun i _ => (hβ i).le) (Finset.mem_univ j))) zero_le_one) (hCβ j)
  have pa : (a • (1 : Mat m)).PosDef := pd_smul Matrix.PosDef.one ha
  have pb : (b • (1 : Mat m)).PosDef := pd_smul Matrix.PosDef.one hb
  have hconst : ∀ Z : Mat m, Z.PosDef → ∑ j, w j • geo s Z Z = Z := fun Z hZ => by
    rw [geo_self hZ, ← Finset.sum_smul, hw1, one_smul]
  have hFa : Fm s w C (a • 1) ≤ a • 1 := by
    refine le_of_le_of_eq ?_ (hconst _ pa)
    exact sum_mono hw fun j => geo_mono pa (hC j) h0.le h1 le_rfl (hCa j)
  have hFb : ∀ X, b • 1 ≤ X → b • 1 ≤ Fm s w C X := fun X hX => by
    refine le_of_eq_of_le (hconst _ pb).symm ?_
    exact sum_mono hw fun j => geo_mono pb pb h0.le h1 hX (hCb j)
  let I : Set (Mat m) := Set.Icc (b • 1) (a • 1)
  have hIpd : I ⊆ {X | X.PosDef} := fun X hX => pd_of_le pb hX.1
  have hIcl : IsClosed I := isClosed_Icc
  have : ProperSpace (Mat m) := FiniteDimensional.proper ℂ _
  have hI : IsCompact I := Metric.isCompact_of_isClosed_isBounded hIcl
    (CStarAlgebra.isBounded_of_bddAbove_of_bddBelow bddAbove_Icc bddBelow_Icc)
  have hF : ContinuousOn (fun X => X - Fm s w C X) I := by
    refine continuousOn_id.sub ?_
    unfold Fm
    exact continuousOn_finsetSum _ fun j _ => ((geo_cont (hC j)).mono hIpd).const_smul (w j)
  have hK : IsCompact (I ∩ (fun X => X - Fm s w C X) ⁻¹' Set.Ici 0) :=
    hI.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hIcl isClosed_Ici)
      Set.inter_subset_left
  have hba : b • (1 : Mat m) ≤ a • 1 := (hCb hne.choose).trans (hCa _)
  obtain ⟨X, hX, hmin⟩ := hK.exists_isMinOn (f := fun X : Mat m => X.trace.re)
    ⟨a • 1, ⟨hba, le_rfl⟩, sub_nonneg.2 hFa⟩ (by
      apply Continuous.continuousOn
      exact Complex.continuous_re.comp (continuous_id.matrix_trace))
  have hXF : Fm s w C X ≤ X := sub_nonneg.1 hX.2
  have hXp : X.PosDef := hIpd hX.1
  have hFp := pd_Fm (s := s) hw hw1 hC hXp
  have hFK : Fm s w C X ∈ I ∩ (fun X => X - Fm s w C X) ⁻¹' Set.Ici 0 :=
    ⟨⟨hFb X hX.1.1, hXF.trans hX.1.2⟩,
      sub_nonneg.2 (Fm_mono hw hC h0.le h1 hFp hXF fun j => le_rfl)⟩
  have ht : X.trace.re ≤ (Fm s w C X).trace.re := hmin hFK
  have hpsd : (X - Fm s w C X).PosSemidef := Matrix.le_iff.1 hXF
  have h2 := Complex.le_def.1 hpsd.trace_nonneg
  have h3 : (X - Fm s w C X).trace = 0 := by
    apply Complex.ext
    · refine le_antisymm ?_ h2.1
      rw [trace_sub, Complex.sub_re]; simpa using ht
    · exact h2.2.symm
  exact ⟨X, hXp, sub_eq_zero.1 (hpsd.trace_eq_zero_iff.1 h3)⟩

end LPMEAN
