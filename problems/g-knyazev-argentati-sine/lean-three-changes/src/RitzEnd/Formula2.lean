import RitzEnd.Schur

/-! Formula (2): the strict Schur counts. -/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint

open Matrix
open scoped ComplexOrder

noncomputable section

/-! ## Formula (2) -/

/-- The two middle Schur eliminations, with `t = sig u` for `-D` and `t = -sig u` for `D`. -/
private theorem pivot_count {k p : ℕ} (A : Mat k p) (hA : Aᴴ * A = 1) (c : Fin k → ℝ)
    (hc : ∀ i, c i ≠ 0) (G B : Mat k k) (hB : B.IsHermitian)
    (hBG : B = 1 - 2 * (diag c * G * diag c)) (u t : ℝ) (hu : u ≠ 0) (ht : t ^ 2 = 1 - u ^ 2)
    (ht1 : -1 < t) (ht2 : t < 1) :
    formIndex (form (Matrix.fromBlocks (1 + (t : ℂ) • reflect A) (diag c) (diag c)ᴴ
        (1 - (t : ℂ) • B))) =
      k + formIndex (form
        (diag (fun i => z (c i)) - realScale t (diag (fun i => z (c i)) - 2 * G) -
          realScale (z u) (1 - realScale t (reflect A)))) := by
  let M := reflect A
  let C := diag c
  let CI := diag fun i => (c i)⁻¹
  let Z := diag fun i => z (c i)
  have hM : M.IsHermitian := reflect_herm A
  have hC : Cᴴ = C := diag_herm c
  have hsmul : ∀ (r : ℝ) (H : Mat k k), H.IsHermitian → ((r : ℂ) • H).IsHermitian := by
    intro r H hH
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp
  have hP : (1 + (t : ℂ) • M).IsHermitian := Matrix.isHermitian_one.add (hsmul t M hM)
  let PI : Mat k k := ((z u : ℝ) : ℂ) • (1 - (t : ℂ) • M)
  have hMM : M * M = 1 := reflect_sq A hA
  have hz : ((z u : ℝ) : ℂ) * (1 - (t : ℂ) ^ 2) = 1 := by
    have h : z u * (1 - t ^ 2) = 1 := by
      rw [ht, z]
      field_simp
      ring
    exact_mod_cast h
  have hq : (1 + (t : ℂ) • M) * (1 - (t : ℂ) • M) = (1 - (t : ℂ) ^ 2) • (1 : Mat k k) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hMM, smul_smul]
    module
  have hq' : (1 - (t : ℂ) • M) * (1 + (t : ℂ) • M) = (1 - (t : ℂ) ^ 2) • (1 : Mat k k) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hMM, smul_smul]
    module
  have hL : PI * (1 + (t : ℂ) • M) = 1 := by
    simp only [PI, Matrix.smul_mul, hq', smul_smul, hz, one_smul]
  have hR : (1 + (t : ℂ) • M) * PI = 1 := by
    simp only [PI, Matrix.mul_smul, hq, smul_smul, hz, one_smul]
  have hD : (1 - (t : ℂ) • B).IsHermitian := Matrix.isHermitian_one.sub (hsmul t B hB)
  rw [formIndex_blocks_elim _ PI C _ hP hD hL hR]
  have hposP : formIndex (form (1 + (t : ℂ) • M)) = k := by
    have h := (formIndex_eq_card_iff (form (1 + (t : ℂ) • M))).2 (fun x hx => by
      rw [form_add, form_one, form_smul, form_reflect]
      have h1 := nsq_pos hx
      have h2 := nsq_nonneg (Aᴴ *ᵥ x)
      have h3 := isometry_adjoint_le A hA x
      rcases le_total 0 t with h | h
      · nlinarith [mul_le_mul_of_nonneg_left h3 h]
      · nlinarith [mul_nonneg (neg_nonneg.2 h) h2])
    simpa using h
  rw [hposP]
  congr 1
  obtain ⟨hC1, hC2⟩ := diag_inv c hc
  have h := formIndex_congruence (1 - (t : ℂ) • B - Cᴴ * PI * C) CI C hC2 hC1
  rw [← h]
  congr 2
  have hCI : CIᴴ = CI := diag_herm _
  have hCC : CI * CI = Z := by
    simp only [CI, Z, diag_mul_diag]
    congr 1
    funext i
    rw [z, one_div, sq, mul_inv]
  have hCIC : CI * C = 1 := hC2
  have hCCI : C * CI = 1 := hC1
  have hBc : CI * B * CI = Z - 2 * G := by
    have h2 : C * G * C = (C * G) * C := rfl
    rw [hBG, two_mul, two_mul]
    change CI * (1 - (C * G * C + C * G * C)) * CI = Z - (G + G)
    have h3 : CI * (C * G * C) * CI = G := by
      simp only [Matrix.mul_assoc]
      rw [hCCI, Matrix.mul_one, ← Matrix.mul_assoc, hCIC, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, h3, Matrix.mul_one, hCC]
  have hPc : CI * (Cᴴ * PI * C) * CI = PI := by
    rw [hC]
    simp only [Matrix.mul_assoc]
    rw [hCCI, Matrix.mul_one, ← Matrix.mul_assoc, hCIC, Matrix.one_mul]
  rw [hCI, Matrix.mul_sub, Matrix.sub_mul, hPc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    hCC, Matrix.mul_smul, Matrix.smul_mul, hBc]
  rfl

private theorem cos_gram_inverse {k : ℕ} (c : Fin k → ℝ) (hc : ∀ i, 1 - c i ^ 2 ≠ 0) :
    ∃ R : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ,
      Matrix.fromBlocks 1 (diag c) (diag c) 1 * R = 1 := by
  let E := diag fun i => (1 - c i ^ 2)⁻¹
  let F := diag fun i => -(c i * (1 - c i ^ 2)⁻¹)
  refine ⟨Matrix.fromBlocks E F F E, ?_⟩
  have h1 : E + diag c * F = 1 := by
    simp only [E, F, diag_mul_diag]
    rw [← diag_one]
    unfold diag
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rw [← Complex.ofReal_add]
    congr 1
    field_simp [hc i]
    ring
  have h2 : F + diag c * E = 0 := by
    simp only [E, F, diag_mul_diag]
    unfold diag
    rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    congr 1
    funext i
    rw [← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.one_mul, h1]
  · rw [Matrix.one_mul, h2]
  · rw [Matrix.one_mul, add_comm, h2]
  · rw [Matrix.one_mul, add_comm, h1]

theorem formula2Counts : Formula2Counts := by
  intro d k p X Y A c Δ N hN hD hG hΔ hInv hSplit
  obtain ⟨_, hpk, _, hA, hPr, _, hc⟩ := hG
  obtain ⟨hX, hY, hXY, _, _, _⟩ := hPr
  have hA' : Aᴴ * A = 1 := hA
  have hX' : Xᴴ * X = 1 := hX
  have hY' : Yᴴ * Y = 1 := hY
  have hc0 : ∀ i, c i ≠ 0 := fun i => (hc i).1.ne'
  have hpk' : p ≤ k := hpk.le
  have hC : (diag c)ᴴ = diag c := diag_herm c
  have hYX : Yᴴ * X = diag c := by
    have h := congrArg Matrix.conjTranspose hXY
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC] at h
  let M := reflect A
  let B := classPivot A c Δ
  have hM : M.IsHermitian := reflect_herm A
  have hMM : M * M = 1 := reflect_sq A hA'
  have hB : B.IsHermitian := classPivot_herm A c Δ hΔ
  obtain ⟨hBN, hNB⟩ := hInv
  change B * N = 1 at hBN
  change N * B = 1 at hNB
  obtain ⟨hMpos, hMneg⟩ := reflect_index A hA' hpk'
  change formIndex (form M) = k - p at hMpos
  change formIndex (form (-M)) = p at hMneg
  have hNpos : formIndex (form N) = k - p := by
    rw [← above_eigs_zero N hN]
    exact hSplit.1
  have hNneg : formIndex (form (-N)) = p := by
    rw [← above_neg_eigs_zero N hN]
    exact hSplit.2
  have hBpos : formIndex (form B) = k - p := by
    have h : form B = fun x => form N (B *ᵥ x) := by
      funext x
      rw [← form_sandwich, hB.eq, hBN, Matrix.one_mul]
    rw [h, ← hNpos]
    exact formIndex_comp_equiv (form N) (matrixEquiv B N hBN hNB)
  have hBneg : formIndex (form (-B)) = p := by
    have h : form (-B) = fun x => form (-N) (B *ᵥ x) := by
      funext x
      rw [← form_sandwich, hB.eq, Matrix.mul_neg, hBN, Matrix.neg_mul, Matrix.one_mul]
    rw [h, ← hNneg]
    exact formIndex_comp_equiv (form (-N)) (matrixEquiv B N hBN hNB)
  let W : Matrix (Fin d) (Fin k ⊕ Fin k) ℂ := Matrix.fromCols X Y
  let J : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks (-M) 0 0 B
  let JI : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks (-M) 0 0 N
  have hJ : J.IsHermitian := Matrix.IsHermitian.fromBlocks hM.neg (by simp) hB
  have hJ₁ : JI * J = 1 := by
    simp [J, JI, Matrix.fromBlocks_multiply, hMM, hNB]
  have hJ₂ : J * JI = 1 := by
    simp [J, JI, Matrix.fromBlocks_multiply, hMM, hBN]
  have hW : Wᴴ * W = Matrix.fromBlocks 1 (diag c) (diag c) 1 := by
    simp only [W, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromRows_mul_fromCols, hX', hY', hXY, hYX]
  have hWJW : W * JI * Wᴴ = -diff X Y M N := by
    simp only [W, JI, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero,
      zero_add, diff, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hposJ : formIndex (form (-J)) = k := by
    have h : -J = Matrix.fromBlocks M 0 0 (-B) := by
      simp [J, Matrix.fromBlocks_neg]
    rw [h, formIndex_blocks_diag M (-B) hM hB.neg, hMpos, hBneg]
    omega
  have hnegJ : formIndex (form J) = k := by
    rw [show J = Matrix.fromBlocks (-M) 0 0 B from rfl,
      formIndex_blocks_diag (-M) B hM.neg hB, hMneg, hBpos]
    omega
  refine ⟨?_, ?_, ?_⟩
  all_goals change (diff X Y M N).IsHermitian at hD
  · change above (eigs (diff X Y M N) hD) 0 = k
    rw [above_eigs_zero]
    have hinv := cos_gram_inverse c (fun i => by
      have h := hc i
      have : c i ^ 2 < 1 := by nlinarith [h.1, h.2]
      exact ne_of_gt (by linarith))
    obtain ⟨R, hR⟩ := hinv
    rw [← hW] at hR
    let K : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks M 0 0 (-N)
    have hK : diff X Y M N = (Wᴴ)ᴴ * K * Wᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
      simp only [W, K, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
        Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero,
        zero_add, diff, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
    have h : form (diff X Y M N) = fun x => form K (Wᴴ.mulVecLin x) := by
      funext x
      rw [hK, form_sandwich]
      rfl
    rw [h, formIndex_comp_surj (form K) (form_at_zero K) Wᴴ.mulVecLin (W * R).mulVecLin
      (fun y => by
        change Wᴴ *ᵥ ((W * R) *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hR, Matrix.one_mulVec]),
      formIndex_blocks_diag M (-N) hM hN.neg, hMpos, hNneg]
    omega
  · change above ((eigs (diff X Y M N) hD).map Neg.neg) 0 = k
    rw [above_neg_eigs_zero]
    have hinv := cos_gram_inverse c (fun i => by
      have h := hc i
      have : c i ^ 2 < 1 := by nlinarith [h.1, h.2]
      exact ne_of_gt (by linarith))
    obtain ⟨R, hR⟩ := hinv
    rw [← hW] at hR
    let K : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ := Matrix.fromBlocks (-M) 0 0 N
    have hK : -diff X Y M N = (Wᴴ)ᴴ * K * Wᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, ← hWJW]
    have h : form (-diff X Y M N) = fun x => form K (Wᴴ.mulVecLin x) := by
      funext x
      rw [hK, form_sandwich]
      rfl
    rw [h, formIndex_comp_surj (form K) (form_at_zero K) Wᴴ.mulVecLin (W * R).mulVecLin
      (fun y => by
        change Wᴴ *ᵥ ((W * R) *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hR, Matrix.one_mulVec]),
      formIndex_blocks_diag (-M) N hM.neg hN, hMneg, hNpos]
    omega
  · intro u hu0 hu1
    change above (eigs (diff X Y M N) hD) (sig u) = _ ∧
      above ((eigs (diff X Y M N) hD).map Neg.neg) (sig u) = _
    have hu2 : u ^ 2 < 1 := by nlinarith
    have hσ0 : 0 < sig u := Real.sqrt_pos.2 (by linarith)
    have hσ2 : sig u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
    have hσ1 : sig u < 1 := by nlinarith [pow_pos hu0 2]
    have hZ : ∀ u : ℝ, diag (fun i => z (c i)) - realScale (z u) 1 = shiftedZ c u := by
      intro u
      unfold shiftedZ diag realScale
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      congr 1
      funext i
      rw [Complex.ofReal_sub]
    have hbl : ∀ t : ℝ, Wᴴ * W - (t : ℂ) • J =
        Matrix.fromBlocks (1 + (t : ℂ) • M) (diag c) (diag c)ᴴ (1 - (t : ℂ) • B) := by
      intro t
      rw [hW, hC, show J = Matrix.fromBlocks (-M) 0 0 B from rfl, Matrix.fromBlocks_smul,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp [sub_eq_add_neg]
    have hpv := fun t ht ht1 ht2 => pivot_count A hA' c hc0 (classKernel A c Δ) B hB rfl u t
      hu0.ne' ht ht1 ht2
    constructor
    · have h1 := bordered_count W (-J) (-JI) hJ.neg (by rw [neg_mul_neg, hJ₁])
        (by rw [neg_mul_neg, hJ₂]) (sig u) hσ0
      rw [neg_neg, hnegJ] at h1
      have h2 : (fun x => form (W * -JI * Wᴴ) x - sig u * nsq x) =
          fun x => 1 * form (diff X Y M N) x - sig u * nsq x := by
        funext x
        rw [Matrix.mul_neg, Matrix.neg_mul, hWJW, neg_neg, one_mul]
      rw [h2, ← above_eigs (diff X Y M N) hD] at h1
      have h3 : Wᴴ * W - ((sig u : ℝ) : ℂ) • (-J) = Wᴴ * W - ((-sig u : ℝ) : ℂ) • J := by
        rw [Complex.ofReal_neg, neg_smul, smul_neg]
      rw [h3, hbl, hpv (-sig u) (by rw [neg_sq, hσ2]) (by linarith) (by linarith)] at h1
      have h4 : diag (fun i => z (c i)) -
          realScale (-sig u) (diag (fun i => z (c i)) - 2 * classKernel A c Δ) -
          realScale (z u) (1 - realScale (-sig u) (reflect A)) = plusForm A c Δ u := by
        have h := normalized_plus_algebra (diag (fun i => z (c i))) (classKernel A c Δ)
          (projector A) (z u) (sig u)
        rw [hZ] at h
        change _ = plusForm A c Δ u at h
        rw [← h, show reflect A = 1 - 2 * projector A from rfl]
        simp only [realScale, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
      rw [h4] at h1
      omega
    · have h1 := bordered_count W J JI hJ hJ₁ hJ₂ (sig u) hσ0
      rw [hposJ] at h1
      have h2 : (fun x => form (W * JI * Wᴴ) x - sig u * nsq x) =
          fun x => (-1) * form (diff X Y M N) x - sig u * nsq x := by
        funext x
        rw [hWJW, form_neg, neg_one_mul]
      rw [h2, ← above_neg_eigs (diff X Y M N) hD] at h1
      rw [hbl, hpv (sig u) hσ2 (by linarith) hσ1] at h1
      have h4 : diag (fun i => z (c i)) -
          realScale (sig u) (diag (fun i => z (c i)) - 2 * classKernel A c Δ) -
          realScale (z u) (1 - realScale (sig u) (reflect A)) =
          (((2 * sig u : ℝ)) : ℂ) • minusForm A c Δ u := by
        have h := normalized_minus_algebra (diag (fun i => z (c i))) (classKernel A c Δ)
          (projector A) (z u) (sig u)
        rw [hZ] at h
        rw [show reflect A = 1 - 2 * projector A from rfl, h]
        have hco : ((2 * sig u : ℝ) : ℂ) * ((1 / lam u : ℝ) : ℂ) = ((1 - sig u : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          have h1 : (1 - sig u) ≠ 0 := by linarith
          rw [lam]
          field_simp
        unfold minusForm shiftedG realScale
        rw [smul_add, smul_smul, hco]
      rw [h4] at h1
      have h5 : form (((2 * sig u : ℝ) : ℂ) • minusForm A c Δ u) =
          fun x => (2 * sig u) * form (minusForm A c Δ u) x := funext fun x => form_smul _ _ _
      rw [h5, formIndex_scale _ (mul_pos two_pos hσ0)] at h1
      omega

end
end OMA.S_g_knyazev_argentati_sine.Endpoint
