import RitzThree.Flags
import RitzThree.Limit

/-!
Module 4: partial sums over any selected set of indices, all with the same sign. One unselected
index is removed at a time; the full sum is `sum_abs_le`, so no reflection certificate is used.
-/

namespace OMA.S_g_knyazev_argentati_sine.Endpoint.Three

open Matrix OMA.S_g_knyazev_argentati_sine.K3

noncomputable section

/-! ## 1. The hyperplane orthogonal to a vector -/

theorem exists_unitary_first {k : ℕ} (v : Fin (k + 1) → ℂ) (hv : v ≠ 0) :
    ∃ (U : Mat (k + 1) (k + 1)) (r : ℂ), Uᴴ * U = 1 ∧ r ≠ 0 ∧ ∀ s, U s 0 = r * v s := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (star v ⬝ᵥ v).re := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    exact sp_dot_pos v hv
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.sqrt n)⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact inv_pos.2 (Real.sqrt_pos.2 hn0)
  have hrn : r * r * n = 1 := by
    have h := Real.mul_self_sqrt hn0.le
    have h2 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
    rw [hr]
    nth_rewrite 3 [← h]
    field_simp
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin (k + 1)) (Fin 1) ℂ, F = Matrix.of fun s _ => (r : ℂ) * v s :=
    ⟨_, rfl⟩
  have hvv : star v ⬝ᵥ v = (n : ℂ) := by
    refine Complex.ext (by rw [Complex.ofReal_re, hn]) ?_
    rw [Complex.ofReal_im]
    have h : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := (star_dotProduct v v).symm
    exact Complex.conj_eq_iff_im.1 h
  have hFF : Fᴴ * F = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [Matrix.one_apply_eq, Matrix.mul_apply]
    have h : ∀ s, Fᴴ i s * F s i = (r * r : ℝ) * (star (v s) * v s) := by
      intro s
      rw [conjTranspose_apply, hF, of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun s _ => h s, ← Finset.mul_sum]
    have h2 : ∑ s, star (v s) * v s = (n : ℂ) := hvv
    rw [h2, ← Complex.ofReal_mul, hrn, Complex.ofReal_one]
  have hF' := (lk_orth F).2 hFF
  obtain ⟨b, hb⟩ := extend_family (fun _ : Fin 1 => (0 : Fin (k + 1)))
    (fun i j _ => Subsingleton.elim i j) (lkVec F) Set.univ
    (hF'.comp Subtype.val Subtype.val_injective)
  refine ⟨lkMat b, r, (lk_orth (lkMat b)).1 b.orthonormal, ?_, fun s => ?_⟩
  · exact_mod_cast hr0.ne'
  · have h := hb 0 (Set.mem_univ _)
    show (b 0).ofLp s = _
    rw [h, hF]
    rfl

/-- An isometry onto the orthogonal complement of `v`; only one inclusion is needed. -/
theorem exists_perp {k : ℕ} (v : Fin (k + 1) → ℂ) (hv : v ≠ 0) :
    ∃ B₀ : Mat (k + 1) k, B₀ᴴ * B₀ = 1 ∧
      ∀ w, ip v w = 0 → w ∈ LinearMap.range B₀.mulVecLin := by
  obtain ⟨U, r, hU, hr, hcol⟩ := exists_unitary_first v hv
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  refine ⟨U.submatrix id Fin.succ, lk_isom_sub U hU Fin.succ (Fin.succ_injective k),
    fun w hw => ?_⟩
  have h0 : (Uᴴ *ᵥ w) 0 = 0 := by
    have h1 : (Uᴴ *ᵥ w) 0 = star r * ip v w := by
      show ∑ s, star (U s 0) * w s = star r * ∑ s, star (v s) * w s
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hcol, star_mul', mul_assoc]
    rw [h1, hw, mul_zero]
  refine ⟨fun i => (Uᴴ *ᵥ w) i.succ, ?_⟩
  funext s
  have h2 : (U *ᵥ (Uᴴ *ᵥ w)) s = w s := by rw [mulVec_mulVec, hU', one_mulVec]
  rw [← h2]
  show ∑ i : Fin k, U s i.succ * (Uᴴ *ᵥ w) i.succ = ∑ i, U s i * (Uᴴ *ᵥ w) i
  rw [Fin.sum_univ_succ, h0, mul_zero, zero_add]

/-! ## 2. Removing one index -/

/-- Common vector: `u` in the bottom-index flag of `g`, `C u` in the top-index flag of `f`. -/
theorem removal_vector {k : ℕ} (f g : Mat (k + 1) (k + 1)) (hf : fᴴ * f = 1) (hg : gᴴ * g = 1)
    (c : Fin (k + 1) → ℝ) (r : Fin (k + 1)) :
    ∃ u : Fin (k + 1) → ℂ, u ≠ 0 ∧ u ∈ low g (r.val + 1) ∧ lkD c *ᵥ u ∈ high f r.val := by
  have hcard : (Finset.Ioi r).card + (Finset.Iio r).card <
      Module.finrank ℂ (Fin (k + 1) → ℂ) := by
    rw [Fin.card_Ioi, Fin.card_Iio, Module.finrank_fin_fun]
    have := r.2
    omega
  obtain ⟨u, hu0, hu1, hu2⟩ := sp_exists_two (spCoord g)
    (fun a => spCoord f a ∘ₗ (lkD c).mulVecLin) _ _ hcard
  refine ⟨u, hu0, (mem_low_coord g hg _ _).2 fun a ha => hu1 a ?_,
    (mem_high_coord f hf _ _).2 fun a ha => hu2 a ?_⟩
  · exact Finset.mem_Ioi.2 (Fin.lt_def.2 ha)
  · exact Finset.mem_Iio.2 (Fin.lt_def.2 ha)

theorem ip_diag {k : ℕ} (c : Fin k → ℝ) (u w : Fin k → ℂ) :
    ip (lkD c *ᵥ u) w = ip u (lkD c *ᵥ w) := by
  unfold ip
  rw [star_mulVec, lkD_star, ← dotProduct_mulVec]

theorem succAbove_val {k : ℕ} (r : Fin (k + 1)) (j : Fin k) :
    (j.val < r.val ∧ (r.succAbove j).val = j.val) ∨
      (r.val ≤ j.val ∧ (r.succAbove j).val = j.val + 1) := by
  rcases lt_or_ge j.val r.val with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt r j (Fin.lt_def.2 h), Fin.val_castSucc]
  · refine Or.inr ⟨h, ?_⟩
    rw [Fin.succAbove_of_le_castSucc r j (Fin.le_def.2 h), Fin.val_succ]

/-- One removal step: a pair with one column less whose changes are at least the old changes at the
indices other than `r`, and whose cosines are at least the old ones. -/
theorem removal {d k : ℕ} (A : Mat d d) (X Y : Mat d (k + 1)) (c : Fin (k + 1) → ℝ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hP : Principal X Y c) (hpos : ∀ i, 0 < c i) (r : Fin (k + 1)) :
    ∃ (X' Y' : Mat d k) (γ : Fin k → ℝ) (hX' : (X'ᴴ * A * X').IsHermitian)
      (hY' : (Y'ᴴ * A * Y').IsHermitian), Principal X' Y' γ ∧
      (∀ i : Fin k, c (Fin.castLE (Nat.le_succ k) i) ≤ γ i) ∧
      ∀ j : Fin k, change hX hY (r.succAbove j) ≤ change hX' hY' j := by
  obtain ⟨f, η, hη, hηe, hf, -, hfd⟩ := sp_diag _ hX
  obtain ⟨g, κ, hκ, hκe, hg, -, hgd⟩ := sp_diag _ hY
  obtain ⟨u, hu0, hug, huf⟩ := removal_vector f g hf hg c r
  have hinv : (lkD c) * (lkD fun i => (c i)⁻¹) = 1 := by
    rw [lkD_mul]
    exact lkD_one _ fun i => mul_inv_cancel₀ (hpos i).ne'
  have hinv' : (lkD fun i => (c i)⁻¹) * (lkD c) = 1 := mul_eq_one_comm.1 hinv
  have hv0 : lkD c *ᵥ u ≠ 0 := by
    intro h
    apply hu0
    have h1 : (lkD fun i => (c i)⁻¹) *ᵥ (lkD c *ᵥ u) = u := by
      rw [mulVec_mulVec, hinv', one_mulVec]
    rw [← h1, h, mulVec_zero]
  obtain ⟨B₀, hB₀, hperp⟩ := exists_perp (lkD c *ᵥ u) hv0
  obtain ⟨B, R, γ, hB, hR, hBr, hRr, hP', hγ⟩ :=
    compression (Nat.le_succ k) X Y c hP hpos B₀ hB₀
  -- the range of `B` contains the low flag of `f`, that of `R` the high flag of `g`
  have hlowB : low f r.val ≤ LinearMap.range B.mulVecLin := by
    intro w hw
    rw [hBr]
    refine hperp w ?_
    exact (mem_low_iff f hf r.val w).1 hw _ huf
  have hhighR : high g (r.val + 1) ≤ LinearMap.range R.mulVecLin := by
    intro w hw
    rw [hRr]
    have h1 : ip (lkD c *ᵥ u) ((lkD fun i => (c i)⁻¹) *ᵥ w) = 0 := by
      rw [ip_diag, mulVec_mulVec, hinv, one_mulVec]
      exact (mem_high_iff g hg _ w).1 hw u hug
    obtain ⟨z, hz⟩ := hperp _ h1
    refine ⟨z, ?_⟩
    have hz' : B₀ *ᵥ z = (lkD fun i => (c i)⁻¹) *ᵥ w := hz
    show (lkD c * B₀) *ᵥ z = w
    rw [← mulVec_mulVec, hz', mulVec_mulVec, hinv, one_mulVec]
  have hBB : Bᴴ * B = 1 := hB
  have hRR : Rᴴ * R = 1 := hR
  have hform : ∀ (Z : Mat d (k + 1)) (T : Mat (k + 1) k),
      (Z * T)ᴴ * A * (Z * T) = Tᴴ * (Zᴴ * A * Z) * T := by
    intro Z T
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hX' := isHermitian_conjTranspose_mul_mul (X * B) hA
  have hY' := isHermitian_conjTranspose_mul_mul (Y * R) hA
  have hHB := isHermitian_conjTranspose_mul_mul B hX
  have hKR := isHermitian_conjTranspose_mul_mul R hY
  refine ⟨X * B, Y * R, γ, hX', hY', hP', hγ, fun j => ?_⟩
  have hj := j.2
  unfold Endpoint.change
  rw [lk_eigs_congr (hform X B) hX' hHB, lk_eigs_congr (hform Y R) hY' hKR]
  have h1 : (eigs _ hX).getD (r.succAbove j).val 0 ≤ (eigs _ hHB).getD j.val 0 := by
    rcases succAbove_val r j with ⟨h, hv⟩ | ⟨h, hv⟩
    · rw [hηe]
      refine eig_ge_of_low _ f η hη hf hfd B hBB hHB j.val hj _ hv.ge ?_
      refine le_trans ?_ hlowB
      intro w hw
      refine (mem_low_coord f hf _ _).2 fun a ha => ?_
      exact (mem_low_coord f hf _ _).1 hw a (by omega)
    · have h2 := (sp_interlacing _ hX B hBB hHB).2 (k - j.val) (by omega) (by omega)
      rw [show k + 1 - (k - j.val) = j.val + 1 by omega,
        show k - (k - j.val) = j.val by omega] at h2
      rw [hv]
      exact h2
  have h2 : (eigs _ hKR).getD j.val 0 ≤ (eigs _ hY).getD (r.succAbove j).val 0 := by
    rcases succAbove_val r j with ⟨h, hv⟩ | ⟨h, hv⟩
    · rw [hv]
      exact (sp_interlacing _ hY R hRR hKR).1 j.val hj
    · rw [hκe]
      refine eig_le_of_high _ g κ hκ hg hgd R hRR hKR j.val hj _ (by omega) ?_
      refine le_trans ?_ hhighR
      intro w hw
      refine (mem_high_coord g hg _ _).2 fun a ha => ?_
      exact (mem_high_coord g hg _ _).1 hw a (by omega)
  exact sub_le_sub h1 h2

/-! ## 3. Theorem A -/

theorem same_sign_principal : ∀ {k d : ℕ} (A : Mat d d) (X Y : Mat d k) (c : Fin k → ℝ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian),
    Principal X Y c → (∀ i, 0 < c i) → ∀ S : Finset (Fin k),
      ∑ i ∈ S, change hX hY i ≤ Rm A hA c S.card := by
  intro k
  induction k with
  | zero =>
    intro d A X Y c hA hX hY _ _ S
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [Rm]
  | succ k ih =>
    intro d A X Y c hA hX hY hP hpos S
    by_cases hS : S = Finset.univ
    · subst hS
      have h := (abs_le.1 (sum_abs_le A X Y c hA hP hX hY)).2
      rw [Finset.card_univ, Fintype.card_fin]
      exact h
    obtain ⟨r, hr⟩ : ∃ r, r ∉ S := by
      by_contra hall
      push Not at hall
      exact hS (Finset.eq_univ_of_forall hall)
    obtain ⟨X', Y', γ, hX', hY', hP', hγ, hch⟩ := removal A X Y c hA hX hY hP hpos r
    obtain ⟨T, hT⟩ : ∃ T : Finset (Fin k), T = Finset.univ.filter fun j => r.succAbove j ∈ S :=
      ⟨_, rfl⟩
    have hST : S = T.map r.succAboveEmb := by
      ext i
      rw [Finset.mem_map]
      constructor
      · intro hi
        have hne : i ≠ r := fun h => hr (h ▸ hi)
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        refine ⟨j, ?_, hj⟩
        rw [hT, Finset.mem_filter]
        exact ⟨Finset.mem_univ j, by rw [hj]; exact hi⟩
      · rintro ⟨j, hj, rfl⟩
        rw [hT, Finset.mem_filter] at hj
        exact hj.2
    have hcard : S.card = T.card := by rw [hST, Finset.card_map]
    have hsum : ∑ i ∈ S, change hX hY i = ∑ j ∈ T, change hX hY (r.succAbove j) := by
      rw [hST, Finset.sum_map]
      rfl
    have h0 : ∀ i, 0 ≤ c i := fun i => (hpos i).le
    rw [hsum, hcard]
    refine (Finset.sum_le_sum fun j _ => hch j).trans ?_
    refine (ih A X' Y' γ hA hX' hY' hP' (fun i => (hpos _).trans_le (hγ i)) T).trans ?_
    exact Rm_mono (Nat.le_succ k) A hA c γ h0 hγ T.card

/-- **Theorem A.** The absolute value of the sum of the changes over any selected set `S` is at most
the first `S.card` terms of the right side. No sign hypothesis is needed. -/
theorem same_sign_partial {d k : ℕ} (A : Mat d d) (X Y : Mat d k)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) (hXX : Isometry X) (hYY : Isometry Y)
    (S : Finset (Fin k)) :
    |∑ i ∈ S, change hX hY i| ≤ rhs hA hM S.card := by
  classical
  have hm : S.card ≤ k := by
    have h := Finset.card_le_univ S
    rwa [Fintype.card_fin] at h
  have hsum : ∀ (s : ℝ) (x : Fin k → ℝ),
      ∑ i, (if i ∈ S then s else 0) * x i = s * ∑ i ∈ S, x i := by
    intro s x
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have hup := transfer_pos hm (fun i => if i ∈ S then (1 : ℝ) else 0) (by
    intro d A X Y c hA hX hY hM _ hP hc
    rw [hsum, one_mul, rhs_eq_Rm A X Y c hA hP hM _ hm]
    exact same_sign_principal A X Y c hA hX hY hP hc S) A X Y hA hX hY hM hXX hYY
  have hlo := transfer_pos hm (fun i => if i ∈ S then (-1 : ℝ) else 0) (by
    intro d A X Y c hA hX hY hM _ hP hc
    have h := same_sign_principal A Y X c hA hY hX hP.symm hc S
    simp only [change_swap hX hY, Finset.sum_neg_distrib] at h
    rw [hsum, neg_one_mul, rhs_eq_Rm A X Y c hA hP hM _ hm]
    exact h) A X Y hA hX hY hM hXX hYY
  rw [hsum, one_mul] at hup
  rw [hsum, neg_one_mul] at hlo
  exact abs_le.2 ⟨by linarith, hup⟩

end

end OMA.S_g_knyazev_argentati_sine.Endpoint.Three

#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.removal
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.same_sign_principal
#print axioms OMA.S_g_knyazev_argentati_sine.Endpoint.Three.same_sign_partial
